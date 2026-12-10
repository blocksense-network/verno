//! The registry of known-unsupported constructs, checked against the translator.
//!
//! Verno refuses a construct it does not implement with
//! `todo!("UNSUPPORTED: <construct>")`. The regression harness
//! (`scripts/run-corpus.py`) reports a run that hits one as `unsupported` rather
//! than as a failed proof, and it can only do that honestly if it knows which
//! constructs are *meant* to be refused. That list is
//! `test_programs/unsupported-constructs.json`; this module keeps it in
//! agreement with the code:
//!
//! * every `todo!`/`unimplemented!` in this crate names its construct after the
//!   `UNSUPPORTED: ` prefix (a bare one would hide an unknown gap as a known
//!   limitation);
//! * the set of constructs named in the source and the set in the registry are
//!   equal, in both directions;
//! * every corpus entry the registry names exists, and every entry under
//!   `test_programs/formal_verify_unsupported/` is claimed by exactly one
//!   construct.
//!
//! The construct is the text after the prefix up to the end of its first line,
//! the same rule `payload::panic_report::unsupported_construct` and the harness
//! apply to the panic message. The source is read with `syn`, not with a
//! pattern, so comments and string literals that merely mention `todo!` are not
//! sites, and a call split over several lines or written as `core::todo!` is.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use proc_macro2::{TokenStream, TokenTree};
use syn::visit::Visit;

use crate::payload::panic_report::{UNSUPPORTED_PREFIX, unsupported_construct};

const REGISTRY: &str = "test_programs/unsupported-constructs.json";
const UNSUPPORTED_CORPUS: &str = "test_programs/formal_verify_unsupported";

/// The macros that refuse a construct. `unreachable!` is deliberately absent: it
/// marks a broken invariant, which is a bug and never a documented limitation.
const REFUSING_MACROS: [&str; 2] = ["todo", "unimplemented"];

/// A `panic!` is a refusal only if its message carries the prefix: the classifiers
/// read any panic message with `UNSUPPORTED: ` in it as a limitation.
const PANIC_MACRO: &str = "panic";

/// The crates whose source can print a refusal at run time.
const SOURCE_ROOTS: [&str; 2] = ["formal_verification/src", "verno/src"];

/// One refusal found in the source.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Site {
    file: String,
    line: usize,
    /// `Ok(construct)` for a well-formed site, `Err(why)` for one that does not
    /// name its construct.
    construct: Result<String, String>,
}

/// The construct named by a refusal's message — by `unsupported_construct`, the
/// rule the run-time report itself uses, so the registry cannot be checked by a
/// different rule than the one that names the construct to a user.
fn construct_of(message: &str) -> Result<String, String> {
    if !message.starts_with(UNSUPPORTED_PREFIX) {
        return Err(format!("its message does not start with {UNSUPPORTED_PREFIX:?}"));
    }
    let Some(named) = unsupported_construct(message) else {
        return Err("it names no construct after the prefix".to_string());
    };
    if named.contains('{') || named.contains('}') {
        // A format placeholder (or an escaped brace) prints differently from how it
        // is written, so the registered name would not be the name a run reports.
        return Err("its construct's first line contains `{` or `}`".to_string());
    }
    Ok(named)
}

struct Collector<'a> {
    file: &'a str,
    sites: Vec<Site>,
}

impl Collector<'_> {
    fn record(&mut self, line: usize, body: TokenStream, is_panic: bool) {
        let first = body.into_iter().next();
        if is_panic {
            // An ordinary panic is not a refusal; one that says UNSUPPORTED is.
            let says_unsupported = matches!(&first, Some(TokenTree::Literal(literal))
                if syn::parse2::<syn::LitStr>(TokenTree::Literal(literal.clone()).into())
                    .is_ok_and(|text| text.value().contains(UNSUPPORTED_PREFIX)));
            if !says_unsupported {
                return;
            }
        }
        let construct = match first {
            None => Err("it is bare: it names no construct".to_string()),
            Some(TokenTree::Literal(literal)) => {
                match syn::parse2::<syn::LitStr>(TokenTree::Literal(literal).into()) {
                    Ok(text) => construct_of(&text.value()),
                    Err(_) => Err("its first argument is not a string literal".to_string()),
                }
            }
            Some(_) => Err("its first argument is not a string literal".to_string()),
        };
        self.sites.push(Site { file: self.file.to_string(), line, construct });
    }

    /// Refusals nested inside another macro's tokens, which `syn` does not parse.
    fn scan_tokens(&mut self, tokens: TokenStream) {
        let trees: Vec<TokenTree> = tokens.into_iter().collect();
        for (index, tree) in trees.iter().enumerate() {
            match tree {
                TokenTree::Ident(ident)
                    if (REFUSING_MACROS.iter().any(|name| ident == name)
                        || ident == PANIC_MACRO)
                        && matches!(trees.get(index + 1), Some(TokenTree::Punct(p)) if p.as_char() == '!') =>
                {
                    if let Some(TokenTree::Group(group)) = trees.get(index + 2) {
                        self.record(
                            ident.span().start().line,
                            group.stream(),
                            ident == PANIC_MACRO,
                        );
                    }
                }
                TokenTree::Group(group) => self.scan_tokens(group.stream()),
                _ => {}
            }
        }
    }
}

impl<'ast> Visit<'ast> for Collector<'_> {
    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        let name = mac.path.segments.last().map(|segment| segment.ident.to_string());
        if name
            .as_deref()
            .is_some_and(|name| REFUSING_MACROS.contains(&name) || name == PANIC_MACRO)
        {
            let line = mac.path.segments.last().unwrap().ident.span().start().line;
            self.record(line, mac.tokens.clone(), name.as_deref() == Some(PANIC_MACRO));
        } else {
            self.scan_tokens(mac.tokens.clone());
        }
        syn::visit::visit_macro(self, mac);
    }
}

/// Every refusal in one file's source. A file `syn` cannot parse is an error,
/// never an empty result.
fn sites_in(file: &str, source: &str) -> Result<Vec<Site>, String> {
    let parsed = syn::parse_file(source).map_err(|error| format!("{file}: {error}"))?;
    let mut collector = Collector { file, sites: Vec::new() };
    collector.visit_file(&parsed);
    Ok(collector.sites)
}

fn rust_files(directory: &Path, found: &mut Vec<PathBuf>) {
    let entries = std::fs::read_dir(directory)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", directory.display()));
    for entry in entries {
        let path = entry.expect("directory entry").path();
        if path.is_dir() {
            rust_files(&path, found);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            found.push(path);
        }
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("workspace root").to_path_buf()
}

#[derive(Debug, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Registry {
    schema: String,
    about: String,
    constructs: Vec<RegistryEntry>,
}

#[derive(Debug, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct RegistryEntry {
    construct: String,
    corpus_entries: Vec<String>,
    unreached_because: Option<String>,
}

fn load_registry() -> Registry {
    let path = repo_root().join(REGISTRY);
    let text = std::fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
    serde_json::from_str(&text).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

/// Everything wrong between the sites found in the source and the registry.
fn disagreements(sites: &[Site], registry: &[String]) -> Vec<String> {
    let mut problems = Vec::new();
    let mut named = BTreeSet::new();
    for site in sites {
        match &site.construct {
            Ok(construct) => {
                named.insert(construct.clone());
            }
            Err(why) => problems.push(format!(
                "{}:{}: a refusal that is not a named limitation, because {why}",
                site.file, site.line
            )),
        }
    }
    let registered: BTreeSet<String> = registry.iter().cloned().collect();
    if registered.len() != registry.len() {
        problems.push("the registry lists a construct more than once".to_string());
    }
    for construct in named.difference(&registered) {
        problems.push(format!("refused in the source but not in the registry: {construct:?}"));
    }
    for construct in registered.difference(&named) {
        problems.push(format!("in the registry but refused nowhere in the source: {construct:?}"));
    }
    problems
}

#[test]
fn every_refusal_in_the_translator_is_a_registered_construct_and_every_registered_construct_is_refused()
 {
    let mut files = Vec::new();
    for root in SOURCE_ROOTS {
        let before = files.len();
        rust_files(&repo_root().join(root), &mut files);
        // A walk that found nothing would satisfy every check below.
        assert!(files.len() > before, "found no Rust files under {root}");
    }
    assert!(files.len() >= 20, "found only {} Rust files", files.len());

    let mut sites = Vec::new();
    for file in &files {
        let source = std::fs::read_to_string(file).expect("readable source");
        let relative = file.strip_prefix(repo_root()).unwrap_or(file).display().to_string();
        sites.extend(sites_in(&relative, &source).unwrap_or_else(|error| panic!("{error}")));
    }

    let registry = load_registry();
    assert_eq!(registry.schema, "verno.unsupported-constructs/v1");
    assert!(!registry.about.is_empty());
    let constructs: Vec<String> =
        registry.constructs.iter().map(|entry| entry.construct.clone()).collect();
    assert!(!constructs.is_empty(), "the registry lists no constructs");
    assert!(
        sites.len() >= constructs.len(),
        "{} refusal sites for {} registered constructs",
        sites.len(),
        constructs.len()
    );

    let problems = disagreements(&sites, &constructs);
    assert!(problems.is_empty(), "\n{}", problems.join("\n"));
}

#[test]
fn every_unsupported_corpus_entry_is_claimed_by_exactly_one_registered_construct() {
    let registry = load_registry();
    let corpus = repo_root().join(UNSUPPORTED_CORPUS);
    let on_disk: BTreeSet<String> = std::fs::read_dir(&corpus)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", corpus.display()))
        .map(|entry| entry.expect("directory entry").path())
        .filter(|path| path.join("Nargo.toml").is_file())
        .map(|path| path.file_name().unwrap().to_string_lossy().into_owned())
        .collect();
    assert!(!on_disk.is_empty(), "{} holds no corpus entries", corpus.display());

    let mut claimed: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut problems = Vec::new();
    for entry in &registry.constructs {
        match (&entry.corpus_entries.is_empty(), &entry.unreached_because) {
            (true, None) => problems.push(format!(
                "{:?} has no corpus entry and does not say why (unreached_because)",
                entry.construct
            )),
            (false, Some(_)) => problems.push(format!(
                "{:?} has corpus entries and an unreached_because; it cannot be both",
                entry.construct
            )),
            _ => {}
        }
        for name in &entry.corpus_entries {
            claimed.entry(name.clone()).or_default().push(entry.construct.clone());
        }
    }
    for (name, constructs) in &claimed {
        if !on_disk.contains(name) {
            problems
                .push(format!("the registry names corpus entry {name:?}, which does not exist"));
        }
        if constructs.len() > 1 {
            problems.push(format!("corpus entry {name:?} is claimed by {constructs:?}"));
        }
    }
    for name in on_disk.difference(&claimed.keys().cloned().collect()) {
        problems.push(format!("corpus entry {name:?} is not claimed by any registered construct"));
    }
    assert!(problems.is_empty(), "\n{}", problems.join("\n"));
}

// --- the scanner, shown to fail on each kind of defect it exists to catch ------

fn constructs_found(source: &str) -> Vec<Result<String, String>> {
    sites_in("planted.rs", source).unwrap().into_iter().map(|site| site.construct).collect()
}

#[test]
fn the_scanner_reads_every_spelling_of_a_refusal() {
    let source = r##"
        fn a() { todo!("UNSUPPORTED: alpha") }
        fn b() { core::todo!("UNSUPPORTED: beta") }
        fn c() {
            unimplemented!(
                "UNSUPPORTED: gamma \
                 continued on the next source line",
            )
        }
        fn d() { todo!(r"UNSUPPORTED: delta") }
        fn e() { todo!("UNSUPPORTED: epsilon\nthe detail on the next line: {}", 1) }
        fn f() { let _ = vec![todo!("UNSUPPORTED: zeta")]; }
        fn g() { panic!("UNSUPPORTED: eta") }
        fn h() { panic!("an ordinary panic, not a refusal: {}", 1) }
    "##;
    assert_eq!(
        constructs_found(source),
        vec![
            Ok("alpha".to_string()),
            Ok("beta".to_string()),
            Ok("gamma continued on the next source line".to_string()),
            Ok("delta".to_string()),
            Ok("epsilon".to_string()),
            Ok("zeta".to_string()),
            Ok("eta".to_string()),
        ]
    );
}

#[test]
fn the_scanner_rejects_a_refusal_that_names_no_construct() {
    let source = r#"
        fn a() { todo!() }
        fn b() { todo! {} }
        fn c() { unimplemented!("no prefix here") }
        fn d() { todo!("{}", "UNSUPPORTED: built at run time") }
        fn e() { todo!("UNSUPPORTED:   ") }
        fn f() { todo!("UNSUPPORTED: a {} with a placeholder", 1) }
        fn g() { panic!("UNSUPPORTED: ") }
    "#;
    let found = constructs_found(source);
    assert_eq!(found.len(), 7, "{found:?}");
    assert!(found.iter().all(Result::is_err), "{found:?}");
}

#[test]
fn the_scanner_ignores_text_that_only_mentions_a_refusal() {
    let source = r#"
        // todo!("UNSUPPORTED: in a comment")
        /// todo!() in a doc comment
        fn a() -> &'static str { "todo!(\"UNSUPPORTED: in a string\")" }
        fn b() { unreachable!("UNSUPPORTED: an invariant, not a limitation") }
    "#;
    assert_eq!(constructs_found(source), Vec::<Result<String, String>>::new());
}

#[test]
fn an_unparsable_file_is_an_error_and_not_an_empty_scan() {
    assert!(sites_in("broken.rs", "fn a( {").is_err());
}

#[test]
fn the_comparison_fails_in_both_directions_and_on_an_unnamed_site() {
    let site = |construct: Result<&str, &str>| Site {
        file: "planted.rs".to_string(),
        line: 1,
        construct: construct.map(str::to_string).map_err(str::to_string),
    };
    let registry = vec!["alpha".to_string(), "beta".to_string()];

    assert!(disagreements(&[site(Ok("alpha")), site(Ok("beta"))], &registry).is_empty());

    let unregistered =
        disagreements(&[site(Ok("alpha")), site(Ok("beta")), site(Ok("gamma"))], &registry);
    assert_eq!(unregistered.len(), 1, "{unregistered:?}");
    assert!(unregistered[0].contains("not in the registry"));

    let stale = disagreements(&[site(Ok("alpha"))], &registry);
    assert_eq!(stale.len(), 1, "{stale:?}");
    assert!(stale[0].contains("refused nowhere"));

    let bare = disagreements(&[site(Ok("alpha")), site(Ok("beta")), site(Err("bare"))], &registry);
    assert_eq!(bare.len(), 1, "{bare:?}");

    let duplicated = disagreements(
        &[site(Ok("alpha")), site(Ok("beta"))],
        &[registry.clone(), registry].concat(),
    );
    assert_eq!(duplicated.len(), 1, "{duplicated:?}");
}
