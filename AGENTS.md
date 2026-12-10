# Working on Verno

This file is for anyone — person or agent — who has to build Verno, test it, or move it to
a newer Noir, without asking the people who wrote it. Every command below was run on a
fresh Linux x86_64 machine (4 vCPU, 16 GB, `CARGO_BUILD_JOBS=2`) by following this file
alone; the durations are from that run. If a step here is wrong or you had to guess,
that is a defect in this file: fix it in the same change.

User-facing documentation is the [README](README.md) and the book in `docs/src/`. This
file is about the repository.

## 1. What Verno is, in one screen

Verno proves functional correctness of constrained Noir programs. The developer writes
specifications as tag attributes (`#['requires(...)]`, `#['ensures(...)]`, loop
`invariant`/`decreases`, quantifiers) and Verno translates the program and its
specifications into Verus' intermediate language (VIR), which Verus checks with the z3 SMT
solver. Nothing is added to the program at run time.

```
Noir project ──► noirc_frontend (check_crate, then the monomorphiser, driven by hand)
            ──► formal_verification::annotations   parse + type the #['...'] attributes
            ──► formal_verification::vir_backend    lower (loop unrolling, mutable args,
                                                    tuple/array rewrites) and generate VIR
            ──► VIR as JSON on stdin ──► venir (separate binary, its own repository)
                                         imports vstd.vir, runs Verus' checks, asks z3
            ◄── JSON messages on stdout ◄──
            ──► formal_verification::venir_communication  diagnostics in Noir's format
            ──► formal_verification::payload              target/verno-report.json
```

| Path | What it is |
|---|---|
| `verno/` | The `verno` CLI. `formal-verify` runs the pipeline above; every other subcommand is proxied to `nargo`. |
| `formal_verification/src/driver/` | Replaces `noirc_driver::compile_no_check`: compiles, monomorphises, collects the attributes per function. |
| `formal_verification/src/annotations/` | The specification language: parser (`nom`), type inference, lowering of struct access and globals. |
| `formal_verification/src/vir_backend/` | Monomorphised AST → VIR. `vir_gen/expr_to_vir/` is where every unsupported construct is refused. |
| `formal_verification/src/venir_communication.rs` | Spawns `venir`, parses its JSON, decides the run's outcome. |
| `formal_verification/src/payload/` | The machine-readable report (`codetracer.verification/v1`), including the report written from a panic. |
| `fv_std/` | A Noir library programs depend on for `old()`, `assume`, `invariant`, `decreases` and integer bounds. Only its names matter: Verno recognises the calls. |
| `test_programs/` | The proof corpus (§4), its baseline and the unsupported-construct registry. |
| `conformance/codetracer-payload/` | Payload documents a consumer of `verno-report.json` must accept or reject. Mirrored byte-for-byte by a consumer, so edit only with that consumer. |
| `scripts/` | `check-noir-pin.sh`, `run-corpus.py` (+ its fixtures), `run-counterexample-mutations.py`. |
| `venir_build.sh`, `get_verus_std.sh` | Build the verifier back end into `bin/` and `lib/` (§2). |
| `flake.nix`, `shell.nix`, `verusStd.nix`, `derivation.nix` | Nix packaging. It currently does not build (§7). |

The back end lives outside this repository:

| Piece | Where | Pinned how |
|---|---|---|
| `venir` | `github.com/blocksense-network/Venir`, branch `master` | **Not pinned**: `venir_build.sh` clones the branch head. Its own `Cargo.toml` pins `verus-lib` by rev. |
| Verus (`air`, `vir`, `rust_verify`) used by `venir` | `github.com/blocksense-network/verus-lib`, rev `15f7712` (branch `synced_main`) | By rev, in Venir's `Cargo.toml`. |
| `vir` used by Verno itself (to build VIR) | `github.com/Aristotelis2002/verus-lib`, branch `synced_main` | By `Cargo.lock` (`c70463e`). `blocksense-network/verus-lib@15f7712` is that commit plus six commits that change only `air` (counterexample reporting), so the VIR both sides speak is the same. |
| `vstd.vir` | built from `github.com/Aristotelis2002/verus-lib`, branch `synced_main` | **Not pinned**: `get_verus_std.sh` clones the branch head. |
| z3 | 4.12.5, downloaded by Verus' `tools/get-z3.sh` | By version; Verus refuses any other. |

## 2. Build

### Prerequisites

`git`, `curl`, `unzip`, `patchelf`, a C toolchain, `python3` (3.10+), and
[rustup](https://rustup.rs). On Debian/Ubuntu:

```bash
sudo apt-get install -y git curl unzip patchelf build-essential python3
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --default-toolchain none
. "$HOME/.cargo/env"    # puts ~/.cargo/bin on PATH
```

rustup installs the right toolchains by itself from the toolchain files, so no default
toolchain is needed: `1.89.0` for Verno (`rust-toolchain.toml`) and `1.82.0` with `rustc-dev`
for both `venir` and `vstd.vir` (their own repositories pin it; `venir-toolchain.toml` here is
the Nix copy). The whole setup takes about 6.5 GB of disk (two toolchains 3.7 GB, cargo cache
1.2 GB, Verno's `target/` 1.5 GB), plus a few GB of temporary build directories that the two
scripts delete when they finish; have 10 GB free.

### The back end, then Verno

From the repository root:

```bash
./venir_build.sh      # ~75 s: clones Venir, builds it with 1.82.0, installs bin/venir
./get_verus_std.sh    # ~80 s: clones verus-lib, fetches z3 4.12.5, builds lib/vstd.vir, keeps lib/z3
cargo build --workspace --locked   # ~3 min the first time (fetches Noir at the pinned tag)
```

`get_verus_std.sh` ends with `verification results:: 997 verified, 0 errors` in its output
when `vstd.vir` is sound. Then, in every shell that runs a verification:

```bash
export PATH="$PWD/bin:$PATH"
export VARGO_TARGET_DIR="$PWD/lib"     # where venir finds vstd.vir
export VERUS_Z3_PATH="$PWD/lib/z3"     # required: venir runs Verus in "vargo" mode
```

Check the whole chain with one program that must prove and one that must not:

```bash
./target/debug/verno --program-dir test_programs/formal_verify_success/array_as_attribute formal-verify
# exit 0; prints "Verification successful!" (and, on stderr, where it wrote its report)
./target/debug/verno --program-dir test_programs/formal_verify_failure/verus_post_failure formal-verify
# exit 1; two "error: postcondition not satisfied", then "Verification failed due to 2 previous errors!"
```

Every run also writes `target/verno-report.json` inside the program's directory and says so
(`verno: wrote verification report to ...`).

What each missing piece looks like, so a failure says which one:

| Missing | Symptom |
|---|---|
| `bin/` not on `PATH` | `Failed to start the Venir binary ... No such file or directory` (the corpus calls this `no-solver`). Its advice to run `nix develop` does not currently work (§7). |
| `VERUS_Z3_PATH` | `could not execute z3 process (No such file or directory)`, then `Failed to deserialize all lines outputted by Venir` |
| `VARGO_TARGET_DIR` | `warning: did not find a valid verusroot; continuing, but the builtin and vstd crates are likely missing`, then `Failed to deserialize all lines outputted by Venir` |
| the 1.82.0 toolchain moved or removed | `bin/venir` fails to load `librustc_driver-*.so`: `venir_build.sh` sets its RPATH to that toolchain's `lib/`. Rebuild it. |

`bin/` and `lib/` are ignored by git; never commit them.

## 3. Test

| Suite | Command | Needs | Takes | A pass means |
|---|---|---|---|---|
| Noir pin | `./scripts/check-noir-pin.sh` | nothing | seconds | every Noir dependency is on one upstream tag and `Cargo.lock` agrees |
| Drift | `./scripts/check-noir-pin.sh --check-drift` | network | seconds | at most `MAX_RELEASES_BEHIND` releases behind upstream |
| Build | `cargo check --workspace --all-targets --locked` | — | ~1 min after a build | it compiles against the pinned Noir |
| Unit tests | `cargo test -p formal_verification --lib --locked` | — | ~20 s the first time (compiling), < 1 s to run (134 tests) | specification parser, type inference, `SignedField`, bigint bridge, payload contract, every conformance document, the unsupported-construct registry (§5) |
| Format | `cargo fmt --all -- --check` | — | seconds | — |
| Corpus classifier | `./scripts/run-corpus.py --self-test` | nothing | seconds | exit 0 and the last line `self-test: all outcome-classification properties hold`. The `BASELINE MISMATCH`, `TIMED OUT` and `NEW` blocks it prints come from its own synthetic corpus and are expected. A pass means the six-outcome classification, the baseline comparison, the registry rules and the drill's verdict hold, including on real captured output (`scripts/corpus-fixtures/`) |
| **Proof corpus** | `./scripts/run-corpus.py --baseline test_programs/corpus-baseline.json` | a build; for a real run, the back end and the three exports of §2 in the same shell | ~3.5 min with the back end, ~2.5 min without | no regression against the baseline (§4) |
| Budget drill | `VERNO_CORPUS_RLIMIT=0.001 ./scripts/run-corpus.py --budget-drill test_programs/corpus-baseline.json` | the back end and the three exports | ~3 min | with less solver budget, no proof is reported lost: each stays proved or times out, and some do time out |
| Integration tests | `cargo test -p verno --locked` | the back end and the three exports | ~1 min (139 tests) | each success-corpus program exits 0, each failure-corpus program exits non-zero. Today 138 pass and `formal_verify_success_array_set_composite_types_3` fails (§4) |
| Hooks | `prek install`, then `prek run --all-files` | `prek` (`pip install prek`) | seconds | no added file over 1024 KB, no added `.ct` recording |

CI (`.github/workflows/ci.yml`, on `dev` and `stable`) runs the pin check, the build, the unit
tests, `cargo fmt`, the self-test and the corpus against the baseline — **without** the back
end, so in CI every entry that would reach the solver reports `no-solver`. That is a genuine
check of the compiler-facing half, and it is all CI checks. The scheduled job reports drift.

## 4. The corpus, and how to tell a regression from a timeout

`test_programs/` holds three kinds of program, and `scripts/run-corpus.py` runs all of them
and puts each in exactly one of six outcomes:

| Directory | Count | Healthy outcome |
|---|---|---|
| `formal_verify_success/` | 122 | `proved` (`no-solver` without the back end) |
| `formal_verify_failure/` | 13 | `not-proved`, or `pipeline-error` for an entry rejected before the solver on purpose |
| `formal_verify_unsupported/` | 9 | `unsupported`, naming exactly the construct the registry assigns it |

| Outcome | Meaning |
|---|---|
| `proved` | the solver discharged every obligation |
| `not-proved` | the solver ran and rejected the program |
| `timed-out` | the solver's `--rlimit` ran out (`Resource limit (rlimit) exceeded`), or the wall-clock backstop killed the run. **Never** a lost proof |
| `unsupported` | Verno refused a construct it does not implement, by name. Not an answer about the program |
| `no-solver` | everything up to the solver worked; `venir` is not installed |
| `pipeline-error` | Verno failed before the solver answered |

The limits are pinned in the script: `--rlimit 10` (Verus' own default, set explicitly), a
120 s wall-clock backstop per entry, and an 8192 MiB address-space ceiling that each process
of an entry (`verno`, and the `venir` and z3 it starts) inherits separately — a per-process
limit, not a total (the largest process peaks at 174 MiB). If your shell's own hard limit
(`ulimit -v`) is lower, the runner refuses to start rather than run under a different one. They are recorded in every report, and
`--baseline` refuses to compare runs taken under different limits. **Never loosen a limit to
make a run pass.** The rlimit is a solver resource count, not time, so it gives the same
answer on a slow machine as on a fast one. There is no fuel setting to pin: Verus' fuel
(how far a spec function's definition is unfolded) is not a command-line option but a
statement in the verified code (`reveal_with_fuel`), which Verno never generates, so every
run uses Verus' fixed default.

The committed baseline is a run with the back end: 121 proved, 12 not-proved, 9
unsupported, 2 pipeline-error, 0 timed-out. Reading a comparison:

- **`REGRESSIONS`** — fails the run. An entry left a healthy outcome, or stopped reaching the
  solver (`→ pipeline-error`: this is what an unabsorbed Noir change looks like). Investigate.
- **`TIMED OUT (solver budget, NOT a lost proof)`** — does not fail. The program did not
  change; the solver's budget was not enough. If it recurs at the pinned limit, the query got
  harder: look at what changed in the generated VIR, do not raise the limit.
- **`SOLVER AVAILABILITY CHANGED`** — does not fail. You ran without the back end (or with
  it, against a baseline taken without). This run proves less than the baseline; say so.
- **`MISSING`** — fails. An entry disappeared. Never drop a corpus entry to get green.

Two further checks fail a run outright:

- **Structured reports**: every entry writes `target/verno-report.json`; its outcome must
  agree with the text classification. Today two entries disagree when the back end is
  present (`loop_break`, `while_loop`: `venir` exits non-zero on "loop must have a decreases
  clause"; the text reads `not-proved`, the report `pipeline-error`). This is a known open
  question, not a regression. A run whose only failure is such a disagreement exits **3**,
  not 1, so it cannot be mistaken for a regression and a regression cannot hide behind it:
  with the back end and nothing regressed, today's run exits 3. Without the back end all 144
  agree. Each run deletes the entry's old report first, so a run that dies before writing one
  shows as `no report written`, never as agreement with a previous run.

Exit status of a corpus run: **0** clean; **1** a regression, a missing entry, a refused
comparison or an unsupported-construct problem; **3** only report disagreements.
- **Unsupported constructs**: a refusal must name a construct in
  `test_programs/unsupported-constructs.json`. A bare `not yet implemented` — which a Noir
  dependency's own `todo!()` also prints — is not a known limitation and fails the run.

Re-record the baseline only when an outcome changed on purpose, and in the same commit as
that change: `./scripts/run-corpus.py --write-baseline test_programs/corpus-baseline.json`,
with the back end, at the pinned limits. Look at the diff of the file before committing it.

One success entry, `array_set_composite_types_3`, is a recorded `pipeline-error` (`venir`
prints a line Verno cannot parse): a known defect, kept in the corpus and in the baseline.
A run lists it under "Entries whose outcome is not what this half of the corpus expects",
with the detail `Failed to deserialize the following lines:` (the line itself follows in
Verno's output, not in the summary). Against the baseline it is unchanged, so it is not a
regression — but a recorded `pipeline-error` counts as unchanged only while its detail line
is the same: failing a new way is a regression.

## 5. Unsupported constructs

A construct Verno does not implement is refused with `todo!("UNSUPPORTED: <construct>")`.
`<construct>` is the text up to the end of the first line; keep anything that varies (names,
bounds) on later lines. When you add or remove such a refusal:

1. Add or remove the construct, verbatim, in `test_programs/unsupported-constructs.json`.
2. Add a program under `test_programs/formal_verify_unsupported/<name>/` that reaches it and
   list `<name>` in that construct's `corpus_entries` — or, if no program can reach it, say
   why in `unreached_because`.
3. Update the table in `docs/src/limitations.md`.
4. Run `cargo test -p formal_verification --lib unsupported_registry` and the corpus.

`unreachable!()` is for broken invariants and is never a limitation; do not use it to refuse
a construct.

## 6. After a Noir bump — in this order

1. `./scripts/check-noir-pin.sh` — the pin is one tag and the lockfile agrees.
2. `cargo check --workspace --all-targets --locked`
3. `cargo test -p formal_verification --lib --locked`
4. `./scripts/run-corpus.py --baseline test_programs/corpus-baseline.json`, **with the back
   end built** (§2). This is the step that catches what the compiler cannot: when upstream
   swapped `Type::Array`'s fields, the build stayed green and twelve corpus entries turned to
   `pipeline-error`.
5. `VERNO_CORPUS_RLIMIT=0.001 ./scripts/run-corpus.py --budget-drill test_programs/corpus-baseline.json`
   if step 4 reported any `TIMED OUT`.
6. Re-read `docs/src/limitations.md` against Noir's changelog for new language constructs:
   each is either supported or refused by name (§5).

Where an upstream bump breaks Verno, in order of likelihood:

- `noirc_frontend::monomorphization::ast` — `Expression`, `Literal`, `Type` and their field
  order. Verno matches on these exhaustively, so a new variant fails the build; a reordered
  field of the same type does not (the `Type::Array` case).
- How `#['...]` tag attributes are lexed and kept with their spans (`noirc_frontend::token`,
  `SecondaryAttribute`) — the specification language depends on them surviving verbatim.
- HIR used to recover parameters and calls: `hir_def::{expr, stmt::HirPattern}`,
  `node_interner::{FunctionModifiers, GlobalValue}`, `hir::def_map`.
- `noirc_driver::{check_crate, CompileOptions}` and `noirc_errors` reporting.
- Constant folding and literal shapes: `noirc_frontend::signed_field` (Verno vendors the
  sign rule in `formal_verification/src/signed_field.rs`), repeated-array literals, inclusive
  ranges.

A Verus/`venir` change is a separate bump: rebuild both back-end pieces from the same
`verus-lib` lineage (§1) and re-run steps 4–5.

## 7. What is not automated — check it by hand

- **A run with the back end.** CI has no `venir`, so no proof is checked in CI. Steps 4–5 of
  §6 with the back end are manual.
- **`cargo test -p verno`** needs the back end and is not in CI. It is pass/fail only: its
  failure-corpus tests accept any panic as a failure, so it cannot tell an unsupported
  construct from a rejected proof. The corpus runner is the authority.
- **The Nix dev shell does not build** (last measured 2026-08-31; not re-measured for this
  file). It evaluates on all four declared systems, but the pinned nixpkgs fetches crates
  from a crates.io endpoint that now returns 403, and z3 4.12.5 does not compile from source
  on aarch64-darwin. Use §2.
- **macOS.** `venir` and `vstd.vir` build and run there with the §2 scripts (z3 has an
  `arm64-osx` build); no CI job covers it.
- **The payload conformance corpus** is shared with a consumer; that both copies are equal
  is checked on each side against `manifest.json`, but keeping them equal is manual.
- **The book** (`docs/src/`) is prose. `limitations.md` is checked against the code only
  through the registry (§5).

## 8. Undocumented, or only in the authors' heads

Recorded so that it is a visible risk rather than a surprise:

- **Two `verus-lib` forks, and two unpinned branch heads.** `venir_build.sh` and
  `get_verus_std.sh` build whatever `Venir@master` and `Aristotelis2002/verus-lib@synced_main`
  are today; each prints the commit it built, so record those lines with a result. Nothing checks that the `vstd.vir` they produce matches the VIR Verno's locked
  `vir` writes. It does today (§1).
- **Why `venir` is a separate process at all** (a `rustc-dev`-linked toolchain different from
  Verno's) and the exact JSON it speaks are documented only in the source of
  `venir_communication.rs` and Venir's `src/stub_structs.rs`.
- **`RUSTC_BOOTSTRAP=1`** is what lets the stable 1.82.0 toolchain build Verus' nightly
  features. It is set by the scripts and explained nowhere else.
- **Three registered refusals that no program reaches** (`match` and enums, a `let` in
  expression position, format-string types), and the reasons, are in the registry only.
- **The specification language's grammar** exists as the parser in `annotations/parsing/`;
  the book describes it by example.
- **`fv_std`'s functions are recognised by name**; their Noir bodies are placeholders. A
  rename there silently changes what Verno sees.
- **Known producer defects** found by the first solver runs and not fixed: the
  `loop_break`/`while_loop` report disagreement (§4), the unparsable `venir` line in
  `array_set_composite_types_3`, and Verus-internal names of the form `<word>%<word>`
  reaching counterexample output.
