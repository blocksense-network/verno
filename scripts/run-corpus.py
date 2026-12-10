#!/usr/bin/env python3
"""Run Verno's proof corpus and report three distinct outcomes.

    scripts/run-corpus.py                 # run everything, print a summary
    scripts/run-corpus.py --json out.json # also write a machine-readable report
    scripts/run-corpus.py --baseline test_programs/corpus-baseline.json   # compare; non-zero on a regression
    VERNO_CORPUS_RLIMIT=0.001 scripts/run-corpus.py --budget-drill test_programs/corpus-baseline.json
    scripts/run-corpus.py --self-test     # the classifier's own rules; needs no solver

Why this exists
---------------
An SMT-backed prover does not fail cleanly. A proof that used to succeed can stop
succeeding because the solver ran out of budget, because the machine was slower, or
because the program genuinely stopped being provable — and in Verno's own output all
three look the same: a resource-limit exhaustion is serialised as an ordinary `Error`
block, exactly like a failed proof.  A pass/fail harness therefore cannot tell a
regression from a timeout, which is what would make any post-upgrade report untrustworthy.

This runner separates them, and pins the resource limits so that the answer is
reproducible on a different machine.

Outcomes
--------
Every corpus entry lands in exactly one bucket:

  proved          the solver discharged every obligation
  not-proved      the solver ran and rejected the program
  timed-out       the solver ran out of budget (SMT rlimit) or wall clock.
                  *Never* counted as a lost proof.
  unsupported     the program uses a construct Verno does not implement; Verno signals
                  this by panicking out of `todo!("UNSUPPORTED: <construct>")`. Does not
                  move the proved/not-proved counts. The construct must be one listed in
                  test_programs/unsupported-constructs.json, or the run fails: a refusal
                  nobody registered is not a known limitation.
  no-solver       the whole Noir -> VIR pipeline completed but the `venir` binary is not
                  available on this machine, so the proof was never attempted. This is
                  the outcome on any machine where `venir`, `vstd.vir` and z3 have not been
                  built (see AGENTS.md). It is a *front-end* pass: it proves the compiler-facing half of Verno
                  still works, which is precisely what an upstream Noir bump can break.
  pipeline-error  Verno failed before reaching the solver: a parse, type-check,
                  monomorphisation or VIR-generation error, or a crash. This is the
                  bucket an upstream-bump regression lands in.

Pinned limits
-------------
See RLIMIT / WALL_CLOCK_TIMEOUT_SECS / MEMORY_LIMIT_MB below. `--rlimit` is an SMT *resource* count, not
wall-clock time, so it is reproducible across machines; the wall-clock timeout is only a
backstop for a hung process and any entry that hits it is reported as timed out.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import time
from dataclasses import asdict, dataclass
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent

# ---------------------------------------------------------------------------
# Pinned resource limits. Changing either of these invalidates a stored baseline.
# ---------------------------------------------------------------------------

#: Verus' SMT resource limit, passed through to `venir`. Verus' own default is 10 and
#: nothing in Verno sets it, so it is pinned here explicitly: an unpinned limit is the
#: difference between "this proof regressed" and "this machine was busier today".
def parse_limit(text: str) -> int | float:
    """A limit as a number: an `int` when it is one, so it prints and is stored as `10`.

    Verus' `--rlimit` is a float (and refuses 0), so a drill can lower it below 1."""
    value = float(text)
    if value <= 0:
        sys.exit(f"a resource limit must be positive, not {text!r}")
    return int(value) if value.is_integer() else value


RLIMIT = parse_limit(os.environ.get("VERNO_CORPUS_RLIMIT", "10"))

#: Wall-clock backstop per corpus entry, in seconds. Only reached if a process hangs;
#: the SMT rlimit above should bite first. A measured run took the whole corpus completing the
#: Noir->VIR pipeline in 43.4 s *in total*, so 120 s for a single entry is generous.
WALL_CLOCK_TIMEOUT_SECS = float(os.environ.get("VERNO_CORPUS_TIMEOUT_SECS", "120"))

#: Address-space ceiling for each process of an entry (verno, and the venir and z3 it starts,
#: each inherit their own copy of the limit; it is not a total across them), in
#: MiB. The largest process the 144-entry corpus starts peaks at 174 MiB resident on Linux
#: x86_64 (`peak_child_rss_mb` in the report); the ceiling is set far above that so it only ever stops a
#: runaway, and it is pinned so that a run on a machine with more memory cannot prove what
#: a run on a smaller one could not. An entry that hits it fails to allocate and lands in
#: `pipeline-error`, never in `not-proved`. Not enforced where `resource` is unavailable
#: (non-POSIX); the report records `null` then, and the baseline comparison refuses.
MEMORY_LIMIT_MB = int(os.environ.get("VERNO_CORPUS_MEMORY_MB", "8192"))
if MEMORY_LIMIT_MB <= 0:
    sys.exit(f"VERNO_CORPUS_MEMORY_MB must be positive, not {MEMORY_LIMIT_MB}")

#: Both limits can be overridden through the environment, which exists so that the
#: timeout/regression distinction can itself be tested: lower the budget and previously
#: passing entries must report as *timed out*, not as newly unprovable. A run with
#: overridden limits records them in its report, and `--baseline` refuses to compare two
#: runs whose limits differ, so an overridden run can never masquerade as a baseline.

# ---------------------------------------------------------------------------

SUCCESS_DIR = "formal_verify_success"
FAILURE_DIR = "formal_verify_failure"
#: Programs that use a construct Verno knowingly refuses, one or more per construct
#: in the registry below. Their only healthy outcome is `unsupported`, naming exactly
#: the construct the registry assigns them.
UNSUPPORTED_DIR = "formal_verify_unsupported"
CORPUS_KINDS = (SUCCESS_DIR, FAILURE_DIR, UNSUPPORTED_DIR)

#: The constructs Verno knowingly refuses, kept equal to the translator's source by
#: `cargo test -p formal_verification --lib unsupported_registry`.
REGISTRY_PATH = REPO_ROOT / "test_programs" / "unsupported-constructs.json"

#: Real Verno output, one file per outcome, for --self-test.
FIXTURES_DIR = Path(__file__).resolve().parent / "corpus-fixtures"

PROVED = "proved"
NOT_PROVED = "not-proved"
TIMED_OUT = "timed-out"
UNSUPPORTED = "unsupported"
NO_SOLVER = "no-solver"
PIPELINE_ERROR = "pipeline-error"

OUTCOMES = [PROVED, NOT_PROVED, TIMED_OUT, UNSUPPORTED, NO_SOLVER, PIPELINE_ERROR]

#: Verus serialises a resource-limit exhaustion as an ordinary error block. This is the
#: only string that distinguishes it from a genuine unprovable result.
RLIMIT_MARKER = "Resource limit (rlimit) exceeded"

#: Verno reports "the solver could not be started" distinctly from "the solver said no".
NO_SOLVER_MARKER = "Failed to start the Venir binary"

#: How Verno signals an unimplemented construct: `todo!()` and `unimplemented!()` both
#: panic with "not yet implemented". Verno's own `todo!()`s carry an `UNSUPPORTED:` prefix
#: naming the construct, so the harness can report *which* one was hit rather than just
#: that something was missing — see docs/src/limitations.md. `unreachable!()` is kept
#: separate: it means an invariant Verno believed was broken, which is a bug, not a
#: documented limitation.
UNSUPPORTED_MARKERS = [
    "not yet implemented",
]

SUCCESS_MARKER = "Verification successful!"


@dataclass
class Result:
    name: str
    kind: str  # "success" or "failure" corpus
    outcome: str
    seconds: float
    exit_code: int | None
    detail: str
    #: For an `unsupported` entry, the construct its refusal named; else None.
    construct: str | None = None


UNSUPPORTED_PREFIX = "UNSUPPORTED: "


def construct_of(output: str) -> str | None:
    """The construct a refusal names: the text after `UNSUPPORTED: ` to the end of its line.

    The same rule as `payload::panic_report::unsupported_construct` and the registry test
    in `formal_verification`; the payload cross-check compares the two on every run."""
    position = output.find(UNSUPPORTED_PREFIX)
    if position < 0:
        return None
    named = output[position + len(UNSUPPORTED_PREFIX):].split("\n", 1)[0].strip()
    return named or None


@dataclass
class Registry:
    #: construct -> its registry entry
    constructs: dict
    #: unsupported corpus entry name -> the construct it must stop at
    entry_construct: dict


def load_registry(path: Path = REGISTRY_PATH) -> Registry:
    data = json.loads(path.read_text())
    if data.get("schema") != "verno.unsupported-constructs/v1":
        sys.exit(f"{path}: unrecognised schema {data.get('schema')!r}")
    constructs = {entry["construct"]: entry for entry in data["constructs"]}
    entry_construct = {}
    for entry in data["constructs"]:
        for name in entry["corpus_entries"]:
            entry_construct[name] = entry["construct"]
    return Registry(constructs, entry_construct)


def unsupported_problems(results: list[Result], registry: Registry, complete: bool) -> list[str]:
    """Everything wrong with how this run met the constructs Verno refuses.

    * A refusal anywhere in the corpus must name a registered construct. One that names
      none (a bare `not yet implemented`, which a Noir dependency's own `todo!()` also
      prints) or an unregistered one is not a known limitation, and is not allowed to
      hide in the `unsupported` bucket.
    * Every entry of the unsupported corpus must report `unsupported` and exactly the
      construct the registry assigns it.
    * In a complete (unfiltered) run every registered entry must have run, and there
      must be at least one: a check over nothing passes by default.
    """
    problems: list[str] = []
    for result in results:
        if result.outcome == UNSUPPORTED and result.construct not in registry.constructs:
            problems.append(
                f"{result.kind}/{result.name}: refused a construct that is not in "
                f"{REGISTRY_PATH.name}: {result.construct!r} — {result.detail}"
            )
    seen = set()
    for result in results:
        if result.kind != UNSUPPORTED_DIR:
            continue
        seen.add(result.name)
        expected = registry.entry_construct.get(result.name)
        if expected is None:
            problems.append(f"{result.kind}/{result.name}: no registered construct claims it")
        elif result.outcome != UNSUPPORTED or result.construct != expected:
            problems.append(
                f"{result.kind}/{result.name}: expected unsupported {expected!r}, "
                f"got {result.outcome} {result.construct!r} — {result.detail}"
            )
    if complete:
        if not seen:
            problems.append(f"no {UNSUPPORTED_DIR} entry ran; nothing about unsupported "
                            "constructs was checked")
        for name in sorted(set(registry.entry_construct) - seen):
            problems.append(f"{UNSUPPORTED_DIR}/{name}: registered, but not run")
    return problems


def drill_verdict(baseline: dict, results: list[Result]) -> list[str]:
    """Whether a run under a *lowered* solver budget kept timeouts apart from lost proofs.

    Every entry the baseline recorded as proved must have run, and must now be either
    still proved or timed out by the solver's rlimit. A wall-clock kill (no exit code) is
    not evidence that the solver saw the budget, and an entry with no verdict at all is
    not a pass. At least one entry must actually have timed out, or the lowered budget
    never reached the solver and the drill showed nothing.
    """
    problems: list[str] = []
    now = {(r.kind, r.name): r for r in results}
    budget_bit = 0
    for entry in baseline["results"]:
        if entry["outcome"] != PROVED:
            continue
        key = (entry["kind"], entry["name"])
        label = f"{entry['kind']}/{entry['name']}"
        result = now.get(key)
        if result is None:
            problems.append(f"{label}: proved in the baseline, not run in the drill")
        elif result.outcome == TIMED_OUT and result.exit_code is None:
            problems.append(f"{label}: killed by the wall clock, not stopped by the rlimit")
        elif result.outcome == TIMED_OUT:
            budget_bit += 1
        elif result.outcome != PROVED:
            problems.append(
                f"{label}: proved in the baseline, {result.outcome} under a lower budget "
                f"— {result.detail}"
            )
    if budget_bit == 0:
        problems.append(
            "no previously-proved entry timed out: the lowered rlimit never bit, so the "
            "drill demonstrated nothing"
        )
    return problems


def limit_process_memory() -> None:
    """Runs in the child before exec: pin its address space, inherited by venir and z3."""
    import resource

    ceiling = MEMORY_LIMIT_MB * 1024 * 1024
    resource.setrlimit(resource.RLIMIT_AS, (ceiling, ceiling))


def memory_limit_enforced() -> int | None:
    try:
        import resource
    except ImportError:
        return None
    hard = resource.getrlimit(resource.RLIMIT_AS)[1]
    if hard != resource.RLIM_INFINITY and hard < MEMORY_LIMIT_MB * 1024 * 1024:
        # Running under a lower ceiling than the one recorded would make the record a lie.
        sys.exit(
            f"this shell's hard address-space limit ({hard // (1024 * 1024)} MiB) is below "
            f"the pinned {MEMORY_LIMIT_MB} MiB; raise it (ulimit -v) rather than the pin"
        )
    return MEMORY_LIMIT_MB


def peak_child_rss_mb() -> int | None:
    try:
        import resource
    except ImportError:
        return None
    # ru_maxrss is in KiB on Linux.
    return resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024


def find_verno() -> Path:
    """Locate the `verno` binary, preferring an explicit override."""
    if override := os.environ.get("VERNO_BIN"):
        return Path(override)
    for profile in ("release", "debug"):
        candidate = REPO_ROOT / "target" / profile / "verno"
        if candidate.exists():
            return candidate
    sys.exit(
        "could not find a `verno` binary; run `cargo build` first, "
        "or set VERNO_BIN to its path"
    )


def corpus_entries(kind: str) -> list[Path]:
    directory = REPO_ROOT / "test_programs" / kind
    if not directory.is_dir():
        return []
    return sorted(
        entry
        for entry in directory.iterdir()
        if entry.is_dir() and (entry / "Nargo.toml").exists()
    )


def classify(kind: str, exit_code: int | None, output: str, timed_out: bool) -> tuple[str, str]:
    """Map one run to an outcome and a one-line reason.

    Order matters: a timeout and an unsupported construct are both checked *before*
    anything is allowed to count as a lost proof.
    """
    if timed_out:
        return TIMED_OUT, f"wall clock exceeded {WALL_CLOCK_TIMEOUT_SECS}s"

    if RLIMIT_MARKER in output:
        return TIMED_OUT, f"solver rlimit {RLIMIT} exhausted"

    if "UNSUPPORTED:" in output:
        # Verno names the construct it could not handle.
        return UNSUPPORTED, first_line_containing(output, "UNSUPPORTED:")
    for marker in UNSUPPORTED_MARKERS:
        if marker in output:
            return UNSUPPORTED, first_line_containing(output, marker)

    if NO_SOLVER_MARKER in output:
        return NO_SOLVER, "Noir -> VIR pipeline completed; `venir` not available"

    if SUCCESS_MARKER in output:
        return PROVED, "verification successful"

    if exit_code == 0:
        # The success corpus asserts only `exit 0`, so an entry can pass without printing
        # the success banner. Treat that as proved but say so.
        return PROVED, "exited 0 without a success banner"

    # A non-zero exit that is not any of the above. Distinguish "the solver rejected it"
    # from "Verno never got as far as the solver": only the latter is a port regression.
    if "error:" in output or "Aborting due to" in output:
        return (NOT_PROVED if reached_solver(output) else PIPELINE_ERROR), first_error_line(output)

    return PIPELINE_ERROR, first_error_line(output) or f"exit {exit_code}"


def reached_solver(output: str) -> bool:
    """True when Verno got as far as running the solver.

    Verno prints verification diagnostics only after `venir` has answered, so any output
    naming a pre-solver phase means the pipeline itself failed.
    """
    pre_solver_markers = (
        "Non-ghost function",
        "cannot compile crate",
        "no binary packages",
        "no verifiable functions",
        "cannot find a Nargo.toml",
    )
    if any(marker in output for marker in pre_solver_markers):
        return False
    return "Verification failed" in output or "Verification crashed" in output


def first_error_line(output: str) -> str:
    for line in output.splitlines():
        stripped = line.strip()
        if stripped.startswith("error") or stripped.startswith("Error"):
            return stripped[:200]
    for line in output.splitlines():
        if line.strip():
            return line.strip()[:200]
    return ""


def first_line_containing(output: str, needle: str) -> str:
    for line in output.splitlines():
        if needle in line:
            return line.strip()[:200]
    return needle


def run_entry(verno: Path, entry: Path, kind: str) -> Result:
    command = [
        str(verno),
        "--program-dir",
        str(entry),
        "formal-verify",
        "--",
        "--rlimit",
        str(RLIMIT),
    ]
    # A report left by an earlier run must never stand in for this one: a run that dies
    # before writing would otherwise be cross-checked against the previous run's report.
    (entry / "target" / PAYLOAD_FILE).unlink(missing_ok=True)
    started = time.monotonic()
    timed_out = False
    try:
        completed = subprocess.run(
            command,
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            timeout=WALL_CLOCK_TIMEOUT_SECS,
            preexec_fn=limit_process_memory if memory_limit_enforced() else None,
        )
        output = completed.stdout + completed.stderr
        exit_code = completed.returncode
    except subprocess.TimeoutExpired as expired:
        timed_out = True
        output = (expired.stdout or "") + (expired.stderr or "")
        if isinstance(output, bytes):
            output = output.decode("utf-8", "replace")
        exit_code = None
    elapsed = time.monotonic() - started

    outcome, detail = classify(kind, exit_code, output, timed_out)
    construct = construct_of(output) if outcome == UNSUPPORTED else None
    return Result(entry.name, kind, outcome, round(elapsed, 3), exit_code, detail, construct)


def expected_outcomes(kind: str) -> set[str]:
    """What a healthy run looks like for each half of the corpus.

    `no-solver` is expected for both halves on a machine without `venir`: it means the
    compiler-facing half of Verno worked and the proof was simply never attempted.
    """
    if kind == SUCCESS_DIR:
        return {PROVED, NO_SOLVER}
    if kind == UNSUPPORTED_DIR:
        # A refusal happens while VIR is generated, before the solver, so it is the
        # same with or without `venir`.
        return {UNSUPPORTED}
    # The failure corpus asserts only that Verno rejects the program. Some of its entries
    # are rejected before the solver is ever reached (`exec_function_in_attribute` is
    # rejected during monomorphisation), which is the behaviour those entries are testing,
    # so `pipeline-error` is an expected outcome on this side. The baseline comparison is
    # what catches an entry moving *between* these buckets.
    return {NOT_PROVED, NO_SOLVER, PIPELINE_ERROR}


# ---------------------------------------------------------------------------
# The structured payload, cross-checked against this classifier
# ---------------------------------------------------------------------------

PAYLOAD_SCHEMA = "codetracer.verification/v1"
PAYLOAD_FILE = "verno-report.json"


def check_payloads(results: list[Result]) -> tuple[int, list[str]]:
    """Compare each entry's structured report against what this script classified.

    This is the regression guard for the payload emitter, and it is cheap because the
    corpus has already run: every entry has just written a
    `target/verno-report.json`, and every entry has just been classified from text
    by `classify()` above. The two are computed by completely different means —
    one from values inside Verno, the other by matching strings in its output —
    so an agreement across the whole corpus is worth something, and a
    disagreement is a real defect in one of them.

    Two ways to fail, and the second matters as much as the first:

    * any entry whose payload names a different outcome than the text did;
    * **zero payloads found at all**, which would mean the emitter has stopped
      running and would otherwise let this check pass vacuously — the failure
      mode this project has already found five times.

    A *missing* payload for some entries is only reported. An entry that panics
    hard enough to take the process down before the hook runs would have none,
    and that is a fact about that entry rather than a fault in the emitter.
    """
    agreed = 0
    missing: list[str] = []
    problems: list[str] = []

    for result in results:
        report_path = (
            REPO_ROOT / "test_programs" / result.kind / result.name / "target" / PAYLOAD_FILE
        )
        if not report_path.exists():
            missing.append(f"{result.kind}/{result.name}")
            continue
        try:
            payload = json.loads(report_path.read_text())
        except (OSError, json.JSONDecodeError) as error:
            problems.append(f"{result.kind}/{result.name}: unreadable report ({error})")
            continue
        if payload.get("schema") != PAYLOAD_SCHEMA:
            problems.append(
                f"{result.kind}/{result.name}: report declares schema "
                f"{payload.get('schema')!r}, expected {PAYLOAD_SCHEMA!r}"
            )
            continue
        if payload.get("outcome") != result.outcome:
            problems.append(
                f"{result.kind}/{result.name}: report says {payload.get('outcome')!r} "
                f"where the classifier read {result.outcome!r} — {result.detail}"
            )
            continue
        if result.outcome == UNSUPPORTED:
            # The construct read from the text and the one Verno put in its finding come
            # from different code; they must name the same thing.
            named = [f.get("construct") for f in payload.get("findings", [])
                     if f.get("kind") == "limitation"]
            if named != [result.construct]:
                problems.append(
                    f"{result.kind}/{result.name}: report names {named!r} where the "
                    f"classifier read {result.construct!r}"
                )
                continue
        agreed += 1

    print()
    print(
        f"structured reports: {agreed} of {len(results)} agree with the classifier"
        + (f", {len(missing)} absent" if missing else "")
    )
    for problem in problems:
        print(f"  {problem}")
    if missing and len(missing) <= 10:
        for name in missing:
            print(f"  no report written: {name}")

    if results and len(missing) == len(results):
        problems.append(
            "no entry produced a structured report at all; the emitter is not running, "
            "and this check would otherwise have passed by finding nothing to check"
        )
        print(f"  {problems[-1]}")

    return agreed, problems


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--json", type=Path, help="write the full report here")
    parser.add_argument(
        "--baseline",
        type=Path,
        help="compare against a previous --json report and fail on a regression",
    )
    parser.add_argument("--filter", help="only run entries whose name contains this")
    parser.add_argument(
        "--no-payload-check",
        action="store_true",
        help=(
            "skip the cross-check of each entry's structured report against "
            "this script's own classification of its text"
        ),
    )
    parser.add_argument(
        "--write-baseline",
        type=Path,
        help="write this run out as a baseline (implies --json)",
    )
    parser.add_argument(
        "--budget-drill",
        type=Path,
        metavar="BASELINE",
        help=(
            "run every entry BASELINE records as proved under a solver budget lowered with "
            "VERNO_CORPUS_RLIMIT, and fail unless each one stays proved or times out — "
            "never turns not-proved — and at least one times out"
        ),
    )
    args = parser.parse_args()

    registry = load_registry()

    if args.budget_drill:
        if args.filter or args.write_baseline or args.baseline:
            sys.exit("--budget-drill runs every proved entry and records nothing; "
                     "it does not combine with --filter, --baseline or --write-baseline")
        return run_budget_drill(json.loads(args.budget_drill.read_text()), args)

    verno = find_verno()
    print(f"verno:   {verno}")
    print(f"rlimit:  {RLIMIT}   wall clock: {WALL_CLOCK_TIMEOUT_SECS}s   "
          f"memory: {memory_limit_enforced()} MiB   (pinned)")
    print()

    results: list[Result] = []
    started = time.monotonic()
    for kind in CORPUS_KINDS:
        for entry in corpus_entries(kind):
            if args.filter and args.filter not in entry.name:
                continue
            result = run_entry(verno, entry, kind)
            results.append(result)
            print(f"  {result.outcome:<15} {kind}/{result.name}")
    total_seconds = time.monotonic() - started

    print()
    print(f"{len(results)} entries in {total_seconds:.1f}s")
    for outcome in OUTCOMES:
        count = sum(1 for r in results if r.outcome == outcome)
        if count:
            print(f"  {outcome:<15} {count}")

    unexpected = [r for r in results if r.outcome not in expected_outcomes(r.kind)]
    if unexpected:
        print()
        print("Entries whose outcome is not what this half of the corpus expects:")
        for result in unexpected:
            print(f"  {result.kind}/{result.name}: {result.outcome} — {result.detail}")

    report = {
        "rlimit": RLIMIT,
        "wall_clock_timeout_secs": WALL_CLOCK_TIMEOUT_SECS,
        "memory_limit_mb": memory_limit_enforced(),
        "total_seconds": round(total_seconds, 1),
        # Informational, never compared: the largest resident set of any one process
        # the corpus started, so the memory ceiling above can be judged against it.
        "peak_child_rss_mb": peak_child_rss_mb(),
        "counts": {o: sum(1 for r in results if r.outcome == o) for o in OUTCOMES},
        "results": [asdict(r) for r in results],
    }

    for destination in (args.json, args.write_baseline):
        if destination:
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
            print(f"\nwrote {destination}")

    payload_problems: list[str] = []
    if not args.no_payload_check:
        _, payload_problems = check_payloads(results)

    refusal_problems = unsupported_problems(results, registry, complete=not args.filter)
    print()
    print(
        f"unsupported constructs: {sum(1 for r in results if r.outcome == UNSUPPORTED)} "
        f"refusals, {len(refusal_problems)} problems against {REGISTRY_PATH.name}"
    )
    for problem in refusal_problems:
        print(f"  {problem}")

    comparison = None
    if args.baseline:
        comparison = compare_to_baseline(json.loads(args.baseline.read_text()), results)
    return final_exit_code(comparison, bool(unexpected), payload_problems, refusal_problems)


#: Exit status when the ONLY failure is a disagreement between an entry's structured
#: report and the text classification. Still a failure; kept apart from 1 so that a
#: known, open disagreement (see AGENTS.md) cannot be mistaken for a regression, and a
#: regression cannot hide behind it.
EXIT_REPORT_DISAGREEMENT = 3


def final_exit_code(
    comparison: int | None, unexpected: bool, payload_problems: list[str],
    refusal_problems: list[str],
) -> int:
    """1 for a regression, a refused comparison or a refusal problem; 3 if the reports
    disagree and nothing else failed; 0 otherwise."""
    if comparison is not None:
        failed = comparison != 0
    else:
        failed = unexpected
    if failed or refusal_problems:
        return 1
    if payload_problems:
        return EXIT_REPORT_DISAGREEMENT
    return 0


def run_budget_drill(baseline: dict, args: argparse.Namespace) -> int:
    """`--budget-drill`: the timeout/regression distinction, demonstrated on the real corpus."""
    if not RLIMIT < baseline.get("rlimit", 0):
        print(
            f"BUDGET DRILL REFUSED: rlimit {RLIMIT} is not lower than the baseline's "
            f"{baseline.get('rlimit')}; set VERNO_CORPUS_RLIMIT to a lower value"
        )
        return 2
    if (baseline.get("wall_clock_timeout_secs") != WALL_CLOCK_TIMEOUT_SECS
            or baseline.get("memory_limit_mb") != memory_limit_enforced()):
        print("BUDGET DRILL REFUSED: only the rlimit may differ from the baseline's limits")
        return 2

    verno = find_verno()
    print(f"verno:   {verno}")
    print(f"rlimit:  {RLIMIT} (lowered from the baseline's {baseline['rlimit']})   "
          f"wall clock: {WALL_CLOCK_TIMEOUT_SECS}s   memory: {memory_limit_enforced()} MiB")
    print()
    results: list[Result] = []
    started = time.monotonic()
    for entry in baseline["results"]:
        if entry["outcome"] != PROVED:
            continue
        directory = REPO_ROOT / "test_programs" / entry["kind"] / entry["name"]
        if not (directory / "Nargo.toml").exists():
            continue  # reported by drill_verdict as not run
        result = run_entry(verno, directory, entry["kind"])
        results.append(result)
        print(f"  {result.outcome:<15} {entry['kind']}/{entry['name']}")
    print()
    print(f"{len(results)} previously-proved entries in {time.monotonic() - started:.1f}s")
    for outcome in OUTCOMES:
        count = sum(1 for r in results if r.outcome == outcome)
        if count:
            print(f"  {outcome:<15} {count}")
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps({
            "budget_drill": True,
            "rlimit": RLIMIT,
            "baseline_rlimit": baseline["rlimit"],
            "results": [asdict(r) for r in results],
        }, indent=2, sort_keys=True) + "\n")

    payload_problems: list[str] = []
    if not args.no_payload_check:
        _, payload_problems = check_payloads(results)

    problems = drill_verdict(baseline, results)
    print("\n--- budget drill ---")
    for problem in problems + payload_problems:
        print(f"  {problem}")
    if problems:
        return 1
    if payload_problems:
        return EXIT_REPORT_DISAGREEMENT
    print("every previously-proved entry stayed proved or timed out; none was reported "
          "as a lost proof")
    return 0


def compare_to_baseline(baseline: dict, results: list[Result]) -> int:
    """Report regressions against a recorded baseline.

    Two rules make this trustworthy, and they are the reason the harness exists:

    * **A timeout is never reported as a lost proof.** An entry that was proved and now
      times out is listed under its own heading and does not fail the run: what changed is
      the solver's budget, not the program. Only a proof that the solver *ran* and rejected
      counts as a regression.
    * **An entry may never disappear.** Anything in the baseline that this run did not
      produce is reported and fails, so a corpus entry cannot be quietly dropped to make
      the numbers look better.

    A run without a solver (`no-solver`) is a partial result, not a pass: it says the whole
    Noir -> VIR pipeline worked and the proof was never attempted. Moving in or out of that
    state is reported separately from a regression, because it reflects the machine rather
    than the code.
    """
    if (
        baseline.get("rlimit") != RLIMIT
        or baseline.get("wall_clock_timeout_secs") != WALL_CLOCK_TIMEOUT_SECS
        or baseline.get("memory_limit_mb") != memory_limit_enforced()
    ):
        print(
            "\nBASELINE MISMATCH: this run used different resource limits than the "
            f"baseline (baseline rlimit={baseline.get('rlimit')}, "
            f"timeout={baseline.get('wall_clock_timeout_secs')}s, "
            f"memory={baseline.get('memory_limit_mb')} MiB). "
            "The comparison would not be meaningful."
        )
        return 1

    before = {(r["kind"], r["name"]): r["outcome"] for r in baseline["results"]}
    before_detail = {(r["kind"], r["name"]): r.get("detail", "") for r in baseline["results"]}
    after = {(r.kind, r.name): r for r in results}

    regressions: list[str] = []
    timeouts: list[str] = []
    improvements: list[str] = []
    solver_availability: list[str] = []
    dropped: list[str] = []

    attempted = {PROVED, NOT_PROVED}

    for key, old_outcome in before.items():
        kind, name = key
        current = after.get(key)
        if current is None:
            dropped.append(f"{kind}/{name} (was {old_outcome})")
            continue
        new_outcome = current.outcome
        if new_outcome == old_outcome == PIPELINE_ERROR and current.detail != before_detail[key]:
            # A recorded failure is only "unchanged" if it fails the same way: otherwise
            # a new break on an entry that was already broken would pass unseen.
            regressions.append(
                f"{kind}/{name}: pipeline-error with a different cause — was "
                f"{before_detail[key]!r}, now {current.detail!r}"
            )
            continue
        if new_outcome == old_outcome:
            continue

        label = f"{kind}/{name}: {old_outcome} -> {new_outcome}"
        if current.detail:
            label += f" — {current.detail}"

        acceptable = expected_outcomes(kind)
        old_ok = old_outcome in acceptable
        new_ok = new_outcome in acceptable

        if new_outcome == TIMED_OUT:
            timeouts.append(label)
        elif new_outcome == PIPELINE_ERROR and old_outcome != PIPELINE_ERROR:
            # Verno stopped reaching the solver at all. This is what an unabsorbed upstream
            # change looks like, and it is a regression even on the failure corpus, where
            # `pipeline-error` is otherwise an accepted outcome.
            regressions.append(label)
        elif old_outcome == NO_SOLVER and new_outcome in attempted and new_ok:
            solver_availability.append(f"{label}  (a solver became available)")
        elif old_outcome in attempted and new_outcome == NO_SOLVER:
            solver_availability.append(
                f"{label}  (no solver on this machine — this run proves LESS than the baseline)"
            )
        elif old_ok and not new_ok:
            regressions.append(label)
        elif new_ok and not old_ok:
            improvements.append(label)
        else:
            regressions.append(label)

    new_entries = [k for k in after if k not in before]

    print("\n--- against baseline ---")
    if dropped:
        print("MISSING (in the baseline, not run now — never drop a corpus entry silently):")
        for line in dropped:
            print(f"  {line}")
    if timeouts:
        print("TIMED OUT (solver budget, NOT a lost proof):")
        for line in timeouts:
            print(f"  {line}")
    if solver_availability:
        print("SOLVER AVAILABILITY CHANGED (not a code change):")
        for line in solver_availability:
            print(f"  {line}")
    if improvements:
        print("IMPROVED:")
        for line in improvements:
            print(f"  {line}")
    if new_entries:
        print(f"NEW: {len(new_entries)} entries not in the baseline")
    if regressions:
        print("REGRESSIONS:")
        for line in regressions:
            print(f"  {line}")
        return 1
    if dropped:
        return 1
    print("no regressions")
    return 0


def self_test() -> int:
    """Assert the outcome classifier and the baseline comparison behave as documented.

    These are the properties the whole harness exists for, so they are checked without
    needing a solver — which matters, because the CI job runs without `venir`, and the
    classifier would otherwise be untested there.
    """
    failures: list[str] = []

    def check(label: str, actual, expected) -> None:
        if actual != expected:
            failures.append(f"{label}: expected {expected!r}, got {actual!r}")

    # Verus reports a resource-limit exhaustion as an ordinary error block. The wording is
    # `air/src/main.rs` in the pinned verus-lib revision:
    #   "Resource limit (rlimit) exceeded; consider rerunning with --profile for more details"
    rlimit_output = (
        "error: function body check: Resource limit (rlimit) exceeded; "
        "consider rerunning with --profile for more details\n"
        "Error: Verification failed due to 1 previous errors!\n"
    )
    outcome, _ = classify(SUCCESS_DIR, 1, rlimit_output, timed_out=False)
    check("rlimit exhaustion is a timeout, not a lost proof", outcome, TIMED_OUT)

    # A genuinely failed proof looks almost the same, minus that one string.
    lost_proof_output = (
        "error: postcondition not satisfied\n"
        "Error: Verification failed due to 1 previous errors!\n"
    )
    outcome, _ = classify(SUCCESS_DIR, 1, lost_proof_output, timed_out=False)
    check("a failed proof is not-proved", outcome, NOT_PROVED)

    # An unsupported construct panics out of a `todo!()`.
    unsupported_output = (
        "The application panicked (crashed).\n"
        "Message:  not yet implemented: Vectors are not supported by Verno\n"
    )
    outcome, _ = classify(SUCCESS_DIR, 101, unsupported_output, timed_out=False)
    check("an unsupported construct is unsupported", outcome, UNSUPPORTED)

    # A front-end failure is the bucket an upstream-bump regression lands in.
    pipeline_output = "error: Expected type tuple, found type 5\nAborting due to 1 previous error\n"
    outcome, _ = classify(SUCCESS_DIR, 1, pipeline_output, timed_out=False)
    check("a front-end error is a pipeline error", outcome, PIPELINE_ERROR)

    outcome, _ = classify(SUCCESS_DIR, None, "", timed_out=True)
    check("a wall-clock kill is a timeout", outcome, TIMED_OUT)

    # --- the comparison ---------------------------------------------------------
    baseline = {
        "rlimit": RLIMIT,
        "wall_clock_timeout_secs": WALL_CLOCK_TIMEOUT_SECS,
        "memory_limit_mb": memory_limit_enforced(),
        "results": [
            {"kind": SUCCESS_DIR, "name": "was_proved_now_times_out", "outcome": PROVED},
            {"kind": SUCCESS_DIR, "name": "was_proved_now_fails", "outcome": PROVED},
            {"kind": SUCCESS_DIR, "name": "was_proved_still_proved", "outcome": PROVED},
            {"kind": SUCCESS_DIR, "name": "unsupported_all_along", "outcome": UNSUPPORTED},
        ],
    }
    now = [
        Result("was_proved_now_times_out", SUCCESS_DIR, TIMED_OUT, 0.0, None, ""),
        Result("was_proved_now_fails", SUCCESS_DIR, NOT_PROVED, 0.0, 1, ""),
        Result("was_proved_still_proved", SUCCESS_DIR, PROVED, 0.0, 0, ""),
        Result("unsupported_all_along", SUCCESS_DIR, UNSUPPORTED, 0.0, 101, ""),
    ]
    print("\n(the comparison below is the self-test's synthetic corpus)")
    exit_code = compare_to_baseline(baseline, now)
    check("a real lost proof fails the comparison", exit_code, 1)

    # ...and with the genuinely-lost proof removed, a timeout alone must NOT fail it.
    baseline_no_regression = dict(baseline)
    baseline_no_regression["results"] = [
        r for r in baseline["results"] if r["name"] != "was_proved_now_fails"
    ]
    now_no_regression = [r for r in now if r.name != "was_proved_now_fails"]
    exit_code = compare_to_baseline(baseline_no_regression, now_no_regression)
    check("a timeout alone does not fail the comparison", exit_code, 0)

    # An entry present in the baseline but not in this run must never pass silently.
    exit_code = compare_to_baseline(baseline_no_regression, now_no_regression[:1])
    check("a dropped corpus entry fails the comparison", exit_code, 1)

    # A run under different limits must refuse to be compared at all.
    mismatched = dict(baseline_no_regression)
    mismatched["rlimit"] = RLIMIT + 1
    exit_code = compare_to_baseline(mismatched, now_no_regression)
    check("mismatched resource limits refuse comparison", exit_code, 1)
    mismatched = dict(baseline_no_regression)
    mismatched["memory_limit_mb"] = (memory_limit_enforced() or 0) + 1
    exit_code = compare_to_baseline(mismatched, now_no_regression)
    check("a mismatched memory limit refuses comparison", exit_code, 1)

    # --- real output, one fixture per outcome -------------------------------------
    # Hand-written lines above say what the rules are; these say the rules hold for
    # what Verno actually prints. Same classify(), same construct_of().
    manifest = json.loads((FIXTURES_DIR / "manifest.json").read_text())
    fixtures = manifest["fixtures"]
    check("one real fixture for each of the six outcomes",
          sorted(f["outcome"] for f in fixtures), sorted(OUTCOMES))
    for fixture in fixtures:
        output = (FIXTURES_DIR / fixture["file"]).read_text()
        outcome, _ = classify(SUCCESS_DIR, fixture["exit_code"], output, timed_out=False)
        check(f"real output {fixture['file']} classifies as {fixture['outcome']}",
              outcome, fixture["outcome"])
        construct = construct_of(output) if outcome == UNSUPPORTED else None
        check(f"real output {fixture['file']} names construct {fixture['construct']!r}",
              construct, fixture["construct"])

    outcome, _ = classify(SUCCESS_DIR, 1, "", timed_out=False)
    check("empty output is a pipeline error, never an answer", outcome, PIPELINE_ERROR)
    outcome, _ = classify(SUCCESS_DIR, 1, "Verification not successful\n", timed_out=False)
    check("text that only resembles the success banner is not proved", outcome != PROVED, True)

    # --- unsupported constructs, against the registry -------------------------------
    registry = load_registry()
    check("the registry lists constructs", len(registry.constructs) > 0, True)
    check("the registry names unsupported corpus entries", len(registry.entry_construct) > 0, True)
    some_entry, its_construct = sorted(registry.entry_construct.items())[0]
    other_construct = next(c for c in sorted(registry.constructs) if c != its_construct)

    message = f"Message:  not yet implemented: UNSUPPORTED: {its_construct}\nLocation: x.rs:1\n"
    check("the construct is read to the end of its line", construct_of(message), its_construct)
    check("output without the prefix names no construct",
          construct_of("not yet implemented\n"), None)

    def unsupported(name: str, kind: str, outcome: str, construct: str | None) -> Result:
        return Result(name, kind, outcome, 0.0, 101, "", construct)

    healthy = [
        unsupported(name, UNSUPPORTED_DIR, UNSUPPORTED, construct)
        for name, construct in sorted(registry.entry_construct.items())
    ]
    check("the registry's own corpus, as registered, has no problems",
          unsupported_problems(healthy, registry, complete=True), [])

    def problems_after(replace: Result) -> list[str]:
        run = [replace if r.name == replace.name else r for r in healthy]
        return unsupported_problems(run, registry, complete=True)

    check("an unsupported entry that reports a different construct fails",
          len(problems_after(unsupported(some_entry, UNSUPPORTED_DIR, UNSUPPORTED, other_construct))), 1)
    check("an unsupported entry misread as not-proved fails",
          len(problems_after(unsupported(some_entry, UNSUPPORTED_DIR, NOT_PROVED, None))), 1)
    check("a registered unsupported entry missing from the run fails",
          len(unsupported_problems(healthy[1:], registry, complete=True)), 1)
    check("...unless the run was filtered",
          unsupported_problems(healthy[1:], registry, complete=False), [])
    check("an unsupported corpus with no entries at all fails",
          len(unsupported_problems([], registry, complete=True)) > 0, True)
    unlisted = unsupported("x", SUCCESS_DIR, UNSUPPORTED, "a construct nobody registered")
    check("a refusal naming an unregistered construct fails, wherever it happens",
          len(unsupported_problems(healthy + [unlisted], registry, complete=True)), 1)
    bare = unsupported("y", FAILURE_DIR, UNSUPPORTED, None)
    check("a bare `not yet implemented` (e.g. from a Noir dependency) fails",
          len(unsupported_problems(healthy + [bare], registry, complete=True)), 1)

    # Unsupported entries must not move the counts the sync is judged by: adding them
    # to a run is not a regression, and an entry that was proved and now hits a refusal
    # IS one (a lost capability is not a limitation).
    with_unsupported = now_no_regression + healthy
    exit_code = compare_to_baseline(baseline_no_regression, with_unsupported)
    check("new unsupported entries are not a regression", exit_code, 0)
    lost = [unsupported(r.name, r.kind, UNSUPPORTED, its_construct)
            if r.name == "was_proved_still_proved" else r for r in now_no_regression]
    exit_code = compare_to_baseline(baseline_no_regression, lost)
    check("a proved entry that now hits a refusal is a regression", exit_code, 1)

    # A recorded pipeline-error is unchanged only if it fails the same way.
    failing_baseline = dict(baseline_no_regression)
    failing_baseline["results"] = [{"kind": SUCCESS_DIR, "name": "broken",
                                    "outcome": PIPELINE_ERROR, "detail": "error: old cause"}]
    same = [Result("broken", SUCCESS_DIR, PIPELINE_ERROR, 0.0, 1, "error: old cause")]
    other = [Result("broken", SUCCESS_DIR, PIPELINE_ERROR, 0.0, 1, "error: new cause")]
    check("a recorded pipeline-error failing the same way is unchanged",
          compare_to_baseline(failing_baseline, same), 0)
    check("a recorded pipeline-error failing a new way is a regression",
          compare_to_baseline(failing_baseline, other), 1)

    # Exit status: a report disagreement alone is 3, never 0 and never confused with 1.
    check("exit: clean", final_exit_code(0, False, [], []), 0)
    check("exit: regression", final_exit_code(1, False, [], []), 1)
    check("exit: report disagreement alone", final_exit_code(0, False, ["x"], []), 3)
    check("exit: regression and disagreement", final_exit_code(1, False, ["x"], []), 1)
    check("exit: refusal problem", final_exit_code(0, False, [], ["x"]), 1)
    check("exit: unexpected outcome without a baseline", final_exit_code(None, True, [], []), 1)

    # --- the budget drill -----------------------------------------------------------
    drill_baseline = {
        "results": [
            {"kind": SUCCESS_DIR, "name": "a", "outcome": PROVED},
            {"kind": SUCCESS_DIR, "name": "b", "outcome": PROVED},
            {"kind": FAILURE_DIR, "name": "c", "outcome": NOT_PROVED},
        ]
    }

    def drilled(a: str, b: str, a_exit: int | None = 1) -> list[Result]:
        return [Result("a", SUCCESS_DIR, a, 0.0, a_exit, ""),
                Result("b", SUCCESS_DIR, b, 0.0, 1, "")]

    check("drill: a proof that times out under a lower budget passes",
          drill_verdict(drill_baseline, drilled(TIMED_OUT, PROVED)), [])
    check("drill: a proof that turns not-proved under a lower budget fails",
          len(drill_verdict(drill_baseline, drilled(TIMED_OUT, NOT_PROVED))), 1)
    check("drill: a budget that never bit fails (nothing timed out)",
          len(drill_verdict(drill_baseline, drilled(PROVED, PROVED))), 1)
    check("drill: a wall-clock kill is not evidence the solver saw the budget",
          sum("wall clock" in p for p in
              drill_verdict(drill_baseline, drilled(TIMED_OUT, PROVED, a_exit=None))), 1)
    check("drill: an entry with no verdict fails",
          len(drill_verdict(drill_baseline, drilled(TIMED_OUT, NO_SOLVER))), 1)
    check("drill: a proved entry missing from the drill fails",
          len(drill_verdict(drill_baseline, drilled(TIMED_OUT, PROVED)[:1])), 1)

    print()
    if failures:
        for failure in failures:
            print(f"SELF-TEST FAILED  {failure}")
        return 1
    print("self-test: all outcome-classification properties hold")
    return 0


if __name__ == "__main__":
    if "--self-test" in sys.argv:
        sys.exit(self_test())
    sys.exit(main())
