"""Bounded written-input comparisons. Expected answers are never sent to Lean."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import time
import tomllib

sys.dont_write_bytecode = True
import scorecard

ROOT = Path(__file__).resolve().parents[1]
KORE = ROOT.parent / "semantics/kore"
CASES = {
    "priority": "c1-t409-alone",
    "rewrite": "t420-priority-numerals",
    "int": "c29-h0-int-add",
    "bool": "c44-h1-bool-not-literal",
    "string": "c870-cases2-t730-string-concat",
    "bytes": "c2085-g11-bytes-dv-read",
    "list": "c10100-t34-list-size-repeated-item-applied",
    "set": "c7899-collwrite5-set-size",
    "map": "c60-c1-map-lookup-present",
    "rangemap": "c1401-rangebuf-rangemap-lookup-find-range",
    "mint": "c1025-minthost-t498-compare-bitwise",
    "float": "c1001-float-integral-max-min-root",
    "malformed": "n20-arity",
    "nomodel": "t840-axiom-denotes-empty-set",
    "legacy": "c01-fn-prio",
    "legacy-hooks": "c05-hooks",
    "t397-default": "c126-kdefaults-t397-functional-value",
}


def rows(budget):
    flow = scorecard.collect_flow_cases(KORE, scorecard.load_reading_map(KORE))
    cases = {c["id"].split("/")[1]: c for c in flow + scorecard.collect_legacy_cases(KORE)
             if not c["readings"]}
    for family, name in CASES.items():
        c = cases[name]
        control = KORE / c["id"]
        # Some controls only have end.toml. These selections have no explicit assignments.
        inputs = tomllib.loads(control.read_text())["inputs"] if control.exists() else {"READINGS": "readings{}()"}
        yield "\t".join([family, c["def_path"], c["module"], c["start_path"],
                         inputs["READINGS"], ",".join(c["readings"]), str(budget)])


def isolated(binary, args, lines, deadline):
    """Independent processes avoid atomic reference counts on a shared program.

    Each timeout also charges program loading. A killed process supplies no
    claim about either replay, even if it wrote part of an answer.
    """
    def run(line):
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return json.dumps({"id": line.split("\t", 1)[0], "liftError": "suite timeout"}) + "\n"
        try:
            child = subprocess.run([binary, "compare", args.definition], input=line + "\n", text=True,
                                   stdout=subprocess.PIPE, timeout=min(remaining, args.case_ms / 1000))
            if child.returncode == 0:
                return child.stdout
            error = f"process exit {child.returncode}"
        except subprocess.TimeoutExpired:
            error = "suite timeout" if time.monotonic() >= deadline else "process timeout"
        return json.dumps({"id": line.split("\t", 1)[0], "liftError": error}) + "\n"

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        return "".join(pool.map(run, lines))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("definition", type=Path)
    parser.add_argument("--budget", type=int, default=200)
    parser.add_argument("--case-ms", type=int, default=30000, help="per-case deadline in milliseconds (includes load in isolated mode)")
    parser.add_argument("--timeout", type=float, default=180, help="whole suite, seconds")
    parser.add_argument("--jobs", type=int, default=6,
                        help="isolated Lean processes (default 6, use 0 for one shared timed batch)")
    args = parser.parse_args()
    if args.jobs < 0 or args.case_ms <= 0 or args.timeout <= 0:
        parser.error("jobs must be nonnegative and deadlines must be positive")
    binary = ROOT / ".lake/build/bin/kore-lean"
    data = "".join(line + "\n" for line in rows(args.budget))
    started = time.monotonic()
    failed = False
    if args.jobs:
        output = isolated(binary, args, data.splitlines(), started + args.timeout)
    else:
        try:
            run = subprocess.run([binary, "compare", args.definition, "--batch-ms", str(args.case_ms)],
                                 input=data, text=True, stdout=subprocess.PIPE, timeout=args.timeout)
            output = run.stdout
            failed = run.returncode != 0
        except subprocess.TimeoutExpired as e:
            print("suite timed out", file=sys.stderr)
            output = (e.stdout or b"").decode()
            failed = True
    elapsed = time.monotonic() - started
    print(output, end="")
    results = [json.loads(line) for line in output.splitlines()]
    passed = sum(r.get("agree") is True and r.get("replay") is True and r.get("outerReplay") is True
                 for r in results)
    print(f"{passed}/{len(CASES)} agree in {elapsed:.3f}s", file=sys.stderr)
    return int(failed or passed != len(CASES)
               or [r["id"] for r in results] != list(CASES))


if __name__ == "__main__":
    sys.exit(main())
