#!/usr/bin/env python3
"""Batch-evaluate the kore-in-kayo spec through its compiled NativeLayer.

C-04: Python never parses, prints, compares, normalizes or interprets KORE here.
It concatenates opaque `.kore` bytes into requests (`bootstrap_corpus.request_bytes`),
hands them to a Rust runner linked against the emitted spec crate,
and compares the spec's result strings against end strings read from TOML metadata.

Subcommands:
  build   emit the spec's native crate and build the runner
  audit   run `eval_kore_source` over every definition file and every index case, then report

Modes of `audit`:
  p1      compare the P1 projection of each expected end (`refused:<entry>`, a P1 ticket, or pass)
  full    compare the whole end; expected finals are canonicalized by the spec's `canon_end_source`
          over a definition whose axioms are the expected patterns, so Python never reads them

Verdicts, best first (`RANK`); `--baseline` calls a case regressed when its rank drops:
  agree, parsed               the expected end, or a definition that parses
  gap                         a ticket where the corpus states another kind of end
  wrong-ticket, false-ticket  a ticket where the corpus states another ticket, or states that P1 passes
  wrong, disagree, false-refusal
                              any other answer
  canon-error                 the spec did not canonicalize the expected finals, so the answer was not judged
  parse-error, panic, not-utf8
                              no answer

Exit status of `audit`: 0 when no case has a problem, or with `--baseline` when no case regressed;
1 otherwise; 2 when the audit itself could not run.
"""
import argparse
import fcntl
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

import bootstrap_corpus as bc
from common import KORE_ROOT, PROJECT, SPEC_ENTRY, write_if_changed

REPO = PROJECT.parent.parent
DEFAULT_BUILD = REPO / "target" / "kore-in-kayo-native"
DEFAULT_THREADS = min(16, max(1, os.cpu_count() or 4))
P1_TICKETS = {"unsupported:readings-inadmissible"}
TICKET = "ok:unsupported:"
NO_ANSWER = {"panic", "not-utf8"}
RANK = {
    "agree": 4, "parsed": 4,
    "gap": 3,
    "wrong-ticket": 2, "false-ticket": 2,
    "wrong": 1, "disagree": 1, "false-refusal": 1,
    "canon-error": 0, "parse-error": 0, "panic": 0, "not-utf8": 0,
}


class AuditError(Exception):
    """The audit could not run, as opposed to a case that was judged and failed."""

RUNNER_MAIN = r'''
use std::io::{Read, Write};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::time::Instant;

fn esc(s: &str) -> String {
    let mut o = String::with_capacity(s.len() + 2);
    o.push('"');
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

fn take<'a>(b: &'a [u8], at: &mut usize, n: usize) -> &'a [u8] {
    let Some(s) = at.checked_add(n).and_then(|end| b.get(*at..end)) else {
        eprintln!("batch file is truncated: {n} bytes wanted at offset {} of {}", *at, b.len());
        std::process::exit(2);
    };
    *at += n;
    s
}

fn read_u32(b: &[u8], at: &mut usize) -> usize {
    u32::from_le_bytes(take(b, at, 4).try_into().unwrap()) as usize
}

fn panic_message(e: Box<dyn std::any::Any + Send>) -> String {
    match e.downcast::<String>() {
        Ok(s) => *s,
        Err(e) => e.downcast_ref::<&str>().map_or_else(|| "non-string panic payload".to_owned(), |s| (*s).to_owned()),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let threads: usize = args[2].parse().expect("thread count");
    let mut raw = Vec::new();
    std::fs::File::open(&args[1]).expect("batch file").read_to_end(&mut raw).expect("read batch");
    let mut at = 0;
    let mut items: Vec<(String, Result<String, std::str::Utf8Error>)> = Vec::new();
    while at < raw.len() {
        let n = read_u32(&raw, &mut at);
        let id = String::from_utf8_lossy(take(&raw, &mut at, n)).into_owned();
        let m = read_u32(&raw, &mut at);
        let src = std::str::from_utf8(take(&raw, &mut at, m)).map(str::to_owned);
        items.push((id, src));
    }
    let n = items.len();
    let results: Vec<std::sync::Mutex<String>> = (0..n).map(|_| std::sync::Mutex::new(String::new())).collect();
    std::panic::set_hook(Box::new(|_| {}));
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| {
        for _ in 0..threads {
            let items = &items;
            let results = &results;
            let next = &next;
            std::thread::Builder::new()
                .stack_size(512 << 20)
                .spawn_scoped(s, move || {
                    loop {
                        let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if i >= n {
                            break;
                        }
                        let (id, src) = &items[i];
                        let start = Instant::now();
                        let (kind, value) = match src {
                            Err(e) => ("not-utf8", e.to_string()),
                            Ok(src) => match catch_unwind(AssertUnwindSafe(|| {
                                if id.starts_with("canon:") {
                                    Ok(kayo_spec_native::canon_end_source(src.clone()))
                                } else {
                                    kayo_spec_native::eval_kore_source(src.clone())
                                }
                            })) {
                                Ok(Ok(v)) => ("ok", v),
                                Ok(Err(e)) => ("refused", e),
                                Err(e) => ("panic", panic_message(e)),
                            },
                        };
                        let us = start.elapsed().as_micros();
                        *results[i].lock().unwrap() = format!(
                            "{{\"id\":{},\"kind\":{},\"value\":{},\"us\":{}}}",
                            esc(id), esc(kind), esc(&value), us
                        );
                    }
                })
                .expect("spawn");
        }
    });
    let mut out = std::io::stdout().lock();
    for r in &results {
        writeln!(out, "{}", r.lock().unwrap()).unwrap();
    }
}
'''


def run(cmd: list, **kw) -> None:
    print("+ " + " ".join(str(c) for c in cmd), file=sys.stderr)
    subprocess.run(cmd, check=True, **kw)


def build(build_dir: Path, kayo: Path) -> Path:
    build_dir.mkdir(parents=True, exist_ok=True)
    with (build_dir / "build.lock").open("w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        return build_locked(build_dir, kayo)


def build_locked(build_dir: Path, kayo: Path) -> Path:
    emit = build_dir / "emit"
    if emit.exists():
        shutil.rmtree(emit)
    run([str(kayo), "dsl", "emit", str(SPEC_ENTRY), "--out-dir", str(emit)], stdout=subprocess.DEVNULL)
    runner = build_dir / "runner"
    (runner / "src").mkdir(parents=True, exist_ok=True)
    cargo = (
        "[package]\nname = \"kore-in-kayo-batch\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n"
        "[workspace]\n\n[dependencies]\n"
        f"kayo-spec-native = {{ path = {json.dumps(str(emit / 'native'))} }}\n\n"
        "[profile.release]\nopt-level = 3\ndebug = false\n"
    )
    write_if_changed(runner / "Cargo.toml", cargo.encode())
    write_if_changed(runner / "src" / "main.rs", RUNNER_MAIN.encode())
    env = dict(os.environ, CARGO_TARGET_DIR=str(build_dir / "target"))
    run(["cargo", "build", "--release", "--quiet", "--manifest-path", str(runner / "Cargo.toml")], env=env)
    return build_dir / "target" / "release" / "kore-in-kayo-batch"


def definition_files(groups: list) -> list:
    out = []
    for g in groups:
        for f in sorted((KORE_ROOT / g).glob("*/*.kore")):
            if f.name == "start.kore" or f.name.startswith("pgm"):
                continue
            out.append(f)
    return out


def expected(c: dict):
    """The P1 projection of an index end: `refused:<entry>`, a P1 ticket, or `pass` (no P1 refusal)."""
    if c["exp_kind"] == "refused":
        return "refused:" + c["exp_payload"]
    if c["exp_kind"] == "unsupported" and c["exp_payload"] in P1_TICKETS:
        return "ok:" + c["exp_payload"]
    return "pass"


def expected_full(c: dict):
    """The whole expected end as the spec prints it, or `("canon", bytes)` for finals,
    whose canonical spelling the spec computes from a definition holding one axiom per final."""
    kind, payload = c["exp_kind"], c["exp_payload"]
    if kind == "refused":
        return "refused:" + payload
    if kind == "unsupported":
        return "ok:" + payload
    if kind in ("open", "nomodel"):
        return f"ok:{kind}:[" + ", ".join(sorted(set(payload))) + "]"
    if kind == "undetermined":
        return "ok:undetermined:" + payload
    if kind == "unwritable":
        return "ok:unwritable:" + payload["sort"] + ":" + payload["entry"]
    body = b"".join(b"  axiom{} " + f.encode() + b" []\n" for f in payload)
    return ("canon", b"[]\nmodule EXPECTED\n" + body + b"endmodule []\n")


def classify_full(want: str, kind: str, value: str) -> str:
    got = f"{kind}:{value}"
    if got == want:
        return "agree"
    if kind in NO_ANSWER:
        return kind
    if got.startswith(TICKET):
        return "wrong-ticket" if want.startswith(TICKET) else "gap"
    return "wrong"


def write_batch(path: Path, items: list) -> None:
    with path.open("wb") as fh:
        for ident, data in items:
            b = ident.encode()
            fh.write(struct.pack("<I", len(b)) + b + struct.pack("<I", len(data)) + data)


def classify(want: str, kind: str, value: str) -> str:
    got = f"{kind}:{value}"
    if kind in NO_ANSWER:
        return kind
    if want == "pass":
        if kind == "refused":
            return "false-refusal" if value != "parse-error" else "parse-error"
        return "false-ticket" if value in P1_TICKETS else "agree"
    if got == want:
        return "agree"
    return "wrong-ticket" if got.startswith(TICKET) and want.startswith(TICKET) else "disagree"


def classify_definition(kind: str, value: str) -> str:
    if kind in NO_ANSWER:
        return kind
    return "parse-error" if value == "parse-error" else "parsed"


def warn_if_stale(binary: Path) -> None:
    built = binary.stat().st_mtime
    newer = sorted(f.name for f in SPEC_ENTRY.parent.glob("*.kayo") if f.stat().st_mtime > built)
    if newer:
        print(f"warning: {binary} is older than {len(newer)} spec files ({', '.join(newer[:5])}"
              f"{', ...' if len(newer) > 5 else ''}); its answers may not be those of the current spec", file=sys.stderr)


def run_batch(binary: Path, build_dir: Path, items: list, threads: int) -> tuple:
    """Return `(rows in the order of items, wall seconds)`. The runner takes the longest inputs first."""
    with tempfile.NamedTemporaryFile(dir=build_dir, prefix="batch-", suffix=".bin") as tmp:
        write_batch(Path(tmp.name), sorted(items, key=lambda it: -len(it[1])))
        t0 = time.monotonic()
        proc = subprocess.run([str(binary), tmp.name, str(threads)], stdout=subprocess.PIPE)
        wall = time.monotonic() - t0
    if proc.returncode != 0:
        raise AuditError(f"runner {binary} exited with status {proc.returncode}")
    lines = proc.stdout.decode("utf-8").split("\n")
    if lines[-1] == "":
        lines.pop()
    by_id = {r["id"]: r for r in map(json.loads, lines)}
    if len(lines) != len(items) or by_id.keys() != {ident for ident, _ in items}:
        raise AuditError(f"runner {binary} answered {len(lines)} rows for {len(items)} items")
    return [by_id[ident] for ident, _ in items], wall


def load_baseline(path: Path, mode: str) -> dict:
    """Read a prior `--report` as `{"verdicts": {id: verdict}, "complete": bool}`.
    A report without `rows` lists only its problems (`complete` is false), so an id it does not list agreed.
    Such a report also counts a wrong ticket as a gap, so its gaps are classified again."""
    try:
        report = json.loads(path.read_text(encoding="utf-8"))
        summary = report["summary"]
        base_mode = summary.get("mode", "full" if "by_exp_kind" in summary else "p1")
        verdicts = {ident: r["verdict"] for ident, r in report.get("rows", {}).items()}
        for p in report["problems"]:
            verdict = p["verdict"]
            if verdict == "gap":
                verdict = classify_full(p["want"], *p["got"].split(":", 1))
            verdicts[p["id"]] = verdict
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as e:
        raise AuditError(f"cannot read baseline {path}: {e!r}") from e
    unknown = sorted(set(verdicts.values()) - RANK.keys())
    if unknown:
        raise AuditError(f"baseline {path} has unknown verdicts {unknown}")
    if base_mode != mode:
        raise AuditError(f"baseline {path} is a {base_mode} audit, not a {mode} audit")
    return {"verdicts": verdicts, "complete": "rows" in report}


def compare_baseline(base: dict, rows: dict) -> tuple:
    """Return `(counts, regressed)`; `new` ids are absent from a complete baseline and are not judged."""
    counts = {"improved": 0, "unchanged": 0, "regressed": 0, "new": 0,
              "not_run": len(base["verdicts"].keys() - rows.keys())}
    regressed = []
    for ident, r in rows.items():
        was = base["verdicts"].get(ident, None if base["complete"] else "agree")
        if was is None:
            counts["new"] += 1
            continue
        delta = RANK[r["verdict"]] - RANK[was]
        counts["improved" if delta > 0 else "regressed" if delta < 0 else "unchanged"] += 1
        if delta < 0:
            regressed.append((ident, was))
    if counts["new"] == len(rows):
        raise AuditError("the baseline has none of the audited cases")
    return counts, regressed


def timing_summary(rows: list) -> dict:
    us = sorted(r["us"] for r in rows)

    def percentile(q: int) -> int:
        return us[(len(us) * q + 99) // 100 - 1]

    return {
        "p50_us": percentile(50), "p95_us": percentile(95), "p99_us": percentile(99),
        "slowest_us": [(r["id"], r["us"]) for r in sorted(rows, key=lambda r: -r["us"])[:15]],
    }


def select(args) -> tuple:
    """Return `(items, meta)`: the runner's inputs, and what the audit knows of each id that is judged."""
    items, meta = [], {}
    defs = definition_files(args.groups) if args.mode == "p1" else []
    if args.limit:
        defs = defs[: args.limit]
    for f in defs:
        ident = "def:" + bc.rel(f)
        items.append((ident, f.read_bytes()))
        meta[ident] = {"want": None}
    cases = [c for c in bc.all_cases() if c["group"] in args.groups]
    if args.match:
        pat = re.compile(args.match)
        cases = [c for c in cases if pat.search(c["id"])]
    if args.ids:
        keep = {line.strip().removeprefix("case:") for line in args.ids.read_text().splitlines() if line.strip()}
        cases = [c for c in cases if c["id"] in keep or c["id"].removesuffix("[explicit]") in keep]
    if args.limit:
        cases = cases[: args.limit]
    for c in cases:
        ident = "case:" + c["id"]
        items.append((ident, bc.render_case(c)))
        want = expected(c) if args.mode == "p1" else expected_full(c)
        if isinstance(want, tuple):
            items.append(("canon:" + c["id"], want[1]))
            want = None
        meta[ident] = {"want": want, "suite": c["suite"], "kind": c["exp_kind"], "waived": c["waived"]}
    if not meta:
        raise AuditError("no definition or case is selected")
    return items, meta


def judge(mode: str, row: dict, m: dict, canon: dict | None) -> tuple:
    """Return `(verdict, want)` of one row; `canon` is the answer to the canonicalization of its expected finals."""
    if "suite" not in m:
        return classify_definition(row["kind"], row["value"]), None
    want = m["want"]
    if canon is not None:
        want = f"{canon['kind']}:{canon['value']}"
        if not want.startswith("ok:finals:"):
            return "canon-error", want
    return (classify if mode == "p1" else classify_full)(want, row["kind"], row["value"]), want


def audit(args) -> int:
    base = load_baseline(args.baseline, args.mode) if args.baseline else None
    items, meta = select(args)
    if args.binary:
        binary = args.binary
        if not binary.is_file():
            raise AuditError(f"no runner at {binary}")
        warn_if_stale(binary)
    else:
        binary = build(args.build_dir, args.kayo)
    answers, wall = run_batch(binary, args.build_dir, items, args.threads)
    canon = {"case:" + r["id"].removeprefix("canon:"): r for r in answers if r["id"].startswith("canon:")}
    rows = [r for r in answers if r["id"] in meta]

    tables = {name: {} for name in ("definitions", "cases", "waived", "by_suite", "by_exp_kind", "by_suite_kind")}
    outcomes, gap_tickets, wrong_tickets = Counter(), Counter(), Counter()
    judged, problems = {}, []
    p1_expected = p1_exact = 0

    def count(table: dict, verdict: str) -> None:
        table[verdict] = table.get(verdict, 0) + 1

    for r in rows:
        m, got = meta[r["id"]], f"{r['kind']}:{r['value']}"
        verdict, want = judge(args.mode, r, m, canon.get(r["id"]))
        judged[r["id"]] = {"verdict": verdict, "us": r["us"]}
        problem = {"id": r["id"], "want": want, "got": got, "verdict": verdict, "us": r["us"]}
        if "suite" not in m:
            del problem["want"]
            count(tables["definitions"], verdict)
            outcomes[got] += 1
        else:
            count(tables["cases"], verdict)
            count(tables["by_suite"].setdefault(m["suite"], {}), verdict)
            count(tables["by_exp_kind"].setdefault(m["kind"], {}), verdict)
            count(tables["by_suite_kind"].setdefault(f"{m['suite']}/{m['kind']}", {}), verdict)
            if m["waived"]:
                count(tables["waived"], verdict)
                problem["waived"] = True
            if args.mode == "p1" and want != "pass":
                p1_expected += 1
                p1_exact += verdict == "agree"
        if verdict == "gap":
            gap_tickets[got] += 1
        elif verdict == "wrong-ticket":
            wrong_tickets[f"{want} -> {got}"] += 1
        if RANK[verdict] < RANK["agree"]:
            problems.append(problem)

    summary = {"mode": args.mode, "threads": args.threads, "wall_s": round(wall, 2),
               "busy_s": round(sum(r["us"] for r in answers) / 1e6, 2), "total": len(rows),
               "cases": tables["cases"], "waived": tables["waived"], "by_suite": tables["by_suite"]}
    if args.mode == "p1":
        summary |= {"definitions": tables["definitions"], "definition_outcomes": dict(outcomes.most_common()),
                    "p1_expected": p1_expected, "p1_exact": p1_exact}
    else:
        summary |= {"by_exp_kind": tables["by_exp_kind"], "by_suite_kind": tables["by_suite_kind"],
                    "gap_tickets": dict(gap_tickets.most_common())}
    summary["wrong_tickets"] = dict(wrong_tickets.most_common())
    summary |= timing_summary(rows)
    report = {"summary": summary, "problems": problems, "rows": judged}
    if base:
        summary["baseline"], regressed = compare_baseline(base, judged)
        by_id = {p["id"]: p for p in problems}
        shown = report["regressed"] = [{"was": was, **by_id[ident]} for ident, was in regressed]
    else:
        shown = sorted((p for p in problems if p["verdict"] != "gap"), key=lambda p: RANK[p["verdict"]])[: args.show]
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=1) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=1))
    for p in shown:
        print(json.dumps(p))
    return 1 if (regressed if base else problems) else 0


def positive_int(text: str) -> int:
    n = int(text)
    if n < 1:
        raise argparse.ArgumentTypeError("must be at least 1")
    return n


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--build-dir", type=Path, default=DEFAULT_BUILD)
    ap.add_argument("--kayo", type=Path, default=REPO / "target" / "release" / "kayo")
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("build")
    p.set_defaults(fn=lambda a: print(build(a.build_dir, a.kayo)) or 0)
    p = sub.add_parser("audit")
    p.add_argument("--binary", type=Path, default=None, help="reuse a built runner; warns when the spec is newer")
    p.add_argument("--groups", nargs="+", default=["texts", "malformed", "controls", "cases"])
    p.add_argument("--limit", type=int, default=0)
    p.add_argument("--match", type=str, default=None, help="keep index cases whose id matches this regex")
    p.add_argument("--ids", type=Path, default=None, help="keep index cases whose id is listed in this file (one per line)")
    p.add_argument("--threads", type=positive_int, default=DEFAULT_THREADS, help="worker threads (default: %(default)s)")
    p.add_argument("--report", type=Path, default=None,
                   help="write the summary, every problem, and the verdict and time of every row as JSON")
    p.add_argument("--baseline", type=Path, default=None,
                   help="a prior --report; list the cases that got worse and exit 0 iff there are none")
    p.add_argument("--show", type=int, default=40, help="problems other than gaps to print, worst first")
    p.add_argument("--mode", choices=["p1", "full"], default="p1")
    p.set_defaults(fn=audit)
    args = ap.parse_args()
    args.build_dir.mkdir(parents=True, exist_ok=True)
    try:
        return args.fn(args)
    except AuditError as e:
        print(f"error: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
