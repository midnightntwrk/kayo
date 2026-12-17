#!/usr/bin/env python3
"""Differential scorecard runner for KORE-in-Lean against frozen Stage-1 (stage1-kore-in-k-freeze).

Reads TOML metadata only (C-04: zero KORE parsing or comparison in Python).
All KORE parsing, execution, certificate replay, and End.Agrees comparison run
inside the compiled Lean executable `kore-in-lean/.lake/build/bin/kore-lean-corpus`.
"""
import argparse
import concurrent.futures
import json
import os
import select
import subprocess
import sys
import time
import tomllib
from collections import Counter, defaultdict
from pathlib import Path

US = "\x1f"


def load_reading_map(kore_root: Path):
    """Map full reading IDs (`kk:<entry>[/<point>]#<reading>`) to `parameter=reading`."""
    op = tomllib.loads((kore_root / "open-points.toml").read_text())["parameter"]
    rmap = {}
    for p in op:
        name = p["name"]
        entry = p["entry"]
        pt = p.get("point")
        edir = entry.removeprefix("kk:")
        et = tomllib.loads((kore_root / "texts" / edir / "entry.toml").read_text())
        for r in et.get("reading", []):
            rname = r["name"]
            if pt:
                rid = f"{entry}/{pt}#{rname}"
            else:
                rid = f"{entry}#{rname}"
            rmap[rid] = f"{name}={rname}"
    return rmap


def extract_end_spec(block: dict):
    """Extract (expected_kind, expected_payload) from an end.toml/entry.toml end table."""
    if "finals" in block:
        return "finals", US.join(block["finals"])
    if "refused" in block:
        return "refused", block["refused"]
    if "open" in block:
        vals = block["open"]
        if isinstance(vals, str):
            vals = [vals]
        return "open", US.join(vals)
    if "nomodel" in block:
        vals = block["nomodel"]
        if isinstance(vals, str):
            vals = [vals]
        return "nomodel", US.join(vals)
    if "undetermined" in block:
        u = block["undetermined"]
        if isinstance(u, dict):
            return "undetermined", u["entry"]
        return "undetermined", str(u)
    if "unwritable" in block:
        u = block["unwritable"]
        if isinstance(u, dict):
            return "unwritable", f"{u['sort']}{US}{u['entry']}"
        if isinstance(u, list) and len(u) == 2:
            return "unwritable", f"{u[0]}{US}{u[1]}"
        raise ValueError(f"Unexpected unwritable shape: {u}")
    if "unsupported" in block:
        return "unsupported", block["unsupported"]
    raise ValueError(f"Unrecognized end block keys: {list(block.keys())}")


def collect_flow_cases(kore_root: Path, rmap: dict):
    flow = tomllib.loads((kore_root / "FLOW.toml").read_text())
    waived_programs = {
        w["program"]
        for w in flow.get("waiver", [])
        if w.get("check") == "expectation" and "program" in w
    }
    cases = []

    # 1. texts/*/kore-k.toml
    for kk in sorted((kore_root / "texts").glob("*/kore-k.toml")):
        d = kk.parent
        rel_prog = str(kk.relative_to(kore_root))
        kk_t = tomllib.loads(kk.read_text())
        inp = kk_t["inputs"]
        def_path = d / inp["DEF"]["$file"]
        start_path = d / inp["PGM"]["$file"]
        module = inp["MODULE"]
        et = tomllib.loads((d / "entry.toml").read_text())
        rk = et.get("ruling", {}).get("kore", {})
        if "default_end" in rk:
            kind, payload = extract_end_spec(rk["default_end"])
            mode = "default"
        else:
            kind, payload = extract_end_spec(rk["end"])
            mode = "default"
        cases.append({
            "id": rel_prog,
            "suite": "FLOW",
            "group": "texts",
            "waived": rel_prog in waived_programs,
            "def_path": str(def_path),
            "module": module,
            "start_path": str(start_path),
            "mode": mode,
            "readings": [],
            "exp_kind": kind,
            "exp_payload": payload,
        })

    # 2. malformed/*/end.toml
    for et_path in sorted((kore_root / "malformed").glob("*/end.toml")):
        d = et_path.parent
        rel_prog = str((d / "kore-k.toml").relative_to(kore_root))
        et = tomllib.loads(et_path.read_text())
        module = et["module"]
        def_path = d / f"{d.name}.kore"
        start_path = d / "start.kore"
        kind, payload = extract_end_spec(et["end"])
        cases.append({
            "id": rel_prog,
            "suite": "FLOW",
            "group": "malformed",
            "waived": rel_prog in waived_programs,
            "def_path": str(def_path),
            "module": module,
            "start_path": str(start_path),
            "mode": "default",
            "readings": [],
            "exp_kind": kind,
            "exp_payload": payload,
        })

    # 3. controls/*/end.toml
    for et_path in sorted((kore_root / "controls").glob("*/end.toml")):
        d = et_path.parent
        et = tomllib.loads(et_path.read_text())
        module = et["module"]
        def_path = d / f"{d.name}.kore"
        start_path = d / "start.kore"
        default_end = et.get("default_end")
        end_field = et.get("end")
        blocks = end_field if isinstance(end_field, list) else ([end_field] if isinstance(end_field, dict) else [])
        for idx, blk in enumerate(blocks):
            raw_readings = blk.get("readings", [])
            if not raw_readings:
                rel_prog = f"controls/{d.name}/kore-k.toml"
                # In default mode (matching kore.k FLOW), use [default_end] when present beside strict open block.
                if default_end is not None:
                    kind, payload = extract_end_spec(default_end)
                    mode = "default"
                else:
                    kind, payload = extract_end_spec(blk)
                    mode = "default"
                mapped = []
            else:
                # Hypothesis block: map reading IDs via open-points.toml
                parts = []
                mapped = []
                for rid in raw_readings:
                    if rid in rmap:
                        mapped.append(rmap[rid])
                    else:
                        mapped.append(f"UNMAPPED:{rid}")
                    # Match FLOW program naming for waiver lookup
                    parts.append(rid.removeprefix("kk:").replace("/", ".").replace("#", "."))
                rel_prog = f"controls/{d.name}/kore-k.{'+'.join(parts)}.toml"
                kind, payload = extract_end_spec(blk)
                mode = "default"
            cases.append({
                "id": rel_prog,
                "suite": "FLOW",
                "group": "controls",
                "waived": rel_prog in waived_programs,
                "def_path": str(def_path),
                "module": module,
                "start_path": str(start_path),
                "mode": mode,
                "readings": mapped,
                "exp_kind": kind,
                "exp_payload": payload,
            })

    return cases


def collect_legacy_cases(kore_root: Path):
    cases = []
    for kk in sorted((kore_root / "cases").glob("*/kore-k.toml")):
        d = kk.parent
        rel_prog = str(kk.relative_to(kore_root))
        kk_t = tomllib.loads(kk.read_text())
        inp = kk_t["inputs"]
        def_path = d / inp["DEF"]["$file"]
        start_path = d / inp["PGM"]["$file"]
        module = inp["MODULE"]
        et = tomllib.loads((d / "entry.toml").read_text())
        rk = et["ruling"]["kore"]
        blk = rk.get("default_end", rk.get("end"))
        kind, payload = extract_end_spec(blk)
        cases.append({
            "id": rel_prog,
            "suite": "LEGACY",
            "group": "cases",
            "waived": False,
            "def_path": str(def_path),
            "module": module,
            "start_path": str(start_path),
            "mode": "default",
            "readings": [],
            "exp_kind": kind,
            "exp_payload": payload,
        })
    return cases


def format_tsv_line(c: dict, budget: int) -> str:
    readings = ",".join(c["readings"])
    payload = c["exp_payload"].replace("\t", " ").replace("\n", " ").replace("\r", " ")
    return "\t".join([
        c["id"],
        c["def_path"],
        c["module"],
        c["start_path"],
        c["mode"],
        readings,
        str(budget),
        c["exp_kind"],
        payload,
    ])


def run_worker(bin_path: Path, cases: list[dict], budget: int, timeout_s: float):
    """Stream cases through one persistent kore-lean-corpus worker with per-case timeout."""
    rows = []
    proc = None

    def ensure_proc():
        nonlocal proc
        if proc is None or proc.poll() is not None:
            proc = subprocess.Popen(
                [str(bin_path)],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                bufsize=1,
            )

    def kill_proc():
        nonlocal proc
        if proc is not None:
            try:
                proc.kill()
                proc.wait(timeout=2)
            except Exception:
                pass
            proc = None

    try:
        for c in cases:
            ensure_proc()
            line = format_tsv_line(c, budget) + "\n"
            try:
                proc.stdin.write(line)
                proc.stdin.flush()
            except BrokenPipeError:
                kill_proc()
                ensure_proc()
                proc.stdin.write(line)
                proc.stdin.flush()

            ready, _, _ = select.select([proc.stdout], [], [], timeout_s)
            if not ready:
                kill_proc()
                rows.append({
                    "id": c["id"],
                    "status": "timeout",
                    "actual_kind": "error",
                    "detail": f"timeout>{timeout_s}s",
                    "replayed": False,
                    "us": int(timeout_s * 1_000_000),
                })
                continue

            out = proc.stdout.readline()
            if not out:
                err = proc.stderr.read()[:200] if proc.stderr else ""
                rc = proc.poll()
                kill_proc()
                rows.append({
                    "id": c["id"],
                    "status": "crash",
                    "actual_kind": "error",
                    "detail": (err or f"eof rc={rc}").strip(),
                    "replayed": False,
                    "us": 0,
                })
                continue

            parts = out.rstrip("\n").split("\t")
            if len(parts) == 6:
                rows.append({
                    "id": parts[0],
                    "status": parts[1],
                    "actual_kind": parts[2],
                    "detail": parts[3],
                    "replayed": parts[4] == "true",
                    "us": int(parts[5]),
                })
            else:
                rows.append({
                    "id": c["id"],
                    "status": "bad_output",
                    "actual_kind": "error",
                    "detail": out.strip()[:200],
                    "replayed": False,
                    "us": 0,
                })
    finally:
        kill_proc()
    return rows


def summarize(title: str, cases: list[dict], results_by_id: dict):
    st_counts = Counter()
    by_exp = defaultdict(Counter)
    replayed_pass = 0
    finals_pass = 0
    tickets = Counter()
    mismatches = []
    for c in cases:
        r = results_by_id[c["id"]]
        st = r["status"]
        st_counts[st] += 1
        by_exp[c["exp_kind"]][st] += 1
        if st == "pass" and c["exp_kind"] == "finals":
            finals_pass += 1
            if r["replayed"]:
                replayed_pass += 1
        if st == "ticket":
            tickets[r["detail"]] += 1
        if st in ("mismatch", "parse_error", "option_error", "unsupported_surface", "timeout", "crash"):
            mismatches.append((c["id"], c["exp_kind"], st, r["actual_kind"], r["detail"]))
    n = len(cases)
    p = st_counts["pass"]
    print(f"\n=== {title} ({n} cases) ===")
    print(f"  pass: {p}/{n} ({100.0*p/n if n else 0:.1f}%)  [finals replay-verified: {replayed_pass}/{finals_pass}]")
    for k in ["ticket", "open_point", "mismatch", "budget_exhausted", "unsupported_surface", "parse_error", "option_error", "timeout", "crash"]:
        if st_counts[k]:
            print(f"  {k:20s}: {st_counts[k]}")
    print("  By expected kind:")
    for ek in sorted(by_exp):
        tot = sum(by_exp[ek].values())
        ep = by_exp[ek]["pass"]
        rest = {k: v for k, v in by_exp[ek].items() if k != "pass"}
        print(f"    {ek:14s}: {ep:4d}/{tot:<4d} pass  {rest}")
    if tickets:
        print("  Top 8 tickets:")
        for tk, cnt in tickets.most_common(8):
            print(f"    {cnt:4d}  {tk}")
    if mismatches:
        print(f"  Sample mismatches/errors (first 8 of {len(mismatches)}):")
        for item in mismatches[:8]:
            print(f"    {item[0]}  exp={item[1]}  st={item[2]}  act={item[3]}  {item[4][:100]}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--suite", choices=["flow", "legacy", "all"], default="all")
    ap.add_argument("--budget", type=int, default=2000)
    ap.add_argument("--workers", type=int, default=min(12, os.cpu_count() or 4))
    ap.add_argument("--timeout", type=float, default=2.0)
    ap.add_argument("--json-out", type=Path, default=None)
    args = ap.parse_args()

    lean_dir = Path(__file__).resolve().parent.parent
    kayo_root = lean_dir.parent
    kore_root = kayo_root / "semantics" / "kore"
    bin_path = lean_dir / ".lake" / "build" / "bin" / "kore-lean-corpus"
    if not bin_path.exists():
        print(f"Missing binary {bin_path}; run `lake build kore-lean-corpus` first.", file=sys.stderr)
        sys.exit(2)

    t0 = time.monotonic()
    rmap = load_reading_map(kore_root)
    flow_cases = collect_flow_cases(kore_root, rmap) if args.suite in ("flow", "all") else []
    legacy_cases = collect_legacy_cases(kore_root) if args.suite in ("legacy", "all") else []
    all_cases = flow_cases + legacy_cases

    # Interleave cases across workers so slow cases balance evenly
    n_workers = max(1, min(args.workers, len(all_cases)))
    shards = [all_cases[i::n_workers] for i in range(n_workers)]
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=n_workers) as ex:
        futs = [ex.submit(run_worker, bin_path, sh, args.budget, args.timeout) for sh in shards]
        for f in concurrent.futures.as_completed(futs):
            results.extend(f.result())

    elapsed = time.monotonic() - t0
    by_id = {r["id"]: r for r in results}

    print(f"KORE-in-Lean Stage-1 Freeze Differential Scorecard (budget={args.budget}, wall={elapsed:.2f}s)")
    if flow_cases:
        unwaived = [c for c in flow_cases if not c["waived"]]
        waived = [c for c in flow_cases if c["waived"]]
        summarize("FLOW (all)", flow_cases, by_id)
        summarize("FLOW (unwaived)", unwaived, by_id)
        if waived:
            summarize("FLOW (waived in kore.k)", waived, by_id)
    if legacy_cases:
        summarize("LEGACY (real kompiled definitions)", legacy_cases, by_id)

    if args.json_out:
        payload = {
            "budget": args.budget,
            "wall_seconds": round(elapsed, 3),
            "total": len(all_cases),
            "cases": [{**c, **by_id[c["id"]]} for c in all_cases],
        }
        args.json_out.write_text(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()
