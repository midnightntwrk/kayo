#!/usr/bin/env python3
"""Compare replayed answers under both Lean agreement contracts."""
import hashlib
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


def collect_flow_cases(kore_root: Path, rmap: dict, mode_filter: str = "all"):
    flow = tomllib.loads((kore_root / "FLOW.toml").read_text())
    waived_programs = {
        w["program"]
        for w in flow.get("waiver", [])
        if w.get("check") == "expectation" and "program" in w
    }
    want_default = mode_filter in ("default", "all")
    want_explicit = mode_filter in ("explicit", "all")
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
        if want_default:
            kind, payload = extract_end_spec(rk["default_end"] if "default_end" in rk else rk["end"])
            cases.append({
                "id": rel_prog,
                "suite": "FLOW",
                "group": "texts",
                "waived": rel_prog in waived_programs,
                "def_path": str(def_path),
                "module": module,
                "start_path": str(start_path),
                "mode": "default",
                "readings": [],
                "exp_kind": kind,
                "exp_payload": payload,
            })
        if want_explicit and "end" in rk:
            kind, payload = extract_end_spec(rk["end"])
            cases.append({
                "id": f"{rel_prog}[explicit]",
                "suite": "FLOW-EXPLICIT",
                "group": "texts",
                "waived": rel_prog in waived_programs,
                "def_path": str(def_path),
                "module": module,
                "start_path": str(start_path),
                "mode": "explicit",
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
        if want_default:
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
        if want_explicit:
            cases.append({
                "id": f"{rel_prog}[explicit]",
                "suite": "FLOW-EXPLICIT",
                "group": "malformed",
                "waived": rel_prog in waived_programs,
                "def_path": str(def_path),
                "module": module,
                "start_path": str(start_path),
                "mode": "explicit",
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
        for blk in blocks:
            raw_readings = blk.get("readings", [])
            if not raw_readings:
                rel_prog = f"controls/{d.name}/kore-k.toml"
                if want_default:
                    kind, payload = extract_end_spec(default_end if default_end is not None else blk)
                    cases.append({
                        "id": rel_prog,
                        "suite": "FLOW",
                        "group": "controls",
                        "waived": rel_prog in waived_programs,
                        "def_path": str(def_path),
                        "module": module,
                        "start_path": str(start_path),
                        "mode": "default",
                        "readings": [],
                        "exp_kind": kind,
                        "exp_payload": payload,
                    })
                if want_explicit:
                    kind, payload = extract_end_spec(blk)
                    cases.append({
                        "id": f"{rel_prog}[explicit]",
                        "suite": "FLOW-EXPLICIT",
                        "group": "controls",
                        "waived": rel_prog in waived_programs,
                        "def_path": str(def_path),
                        "module": module,
                        "start_path": str(start_path),
                        "mode": "explicit",
                        "readings": [],
                        "exp_kind": kind,
                        "exp_payload": payload,
                    })
            else:
                parts = []
                mapped = []
                for rid in raw_readings:
                    if rid not in rmap:
                        raise ValueError(f"{et_path}: unknown reading {rid}")
                    assignment = rmap[rid]
                    mapped.append(assignment)
                    parts.append(rid.removeprefix("kk:").replace("/", ".").replace("#", "."))
                rel_prog = f"controls/{d.name}/kore-k.{'+'.join(parts)}.toml"
                kind, payload = extract_end_spec(blk)
                if want_default:
                    cases.append({
                        "id": rel_prog,
                        "suite": "FLOW",
                        "group": "controls",
                        "waived": rel_prog in waived_programs,
                        "def_path": str(def_path),
                        "module": module,
                        "start_path": str(start_path),
                        "mode": "default",
                        "readings": mapped,
                        "exp_kind": kind,
                        "exp_payload": payload,
                    })
                if want_explicit:
                    cases.append({
                        "id": f"{rel_prog}[explicit]",
                        "suite": "FLOW-EXPLICIT",
                        "group": "controls",
                        "waived": rel_prog in waived_programs,
                        "def_path": str(def_path),
                        "module": module,
                        "start_path": str(start_path),
                        "mode": "explicit",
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
                [str(bin_path), "corpus"],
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
            if parts[0] == c["id"] and (
                (len(parts) == 8 and parts[4] == "true")
                or (len(parts) == 6 and parts[2] == "error" and parts[1] != "pass")
            ):
                rows.append({
                    "id": parts[0],
                    "status": parts[1],
                    "normalized_status": parts[6] if len(parts) == 8 else parts[1],
                    "actual_open": json.loads(parts[7]) if len(parts) == 8 else [],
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
    for c, row in zip(cases, rows, strict=True):
        row["raw_status"] = row["status"]
        row.setdefault("normalized_status", row["status"])
        row["expected_kind"] = c["exp_kind"]
        expected = set(c["exp_payload"].split(US)) if c["exp_kind"] == "open" else set()
        actual = set(row.setdefault("actual_open", []))
        row["expected_open"] = sorted(expected)
        row["missing_open"] = sorted(expected - actual)
        row["superfluous_open"] = sorted(actual - expected)
        if expected or actual:
            row["open_relation"] = (
                "equal" if actual == expected else "subset" if actual < expected
                else "superset" if expected < actual else "disjoint" if actual.isdisjoint(expected)
                else "overlap"
            )
    return rows


def summarize(title: str, cases: list[dict], results_by_id: dict):
    for contract in ("raw", "normalized"):
        summarize_contract(f"{title} {contract}", cases, results_by_id, contract)


def summarize_contract(title, cases, results_by_id, contract):
    st_counts = Counter()
    by_exp = defaultdict(Counter)
    replayed_pass = 0
    finals_pass = 0
    tickets = Counter()
    mismatches = []
    for c in cases:
        r = results_by_id[c["id"]]
        st = r[f"{contract}_status"]
        st_counts[st] += 1
        by_exp[c["exp_kind"]][st] += 1
        if st == "pass" and c["exp_kind"] == "finals":
            finals_pass += 1
            if r["replayed"]:
                replayed_pass += 1
        if st == "ticket":
            tickets[r["detail"]] += 1
        if st != "pass":
            mismatches.append((c["id"], c["exp_kind"], st, r["actual_kind"], r["detail"]))
    n = len(cases)
    p = st_counts["pass"]
    print(f"\n=== {title} ({n} cases) ===")
    print(f"  pass: {p}/{n} ({100.0*p/n if n else 0:.1f}%)  [finals replay-verified: {replayed_pass}/{finals_pass}]")
    for k in sorted(k for k in st_counts if k != "pass"):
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
    ap.add_argument("--mode", choices=["default", "explicit", "all"], default="all")
    ap.add_argument("--contract", choices=["raw", "normalized"], default="raw",
                    help="Select the fail-closed gate. Both scores are always reported.")
    ap.add_argument("--budget", type=int, default=2000)
    ap.add_argument("--workers", type=int, default=min(12, os.cpu_count() or 4))
    ap.add_argument("--timeout", type=float, default=2.0)
    ap.add_argument("--json-out", type=Path, default=None)
    ap.add_argument("--allow-failures", action="store_true")
    args = ap.parse_args()

    lean_dir = Path(__file__).resolve().parent.parent
    kayo_root = lean_dir.parent
    kore_root = kayo_root / "semantics" / "kore"
    bin_path = lean_dir / ".lake" / "build" / "bin" / "kore-lean"
    if not bin_path.exists():
        print(f"Missing binary {bin_path}; run `lake build kore-lean` first.", file=sys.stderr)
        sys.exit(2)

    t0 = time.monotonic()
    rmap = load_reading_map(kore_root)
    flow_cases = collect_flow_cases(kore_root, rmap, args.mode) if args.suite in ("flow", "all") else []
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

    if not all_cases or len(by_id) != len(all_cases):
        raise ValueError("empty suite or duplicate case IDs")
    print(f"KORE-in-Lean Differential Scorecard (mode={args.mode}, budget={args.budget}, wall={elapsed:.2f}s)")
    flow_default = [c for c in flow_cases if c["suite"] == "FLOW"]
    flow_explicit = [c for c in flow_cases if c["suite"] == "FLOW-EXPLICIT"]
    if flow_default:
        unwaived = [c for c in flow_default if not c["waived"]]
        waived = [c for c in flow_default if c["waived"]]
        summarize("FLOW default (all)", flow_default, by_id)
        summarize("FLOW default (unwaived)", unwaived, by_id)
        if waived:
            summarize("FLOW default (waived in kore.k)", waived, by_id)
    if flow_explicit:
        unwaived_exp = [c for c in flow_explicit if not c["waived"]]
        summarize("FLOW explicit-only (all)", flow_explicit, by_id)
        summarize("FLOW explicit-only (unwaived)", unwaived_exp, by_id)
    if legacy_cases:
        summarize("LEGACY (real kompiled definitions)", legacy_cases, by_id)

    unwaived_failures = [
        c for c in all_cases
        if not c["waived"] and by_id[c["id"]][f"{args.contract}_status"] != "pass"
    ]

    if args.json_out:
        for c in all_cases:
            for field in ("def_path", "start_path"):
                c[field + "_sha256"] = hashlib.sha256(Path(c[field]).read_bytes()).hexdigest()
        payload = {
            "contract": args.contract,
            "executable_sha256": hashlib.sha256(bin_path.read_bytes()).hexdigest(),
            "revision": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=lean_dir, text=True).strip(),
            "timeout": args.timeout,
            "workers": n_workers,
            "mode": args.mode,
            "budget": args.budget,
            "wall_seconds": round(elapsed, 3),
            "total": len(all_cases),
            "unwaived_failures": len(unwaived_failures),
            "cases": [{**c, **by_id[c["id"]]} for c in all_cases],
        }
        args.json_out.write_text(json.dumps(payload, indent=2))

    if unwaived_failures and not args.allow_failures:
        print(f"\nFAIL-CLOSED: {len(unwaived_failures)} unwaived {args.contract} failures", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
