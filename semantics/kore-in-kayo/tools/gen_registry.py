#!/usr/bin/env python3
"""Generate spec/readings_data.kayo from the open-point registry.

C-04: this tool reads only `semantics/kore/open-points.toml` and `semantics/kore/texts/*/entry.toml`.
It never reads a `.kore` file.

The alternatives of a parameter are the `[[reading]]` names of its entry, in file order,
restricted to the readings whose `points` contain the parameter's `point` when it has one.
The generator refuses a table that `KoreLean.Registry.wellFormed` would refuse.

Usage:
  gen_registry.py            write spec/readings_data.kayo when its content changed
  gen_registry.py --check    exit 1 when spec/readings_data.kayo is stale
  gen_registry.py --json     print the table as JSON
"""
import argparse
import json
import sys
from pathlib import Path

from common import KORE_ROOT, PROJECT, open_points, quote_plain as lit, write_if_changed

OUT = PROJECT / "spec" / "readings_data.kayo"
CHUNK = 12

EXECUTABLE_POLICIES = [
    "least-candidate",
    "nonnegative-numeral-else-unstated",
    "stated-value-else-none",
    "meet-closed-family",
    "either-form-value",
    "per-case",
    "unsigned-index-else-none",
]


def alternatives(entry_toml: dict, point) -> list:
    names = []
    for r in entry_toml.get("reading", []):
        if point is None or point in r.get("points", []):
            names.append(r["name"])
    return names


def table(kore_root: Path) -> list:
    rows = []
    for p, et in open_points(kore_root):
        entry = p["entry"]
        point = p.get("point")
        alts = alternatives(et, point)
        if "policy" in p:
            decision = {"kind": "policy", "name": p["policy"], "picks": list(p["picks"])}
        elif "default" in p:
            decision = {"kind": "fixed", "name": p["default"], "picks": []}
        else:
            raise ValueError(f"{p['name']}: undecided parameters are not supported")
        rows.append({"key": p["name"], "entry": entry, "point": point or "", "alternatives": alts,
                     "decision": decision})
    check(rows)
    return rows


def check(rows: list) -> None:
    keys = [r["key"] for r in rows]
    if len(set(keys)) != len(keys):
        raise ValueError("duplicate parameter key")
    sites = [(r["entry"], r["point"]) for r in rows]
    if len(set(sites)) != len(sites):
        raise ValueError("duplicate (entry, point) site")
    for r in rows:
        alts = r["alternatives"]
        d = r["decision"]
        if not r["key"] or not r["entry"].startswith("kk:"):
            raise ValueError(f"{r['key']}: malformed key or entry")
        if not alts or len(set(alts)) != len(alts):
            raise ValueError(f"{r['key']}: empty or repeated alternatives {alts}")
        if d["kind"] == "fixed" and d["name"] not in alts:
            raise ValueError(f"{r['key']}: default {d['name']} is not an alternative")
        if d["kind"] == "policy":
            if d["name"] not in EXECUTABLE_POLICIES:
                raise ValueError(f"{r['key']}: unrecognized policy {d['name']}")
            if not d["picks"] or any(v not in alts for v in d["picks"]):
                raise ValueError(f"{r['key']}: policy picks {d['picks']} are not alternatives")


def strs(xs: list) -> str:
    return "[" + ", ".join(lit(x) for x in xs) + "]"


def decision(d: dict) -> str:
    if d["kind"] == "fixed":
        return f"KoreDecision::Fixed({lit(d['name'])})"
    return f"KoreDecision::Policy({lit(d['name'])}, {strs(d['picks'])})"


def render(rows: list) -> str:
    chunks = [rows[i:i + CHUNK] for i in range(0, len(rows), CHUNK)]
    out = [
        "import ast::{KoreDecision, KoreParam};",
        "",
        f"pub const REGISTRY_SIZE: U64 = {len(rows)};",
        "",
        "pub fn executable_policies() -> List<Str> {",
        "    [",
    ]
    out += [f"        {lit(p)}," for p in EXECUTABLE_POLICIES]
    out += ["    ]", "}"]
    for n, chunk in enumerate(chunks, 1):
        out += ["", f"fn part{n}() -> List<KoreParam> {{", "    ["]
        for r in chunk:
            out += [
                "        KoreParam::Param(",
                f"            {lit(r['key'])},",
                f"            {lit(r['entry'])},",
                f"            {lit(r['point'])},",
                f"            {strs(r['alternatives'])},",
                f"            {decision(r['decision'])},",
                "        ),",
            ]
        out += ["    ]", "}"]
    out += ["", "pub fn registry() -> List<KoreParam> {", "    List::fold(", "        ["]
    out += [f"            part{n}()," for n in range(1, len(chunks) + 1)]
    out += ["        ],", "        [],", "        |acc, xs| List::concat(acc, xs),", "    )", "}", ""]
    return "\n".join(out)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args()
    rows = table(KORE_ROOT)
    if args.json:
        print(json.dumps(rows, indent=1))
        return 0
    text = render(rows).encode()
    if args.check:
        if not OUT.exists() or OUT.read_bytes() != text:
            print(f"{OUT} is stale", file=sys.stderr)
            return 1
        return 0
    changed = write_if_changed(OUT, text)
    policies = sum(1 for r in rows if r["decision"]["kind"] == "policy")
    print(f"{'wrote' if changed else 'unchanged'} {OUT} with {len(rows)} parameters ({policies} policies)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
