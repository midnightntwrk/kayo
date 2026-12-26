#!/usr/bin/env python3
"""Generate spec/readings_data.kayo from spec/open-points.toml.

C-04: this tool reads only `spec/open-points.toml` and `spec/readings_data.kayo`.
It never reads a `.kore` file.

Each `[[parameter]]` states its `name`, `entry`, `alternatives` and optional `point`, and exactly one decision:
`default`, or `policy` with `picks`.
The generator refuses a table that `KoreLean.Registry.wellFormed` would refuse.

Usage:
  gen_registry.py            write spec/readings_data.kayo when its content changed
  gen_registry.py --check    exit 1 when spec/readings_data.kayo is stale
  gen_registry.py --json     print the table as JSON
"""
import argparse
import json
import sys
import tomllib
from pathlib import Path

PROJECT = Path(__file__).resolve().parent.parent
REGISTRY = PROJECT / "spec" / "open-points.toml"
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


def lit(text: str) -> str:
    """Quote metadata text that reads the same in a Kayo string literal; refuse text that needs escaping."""
    if any(ord(ch) < 32 or ord(ch) > 126 or ch in '"\\' for ch in text):
        raise ValueError(f"{text!r} needs escaping")
    return f'"{text}"'


OPTIONAL_FIELDS = {"point", "weak", "hooks", "naming_alt", "spelling_sensitive"}


def table(registry: Path) -> list:
    rows = []
    for p in tomllib.loads(registry.read_text(encoding="utf-8"))["parameter"]:
        fields = set(p) - OPTIONAL_FIELDS
        if fields == {"name", "entry", "alternatives", "policy", "picks"}:
            decision = {"kind": "policy", "name": p["policy"], "picks": p["picks"]}
        elif fields == {"name", "entry", "alternatives", "default"}:
            decision = {"kind": "fixed", "name": p["default"], "picks": []}
        else:
            raise ValueError(f"{p.get('name')}: unexpected or missing fields {sorted(p)}")
        rows.append({
            "key": p["name"],
            "entry": p["entry"],
            "point": p.get("point", ""),
            "alternatives": p["alternatives"],
            "decision": decision,
            "weak": p.get("weak", ""),
            "hooks": p.get("hooks", []),
            "naming_alt": p.get("naming_alt", []),
            "spelling_sensitive": p.get("spelling_sensitive", False),
        })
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
        if r["weak"] and r["weak"] not in alts:
            raise ValueError(f"{r['key']}: weak {r['weak']} is not an alternative")
        if any(v not in alts for v in r["naming_alt"]):
            raise ValueError(f"{r['key']}: naming_alt {r['naming_alt']} has non-alternative")
        if not isinstance(r["spelling_sensitive"], bool):
            raise ValueError(f"{r['key']}: spelling_sensitive must be bool")
        if not isinstance(r["hooks"], list) or any(not isinstance(h, str) or not h for h in r["hooks"]):
            raise ValueError(f"{r['key']}: malformed hooks {r['hooks']}")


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
    out += ["        ],", "        [],", "        |acc, xs| List::concat(acc, xs),", "    )", "}"]

    hook_map: dict[str, list[str]] = {}
    for r in rows:
        for h in r["hooks"]:
            hook_map.setdefault(h, []).append(r["key"])
    out += ["", "pub fn hook_param_table() -> List<(Str, List<Str>)> {", "    ["]
    for h in sorted(hook_map):
        ps = hook_map[h]
        line = f"        ({lit(h)}, {strs(ps)}),"
        if len(ps) >= 5 or len(line) > 120:
            out += [f"        ({lit(h)}, ["]
            out += [f"            {lit(k)}," for k in ps]
            out += ["        ]),"]
        else:
            out += [line]
    out += ["    ]", "}"]

    out += ["", "pub fn weak_reading_table() -> List<(Str, Str)> {", "    ["]
    for r in rows:
        if r["weak"]:
            out += [f"        ({lit(r['key'])}, {lit(r['weak'])}),"]
    out += ["    ]", "}"]

    out += ["", "pub fn naming_alt_table() -> List<(Str, List<Str>)> {", "    ["]
    for r in rows:
        if r["naming_alt"]:
            out += [f"        ({lit(r['key'])}, {strs(r['naming_alt'])}),"]
    out += ["    ]", "}"]

    out += ["", "pub fn spelling_sensitive_params() -> List<Str> {", "    ["]
    for r in rows:
        if r["spelling_sensitive"]:
            out += [f"        {lit(r['key'])},"]
    out += ["    ]", "}", ""]
    return "\n".join(out)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args()
    rows = table(REGISTRY)
    if args.json:
        print(json.dumps(rows, indent=1))
        return 0
    text = render(rows).encode()
    if args.check:
        if not OUT.exists() or OUT.read_bytes() != text:
            print(f"{OUT} is stale", file=sys.stderr)
            return 1
        return 0
    changed = not OUT.exists() or OUT.read_bytes() != text
    if changed:
        OUT.write_bytes(text)
    policies = sum(1 for r in rows if r["decision"]["kind"] == "policy")
    print(f"{'wrote' if changed else 'unchanged'} {OUT} with {len(rows)} parameters ({policies} policies)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
