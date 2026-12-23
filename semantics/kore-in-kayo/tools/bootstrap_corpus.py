#!/usr/bin/env python3
"""Bootstrap the kore-in-kayo corpus from the KORE-in-K corpus metadata.

C-04: this tool reads TOML metadata and treats every `.kore` file as opaque bytes.
It never parses, prints, compares, normalizes or interprets KORE.
A request file is the byte concatenation
`#run <MODULE> <#default|#explicit> (<readings>) {\\n<start bytes>\\n}\\n<definition bytes>`.

Subcommands:
  index           write corpus/index.json (FLOW default, FLOW explicit and LEGACY cases);
                  with --check, write nothing and exit 1 when the file is stale
  same-theory     print the `[[same_theory]]` pairs of semantics/kore/FLOW.toml as JSON over index case ids;
                  exit 1 when a pair names an unknown case or its two expected ends differ in kind
  smoke           render corpus/smoke/ from corpus/smoke.toml
  render          render chosen index cases into a directory
  audit-manifest  write a parse-audit hillclimb manifest over every `.kore` file of the KORE corpus
"""
import argparse
import json
import os
import sys
from pathlib import Path

from common import KORE_ROOT, PROJECT, SPEC_ENTRY, load_toml, open_points, quote_plain, write_if_changed

RUN_ID_ALPHABET = set("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789'-")


def load_reading_map(kore_root: Path) -> dict:
    """Map `kk:<entry>[/<point>]#<reading>` to `(parameter, reading)`."""
    rmap = {}
    for p, et in open_points(kore_root):
        entry = p["entry"]
        point = p.get("point")
        for r in et.get("reading", []):
            rid = f"{entry}/{point}#{r['name']}" if point else f"{entry}#{r['name']}"
            rmap[rid] = (p["name"], r["name"])
    return rmap


def end_spec(block: dict):
    """Return `(exp_kind, exp_payload)` of an end table, keeping the payload as TOML gave it."""
    for kind in ("finals", "refused", "unsupported"):
        if kind in block:
            return kind, block[kind]
    for kind in ("open", "nomodel"):
        if kind in block:
            vals = block[kind]
            return kind, [vals] if isinstance(vals, str) else list(vals)
    if "undetermined" in block:
        u = block["undetermined"]
        return "undetermined", u["entry"] if isinstance(u, dict) else str(u)
    if "unwritable" in block:
        u = block["unwritable"]
        if isinstance(u, dict):
            return "unwritable", {"sort": u["sort"], "entry": u["entry"]}
        if isinstance(u, list) and len(u) == 2:
            return "unwritable", {"sort": u[0], "entry": u[1]}
        raise ValueError(f"unexpected unwritable shape: {u!r}")
    raise ValueError(f"unrecognized end keys: {sorted(block)}")


def rel(path: Path) -> str:
    return str(path.relative_to(KORE_ROOT))


def case(cid, suite, group, waived, def_path, module, start_path, mode, readings, end):
    kind, payload = end_spec(end)
    return {
        "id": cid,
        "suite": suite,
        "group": group,
        "waived": waived,
        "def_path": rel(def_path),
        "module": module,
        "start_path": rel(start_path),
        "mode": mode,
        "readings": readings,
        "exp_kind": kind,
        "exp_payload": payload,
    }


def both_modes(out, cid, group, waived, def_path, module, start_path, readings, default_end, explicit_end):
    if default_end is not None:
        out.append(case(cid, "FLOW", group, waived, def_path, module, start_path, "default", readings, default_end))
    if explicit_end is not None:
        out.append(case(f"{cid}[explicit]", "FLOW-EXPLICIT", group, waived, def_path, module, start_path,
                        "explicit", readings, explicit_end))


def collect_flow(kore_root: Path, rmap: dict) -> list:
    """A strict `[[end]]` block's `defaults` are the decided readings its end rests on (SCHEMA.md 2.3),
    so its explicit-mode case states them as written readings."""
    flow = load_toml(kore_root / "FLOW.toml")
    waived = {w["program"] for w in flow.get("waiver", []) if w.get("check") == "expectation" and "program" in w}
    out = []
    for kk in sorted((kore_root / "texts").glob("*/kore-k.toml")):
        d = kk.parent
        cid = rel(kk)
        inp = load_toml(kk)["inputs"]
        rk = load_toml(d / "entry.toml").get("ruling", {}).get("kore", {})
        both_modes(out, cid, "texts", cid in waived, d / inp["DEF"]["$file"], inp["MODULE"], d / inp["PGM"]["$file"],
                   [], rk.get("default_end", rk.get("end")), rk.get("end"))
    for et_path in sorted((kore_root / "malformed").glob("*/end.toml")):
        d = et_path.parent
        cid = rel(d / "kore-k.toml")
        et = load_toml(et_path)
        both_modes(out, cid, "malformed", cid in waived, d / f"{d.name}.kore", et["module"], d / "start.kore",
                   [], et["end"], et["end"])
    for et_path in sorted((kore_root / "controls").glob("*/end.toml")):
        d = et_path.parent
        et = load_toml(et_path)
        end_field = et.get("end")
        blocks = end_field if isinstance(end_field, list) else ([end_field] if isinstance(end_field, dict) else [])
        for blk in blocks:
            raw = blk.get("readings", [])
            readings = []
            for rid in raw:
                if rid not in rmap:
                    raise ValueError(f"{d.name}: reading {rid} is not in open-points.toml")
                name, reading = rmap[rid]
                readings.append({"id": rid, "parameter": name, "reading": reading})
            if raw:
                parts = "+".join(r.removeprefix("kk:").replace("/", ".").replace("#", ".") for r in raw)
                cid = f"controls/{d.name}/kore-k.{parts}.toml"
                default_end = blk
            else:
                cid = f"controls/{d.name}/kore-k.toml"
                default_end = et.get("default_end", blk)
            both_modes(out, cid, "controls", cid in waived, d / f"{d.name}.kore", et["module"], d / "start.kore",
                       readings, default_end, None)
            explicit_readings = readings + [
                {"id": f"defaults:{name}", "parameter": name, "reading": reading}
                for name, reading in sorted(blk.get("defaults", {}).items())
            ]
            both_modes(out, cid, "controls", cid in waived, d / f"{d.name}.kore", et["module"], d / "start.kore",
                       explicit_readings, None, blk)
    return out


def collect_legacy(kore_root: Path) -> list:
    out = []
    for kk in sorted((kore_root / "cases").glob("*/kore-k.toml")):
        d = kk.parent
        inp = load_toml(kk)["inputs"]
        rk = load_toml(d / "entry.toml")["ruling"]["kore"]
        out.append(case(rel(kk), "LEGACY", "cases", False, d / inp["DEF"]["$file"], inp["MODULE"],
                        d / inp["PGM"]["$file"], "default", [], rk.get("default_end", rk.get("end"))))
    return out


def all_cases() -> list:
    return collect_flow(KORE_ROOT, load_reading_map(KORE_ROOT)) + collect_legacy(KORE_ROOT)


def request_bytes(module: str, mode: str, readings: list, start: bytes, definition: bytes) -> bytes:
    if not module or not set(module) <= RUN_ID_ALPHABET or not module[0].isalpha():
        raise ValueError(f"module name {module!r} is not a KORE identifier")
    pairs = ", ".join(f"{quote_plain(r['parameter'])} = {quote_plain(r['reading'])}" for r in readings).encode("ascii")
    head = b"#run " + module.encode("ascii") + b" #" + mode.encode("ascii") + b" (" + pairs + b") {\n"
    return head + start + b"\n}\n" + definition


def render_case(c: dict) -> bytes:
    return request_bytes(c["module"], c["mode"], c["readings"], (KORE_ROOT / c["start_path"]).read_bytes(),
                         (KORE_ROOT / c["def_path"]).read_bytes())


def cmd_index(args) -> int:
    cases = all_cases()
    counts = {}
    for c in cases:
        counts[c["suite"]] = counts.get(c["suite"], 0) + 1
    doc = {"kore_root": "semantics/kore", "counts": counts, "cases": cases}
    data = (json.dumps(doc, indent=1, ensure_ascii=False) + "\n").encode()
    if args.check:
        if not args.out.exists() or args.out.read_bytes() != data:
            print(f"{args.out} is stale", file=sys.stderr)
            return 1
    else:
        write_if_changed(args.out, data)
    print(json.dumps(counts))
    return 0


def same_theory_pairs(kore_root: Path, by_id: dict) -> tuple:
    """Return `(pairs, faults)`: one row per declared pair and mode, and the pairs that the index contradicts.
    `same_kind` means that a value on one side against a ticket on the other is also a finding.
    Only case ids and end kinds are read; end payloads are not compared."""
    pairs, faults = [], []
    for p in load_toml(kore_root / "FLOW.toml").get("same_theory", []):
        for mode, suffix in (("default", ""), ("explicit", "[explicit]")):
            left, right = p["program"] + suffix, p["same_theory_as"] + suffix
            missing = [cid for cid in (left, right) if cid not in by_id]
            if missing:
                faults.append(f"not in the index: {', '.join(missing)}")
                continue
            kinds = by_id[left]["exp_kind"], by_id[right]["exp_kind"]
            if left == right:
                faults.append(f"{left} is paired with itself")
            if kinds[0] != kinds[1]:
                faults.append(f"{left} expects {kinds[0]} but {right} expects {kinds[1]}")
            pairs.append({"left": left, "right": right, "relation": p["relation"], "mode": mode,
                          "same_kind": p.get("same_kind", False), "exp_kind": list(kinds),
                          "waived": by_id[left]["waived"] or by_id[right]["waived"]})
    return pairs, faults


def cmd_same_theory(args) -> int:
    pairs, faults = same_theory_pairs(KORE_ROOT, {c["id"]: c for c in all_cases()})
    if not args.check:
        data = json.dumps({"kore_root": "semantics/kore", "pairs": pairs}, indent=1, ensure_ascii=False) + "\n"
        if args.out:
            write_if_changed(args.out, data.encode())
        else:
            sys.stdout.write(data)
    for f in faults:
        print(f, file=sys.stderr)
    print(f"{len(pairs)} pair instances, {len(faults)} faults", file=sys.stderr)
    return 1 if faults else 0


def cmd_smoke(args) -> int:
    spec = load_toml(args.manifest)
    by_id = {c["id"]: c for c in all_cases()}
    out_dir = args.manifest.parent / spec["out_dir"]
    written = []
    for s in spec["smoke"]:
        if "case" in s:
            c = by_id[s["case"]]
            data = render_case(c) if s.get("form", "request") == "request" else (KORE_ROOT / c["def_path"]).read_bytes()
        else:
            data = (KORE_ROOT / s["definition"]).read_bytes()
        path = out_dir / f"{s['name']}.kore"
        write_if_changed(path, data)
        written.append(path)
    stale = [p for p in out_dir.glob("*.kore") if p not in written and p.name not in spec.get("authored", [])]
    for p in stale:
        p.unlink()
    print(f"rendered {len(written)} smoke files into {out_dir}" + (f"; removed {len(stale)} stale" if stale else ""))
    return 0


def cmd_render(args) -> int:
    by_id = {c["id"]: c for c in all_cases()}
    for cid in args.ids:
        slug = cid.replace("/", "__").replace("[", "_").replace("]", "")
        write_if_changed(args.out_dir / f"{slug}.kore", render_case(by_id[cid]))
    return 0


def toml_str(s: str) -> str:
    return json.dumps(s, ensure_ascii=False)


def cmd_audit_manifest(args) -> int:
    """Corpus files are copied beside the manifest, since hillclimb reads only relative paths below it.
    Every `.kore` file is either a definition (audited as a document) or a pattern (start.kore, pgm*.kore),
    audited as the start of a default-mode request over its directory's definition."""
    out = args.out_dir.resolve()
    (out / "requests").mkdir(parents=True, exist_ok=True)
    defs_by_dir = {}
    for c in all_cases():
        d = (KORE_ROOT / c["def_path"]).parent
        defs_by_dir.setdefault(d, (c["module"], KORE_ROOT / c["def_path"]))
    programs = []
    for group in args.groups:
        for f in sorted((KORE_ROOT / group).glob("*/*.kore")):
            is_pattern = f.name == "start.kore" or f.name.startswith("pgm")
            pid = rel(f)
            if not is_pattern:
                copy = out / "definitions" / pid.replace("/", "__")
                write_if_changed(copy, f.read_bytes())
                programs.append((f"def:{pid}", copy))
                continue
            if f.parent in defs_by_dir:
                module, def_path = defs_by_dir[f.parent]
            else:
                defs = [g for g in sorted(f.parent.glob("*.kore")) if g.name != "start.kore" and not g.name.startswith("pgm")]
                if len(defs) != 1:
                    raise ValueError(f"{f}: no unique definition beside it")
                module, def_path = "AUDIT", defs[0]
            req = out / "requests" / (pid.replace("/", "__"))
            write_if_changed(req, request_bytes(module, "default", [], f.read_bytes(), def_path.read_bytes()))
            programs.append((f"run:{pid}", req))
    if args.limit:
        programs = programs[: args.limit]
    lines = [
        "[spec]",
        f"entry = {toml_str(Path(os.path.relpath(SPEC_ENTRY, out)).as_posix())}",
        'driver = "source"',
        'eval = "parse_kore_result"',
        "",
        *(line for leg in args.legs for line in ("[[subject]]", f"kind = {toml_str(leg)}", "")),
        "[[subject]]",
        'kind = "expected"',
        'role = "oracle"',
        "",
        "[budget]",
        "time_ms = 60000",
        "",
        "[[projection]]",
        'name = "result"',
        'kind = "end"',
        'eval = "parse_kore_result"',
        'compare = ["result"]',
        "",
    ]
    for pid, path in programs:
        lines += ["[[case]]", f"id = {toml_str(pid)}", f"file = {toml_str(str(path.relative_to(out)))}",
                  'expect = "ok:parsed"', ""]
    write_if_changed(out / "hillclimb.toml", "\n".join(lines).encode())
    print(f"wrote {out / 'hillclimb.toml'} with {len(programs)} programs")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("index")
    p.add_argument("--out", type=Path, default=PROJECT / "corpus" / "index.json")
    p.add_argument("--check", action="store_true", help="exit 1 when the index is stale, writing nothing")
    p.set_defaults(fn=cmd_index)
    p = sub.add_parser("same-theory")
    p.add_argument("--out", type=Path, default=None, help="write the JSON here instead of to stdout")
    p.add_argument("--check", action="store_true", help="only check the pairs against the index")
    p.set_defaults(fn=cmd_same_theory)
    p = sub.add_parser("smoke")
    p.add_argument("--manifest", type=Path, default=PROJECT / "corpus" / "smoke.toml")
    p.set_defaults(fn=cmd_smoke)
    p = sub.add_parser("render")
    p.add_argument("--out-dir", type=Path, required=True)
    p.add_argument("ids", nargs="+")
    p.set_defaults(fn=cmd_render)
    p = sub.add_parser("audit-manifest")
    p.add_argument("--out-dir", type=Path, required=True)
    p.add_argument("--groups", nargs="+", default=["texts", "malformed", "controls", "cases"])
    p.add_argument("--legs", nargs="+", default=["native"])
    p.add_argument("--limit", type=int, default=0)
    p.set_defaults(fn=cmd_audit_manifest)
    args = ap.parse_args()
    return args.fn(args)


if __name__ == "__main__":
    sys.exit(main())
