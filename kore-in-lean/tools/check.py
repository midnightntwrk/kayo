"""Check the module graph, KoreLean.Logic isolation, and one multi-root kernel export."""
from functools import cache
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_report import validate_report


# D-21
roots = ["KoreLean", "Main"]
files = [*Path("KoreLean").rglob("*.lean"), *Path(".").glob("*.lean"), *Path("tools").glob("*.lean")]
forbidden = re.compile(r"\b(?:sorry|sorryAx|native_decide)\b|\baxiom\s+[\w.']+\s*[:({\[]")
imports = {}
for path in files:
    content = path.read_text()
    if hit := forbidden.search(content):
        raise SystemExit(f"forbidden Lean construct in {path}: {hit.group()}")
    if path.parent == Path("tools"):
        continue
    name = ".".join(path.with_suffix("").parts)
    imports[name] = re.findall(r"^\s*(?:public\s+)?import\s+(KoreLean[.\w]*)", content, re.M)


@cache
def closure(name):
    return {name}.union(*(closure(child) for child in imports[name]))


@cache
def depth(name):
    return max((1 + depth(child) for child in imports[name]), default=0)


if missing := set(roots) - imports.keys():
    raise SystemExit(f"missing export roots: {sorted(missing)}")
covered = set().union(*(closure(root) for root in roots))
if uncovered := imports.keys() - covered:
    raise SystemExit(f"modules outside export roots: {sorted(uncovered)}")
logic = closure("KoreLean.Logic")
for name in logic:
    if re.search(r"\.(Parser|Interpreter|Builtins|Backend|CLI|Search|Host)(\.|$)", name):
        raise SystemExit(f"Logic imports {name}")
if len(logic) != 73 or "KoreLean.Semantics.BinarySpec" not in logic:
    raise SystemExit(f"expected 73 Logic modules including BinarySpec, got {sorted(logic)}")
longest = max(map(depth, imports))
main_depth = depth("Main")
main_closure = closure("Main")
main_proofs = sum(name.startswith("KoreLean.Proofs.") for name in main_closure)
if "KoreLean.ModelCheck" in main_closure:
    raise SystemExit("Main imports model-checking proofs")
print(f"Import depth {longest}, Main {main_depth}, Main closure {len(main_closure)} modules "
      f"({main_proofs} proof modules), Logic closure {len(logic)} modules")
if longest > 48:
    raise SystemExit(f"Excessive import depth: {longest} > 48")
if main_depth > 42:
    raise SystemExit(f"Main import-depth regression: {main_depth} > 42")

subprocess.run(["lake", "build"], check=True)
no_sandbox = os.environ.get("KAYO_LEAN_NO_SANDBOX", "").lower() in ("1", "true")
fast_mode = os.environ.get("KAYO_LEAN_FAST_CHECK", "").lower() in ("1", "true")
with tempfile.TemporaryDirectory() as td:
    exp_path = Path(td) / "combined.ndjson"
    with exp_path.open("wb") as output:
        exp = subprocess.run(["lake", "env", "leanexport", *roots], stdout=output, stderr=subprocess.PIPE)
    if exp.returncode != 0:
        raise SystemExit(f"leanexport {roots} failed:\n{exp.stderr.decode(errors='replace')}")
    if exp_path.stat().st_size == 0:
        raise SystemExit("leanexport produced an empty export")
    cmd = ["lake", "check"]
    if not fast_mode:
        cmd.append("--paranoid")
    if no_sandbox:
        cmd.append("--inadvisably-no-sandbox")
    cmd.extend(["--from-export", str(exp_path), "--json"])
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        raise SystemExit(f"`{' '.join(cmd)}` failed for {roots} (exit {proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
    sandboxed, kernels, axioms = validate_report(proc.stdout, fast_mode=fast_mode, no_sandbox=no_sandbox)
    print(f"lake check accepted {roots} ({len(covered)} modules, paranoid={not fast_mode}, "
          f"sandboxed={sandboxed}, kernels={kernels}, axioms={axioms})")
