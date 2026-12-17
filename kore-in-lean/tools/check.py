"""Check the module graph, source restrictions and compiled dependencies."""
from functools import cache
from pathlib import Path
import re
import subprocess

files = [*Path("KoreLean").rglob("*.lean"), *Path(".").glob("*.lean"), *Path("tools").glob("*.lean")]
imports = {}
for path in files:
    content = path.read_text()
    name = ".".join(path.with_suffix("").parts)
    imports[name] = re.findall(r"^import (KoreLean[.\w]*)", content, re.M)
    # KORE uses the word axiom in quoted examples and test fixtures.
    code = re.sub(r'/\-.*?\-/|--[^\n]*|r#".*?"#|"(?:\\.|[^"\\])*"', " ", content, flags=re.S)
    bad = re.search(r"\b(sorry|admit|native_decide|unsafe|partial\s+def|implemented_by|axiom)\b", code)
    if bad:
        raise SystemExit(f"{path} contains {bad[0]}")

@cache
def closure(name):
    return {name}.union(*(closure(child) for child in imports[name]))

@cache
def depth(name):
    return max((1 + depth(child) for child in imports[name]), default=0)

logic = closure("KoreLean.Logic")
for name in logic:
    if re.search(r"\.(Parser|Interpreter|Builtins|Backend|CLI|Search|Host)(\.|$)", name):
        raise SystemExit(f"Logic imports {name}")
longest = max(depth(name) for name in imports if not name.startswith("tools."))
print(f"Import depth {longest}, Logic closure {len(logic)} modules, source checks passed")
if longest >= 55:
    raise SystemExit("Excessive import depth")
audit = Path("tools/Axioms.lean").read_text()
command = ["lake", "env", "lean", "--stdin"]
# Independent executable roots all declare main, so import them separately.
for path in sorted(Path(".").glob("*.lean")):
    if path.stem == "KoreLean":
        continue
    script = f"import {path.stem}\nimport Lean\n" + audit[audit.index("open Lean"):]
    script = script.replace("!(`KoreLean).isPrefixOf mod", f"mod != `{path.stem}")
    subprocess.run(command, input=script, text=True, check=True)
subprocess.run(command, input=audit, text=True, check=True)
