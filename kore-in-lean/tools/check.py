"""Check the module graph, KoreLean.Logic isolation, and paranoid kernel soundness via `lake check --paranoid --json`."""
from functools import cache
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

REQUIRED_PARANOID_CHECKERS = {
    "nanoda",
    "lean4lean",
    "con-ron",
    "con-leche",
    "Lean paranoid",
    "Lean default",
}

files = [*Path("KoreLean").rglob("*.lean"), *Path(".").glob("*.lean"), *Path("tools").glob("*.lean")]
imports = {}
for path in files:
    content = path.read_text()
    name = ".".join(path.with_suffix("").parts)
    imports[name] = re.findall(r"^import (KoreLean[.\w]*)", content, re.M)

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
print(f"Import depth {longest}, Logic closure {len(logic)} modules")
if longest >= 55:
    raise SystemExit(f"Excessive import depth: {longest} >= 55")

subprocess.run(["lake", "build"], check=True)
no_sandbox = os.environ.get("KAYO_LEAN_NO_SANDBOX", "").lower() in ("1", "true")
fast_mode = os.environ.get("KAYO_LEAN_FAST_CHECK", "").lower() in ("1", "true")
# Check KoreLean and the unified executable root Main.
roots = ["KoreLean", *[p.stem for p in sorted(Path(".").glob("*.lean")) if p.stem != "KoreLean"]]
with tempfile.TemporaryDirectory() as td:
    for root in roots:
        exp_path = Path(td) / f"{root}.ndjson"
        with exp_path.open("w") as f:
            exp = subprocess.run(["lake", "env", "leanexport", root], stdout=f, stderr=subprocess.PIPE, text=True)
            if exp.returncode != 0:
                raise SystemExit(f"leanexport {root} failed:\n{exp.stderr}")
        cmd = ["lake", "check", "--from-export", str(exp_path), "--json"]
        if not fast_mode:
            cmd.insert(2, "--paranoid")
        if no_sandbox:
            cmd.insert(2, "--inadvisably-no-sandbox")
        proc = subprocess.run(cmd, capture_output=True, text=True)
        if proc.returncode != 0:
            raise SystemExit(f"`{' '.join(cmd)}` failed for {root} (exit {proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
        report = json.loads(proc.stdout)
        if report.get("judgement") != "accepted":
            raise SystemExit(f"lake check rejected {root}: {report}")
        if not fast_mode:
            krep = report.get("report", {}).get("kernel_reports", {})
            missing = REQUIRED_PARANOID_CHECKERS - set(krep.keys())
            failed = [k for k in REQUIRED_PARANOID_CHECKERS if krep.get(k, {}).get("judgement") != "success"]
            if missing or failed:
                raise SystemExit(f"paranoid kernel_reports incomplete for {root}: missing={missing} failed={failed}")
        print(f"lake check accepted {root} (paranoid={not fast_mode}, sandboxed={report.get('sandboxed')}): {report['report']['check_axioms']['output']}")
