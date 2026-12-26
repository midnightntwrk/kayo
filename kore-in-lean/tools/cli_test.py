"""Exercise CLI options and structured reports. KORE cases live in tools/CLIFixtures.lean."""
import json
from pathlib import Path
import subprocess

from check_report import validate_report


def check_reports():
    def reject(raw):
        try:
            validate_report(raw)
        except SystemExit:
            return
        raise AssertionError(f"accepted invalid lake check report: {raw}")

    # D-22
    names = ["Lean default", "Lean paranoid", "lean4lean", "nanoda", "con-ron", "con-leche"]
    kernels = {name: {"judgement": "success"} for name in names}
    output = {"string": "Uses no axioms"}
    body = {
        "resolve_dependencies": {"judgement": "skipped"},
        "build_report": {"judgement": "skipped"},
        "check_axioms": {"judgement": "success", "output": {"str": output}},
        "kernel_reports": kernels,
    }
    report = {"judgement": "accepted", "sandboxed": True, "report": body}
    assert validate_report(json.dumps(report)) == (True, sorted(names), [])
    for raw in ("{", "null", "[]", "{}", '{"judgement":"accepted"}'):
        reject(raw)
    reject('{"judgement":"failure",' + json.dumps(report)[1:])
    reject('{"extra":NaN,' + json.dumps(report)[1:])
    reject(json.dumps({**report, "sandboxed": False}))
    for key in body:
        reject(json.dumps({**report, "report": {k: v for k, v in body.items() if k != key}}))
    for name in names:
        step = kernels.pop(name)
        reject(json.dumps(report))
        kernels[name] = {"judgement": "skipped"}
        reject(json.dumps(report))
        kernels[name] = step
    default = {"Lean default": kernels["Lean default"]}
    fast = json.dumps({**report, "report": {**body, "kernel_reports": default}})
    validate_report(fast, fast_mode=True)
    reject(fast)
    body["check_axioms"]["judgement"] = "skipped"
    reject(json.dumps(report))
    body["check_axioms"]["judgement"] = "success"
    for message in (None, "unknown", "Uses axioms: ", "Uses axioms: propext,"):
        output["string"] = message
        reject(json.dumps(report))

    # D-23
    output["string"] = "Uses axioms: propext, Classical.choice, Quot.sound"
    assert validate_report(json.dumps(report))[2] == ["Classical.choice", "Quot.sound", "propext"]
    output["string"] += ", Additional.assumption"
    reject(json.dumps(report))


check_reports()


def run(cmd, *args, status=0):
    p = subprocess.run([Path(".lake/build/bin") / cmd[0], *cmd[1:], *args], text=True, capture_output=True)
    assert p.returncode == status, (cmd, args, p)
    return p

main = ("kore-lean",)
model = ("kore-lean", "model")
batch = ("kore-lean", "corpus")
case = "c1-t409-alone"
folder = Path("../semantics/kore/controls") / case
inputs = (folder / (case + ".kore"), case.upper(), folder / "start.kore")
compare = ("kore-lean", "compare")
for cmd in [main, model, batch, compare]:
    assert run(cmd, "-h").stdout == run(cmd, "--help").stdout
    assert "4.37." in run(cmd, "--version").stdout
    args = [] if cmd in (batch, compare) else ["MODULE", inputs[-1]]
    assert "error: cannot read 'missing.kore':" in run(cmd, "missing.kore", *args, status=2).stderr
    if cmd not in (batch, compare):
        run(cmd, *inputs, "unknown-key=yes", status=2)
assert len(run(main, "--list-readings").stdout.splitlines()) == 166
p = subprocess.run([".lake/build/bin/kore-lean", "model", *inputs, "--json", "--fixed-defaults"],
                   text=True, capture_output=True)
assert p.returncode in (0, 3) and json.loads(p.stdout)["p3"] in ("yes", "no", "unknown")
assert "--eval-mode" in run(main, *inputs, "--eval-mode=other", status=2).stderr
assert "--eval-mode" in run(model, *inputs, "--eval-mode=cbv", status=2).stderr
print("CLI regressions passed")
