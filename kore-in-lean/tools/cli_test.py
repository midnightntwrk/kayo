"""Exercise the installed front ends and a syntax-level alias refusal."""
import json
from pathlib import Path
import subprocess
import tempfile

def run(name, *args, status=0):
    p = subprocess.run([Path(".lake/build/bin") / name, *args], text=True, capture_output=True)
    assert p.returncode == status, (name, args, p)
    return p

main = "kore-lean"
model = main + "-model"
batch = main + "-corpus"
case = "c1-t409-alone"
folder = Path("../semantics/kore/controls") / case
inputs = (folder / (case + ".kore"), case.upper(), folder / "start.kore")
compare = main + "-compare"
for name in [main, model, batch, compare]:
    assert run(name, "-h").stdout == run(name, "--help").stdout
    assert "4.37.0" in run(name, "--version").stdout
    args = [] if name in (batch, compare) else ["MODULE", inputs[-1]]
    assert "error: cannot read 'missing.kore':" in run(name, "missing.kore", *args, status=2).stderr
    if name not in (batch, compare):
        run(name, *inputs, "unknown-key=yes", status=2)
assert len(run(main, "--list-readings").stdout.splitlines()) == 166
assert json.loads(run(main, *inputs, "--json", "--verify", "--fixed-defaults").stdout) == {"finals": ["Lblb{}()"]}
p = subprocess.run([".lake/build/bin/kore-lean-model", *inputs, "--json", "--fixed-defaults"],
                   text=True, capture_output=True)
assert p.returncode in (0, 3) and json.loads(p.stdout)["p3"] in ("yes", "no", "unknown")
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "alias.kore"
    path.write_text("[] module M sort S{} [] alias bad{}() : S{} where X:S{} := X:S{} [] endmodule []")
    entry = "kk:t419-alias-sentence"
    assert json.loads(run(main, path, "M", inputs[-1], "--verify", "--json").stdout) == {"refused": entry}
    tsv = Path(tmp) / "cases.tsv"
    tsv.write_text(f"alias\t{path}\tM\t{inputs[-1]}\tdefault\t\t200\trefused\t{entry}\n")
    fields = run(batch, tsv).stdout.split("\t")
    assert fields[1] == "pass" and fields[4] == "true", fields
print("CLI regressions passed")
