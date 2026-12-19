"""Exercise the installed front ends and a syntax-level alias refusal."""
import json
from pathlib import Path
import subprocess
import tempfile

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
assert json.loads(run(main, *inputs, "--json", "--verify", "--fixed-defaults").stdout) == {"finals": ["Lblb{}()"]}
p = subprocess.run([".lake/build/bin/kore-lean", "model", *inputs, "--json", "--fixed-defaults"],
                   text=True, capture_output=True)
assert p.returncode in (0, 3) and json.loads(p.stdout)["p3"] in ("yes", "no", "unknown")
with tempfile.TemporaryDirectory() as tmp:
    start = Path(tmp) / "start.kore"
    call = "peel{}(" + "succ{}(" * 40 + "zero{}()" + ")" * 41
    start.write_text(call)
    tiny = ("tools/recursive.kore", "RECURSIVE", start, "--json",
            "functional-attribute-meaning=functional-axiom", "constructor-attribute-meaning=no-confusion")
    for replay in ([], ["--verify"]):
        assert json.loads(run(main, *tiny, "--eval-mode=cbv", *replay).stdout) == {"finals": ["zero{}()"]}
    for mode in ([], ["--eval-mode=auto"], ["--eval-mode=step"]):
        assert json.loads(run(main, *tiny, *mode, "--verify").stdout) == {"unsupported": "unsupported:search-bound"}
    assert "--eval-mode" in run(main, *tiny, "--eval-mode=other", status=2).stderr
    assert "--eval-mode" in run(model, *tiny, "--eval-mode=cbv", status=2).stderr
    table = Path(tmp) / "priority.kore"
    table.write_text(r"""[]
module PRIORITY
  hooked-sort I{} [hook{}("INT.Int"), hasDomainValues{}()]
  symbol lookup{}(I{}) : I{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{I{},R}(lookup{}(X:I{}), \dv{I{}}("-1"))) [owise{}()]
""" + "\n".join(
        r'  axiom{R} \implies{R}(\top{R}(), \equals{I{},R}(lookup{}(\dv{I{}}("%d")), \dv{I{}}("1"))) [priority{}("20")]' % i
        for i in range(1210)
    ) + "\nendmodule []")
    for key, expected in [(1209, 1), (1210, -1)]:
        start.write_text(r'lookup{}(\dv{I{}}("%d"))' % key)
        result = run(main, table, "PRIORITY", start, "--eval-mode=cbv", "--verify", "--json")
        assert json.loads(result.stdout) == {"finals": [r'\dv{I{}}("%d")' % expected]}
    path = Path(tmp) / "alias.kore"
    path.write_text("[] module M sort S{} [] alias bad{}() : S{} where X:S{} := X:S{} [] endmodule []")
    entry = "kk:t419-alias-sentence"
    assert json.loads(run(main, path, "M", inputs[-1], "--verify", "--json").stdout) == {"refused": entry}
    tsv = Path(tmp) / "cases.tsv"
    tsv.write_text(f"alias\t{path}\tM\t{inputs[-1]}\tdefault\t\t200\trefused\t{entry}\n")
    fields = run(batch, tsv).stdout.split("\t")
    assert fields[1] == "pass" and fields[4] == "true", fields
print("CLI regressions passed")
