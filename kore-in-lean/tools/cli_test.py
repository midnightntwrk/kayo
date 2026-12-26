"""Exercise the installed front ends and a syntax-level alias refusal."""
import json
from pathlib import Path
import subprocess
import tempfile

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
assert json.loads(run(main, *inputs, "--json", "--verify", "--fixed-defaults").stdout) == {"finals": ["Lblb{}()"]}
p = subprocess.run([".lake/build/bin/kore-lean", "model", *inputs, "--json", "--fixed-defaults"],
                   text=True, capture_output=True)
assert p.returncode in (0, 3) and json.loads(p.stdout)["p3"] in ("yes", "no", "unknown")
with tempfile.TemporaryDirectory() as tmp:
    start = Path(tmp) / "start.kore"
    mini = Path(tmp) / "mini.kore"
    boolean = 'hooked-sort SortB{} [hook{}("BOOL.Bool")]'
    integer = 'hooked-sort SortN{} [hook{}("INT.Int")]'
    pick = """hooked-symbol Lblpick{SortX,SortY}(SortB{},SortX,SortY) : SortX
        [function{}(),total{}(),hook{}("KEQUAL.ite")]"""
    number = r'\dv{SortN{}}("1")'
    carries = "hook-at-declared-sort=hook-carries"

    def profile(decls, initial):
        mini.write_text("[]\nmodule MINI\n  sort SortS{} []\n  " + "\n  ".join(decls) + "\nendmodule []")
        start.write_text(initial)
        return mini, "MINI", start, "--json"

    probe = profile([boolean, integer, pick], number)
    for flag in [carries, "--fixed-defaults"]:
        assert json.loads(run(model, *probe, flag).stdout)["p3"] == "yes"
        assert "nomodel" in json.loads(run(main, *probe, flag, "--verify").stdout)
        assert json.loads(run(model, *probe, flag, "--deployed").stdout)["p3"] == "no"
    assert json.loads(run(model, *probe, "--deployed", "hook-at-declared-sort=rest").stdout)["p3"] == "yes"
    partial = profile([boolean, integer, pick.replace("total{}(),", "")], number)
    assert json.loads(run(model, *partial, carries).stdout)["p3"] == "yes"
    assert json.loads(run(model, *partial, "--deployed", carries, status=3).stdout)["p3"] == "unknown"
    safe = pick.replace("{SortX,SortY}", "{SortX}").replace("SortY", "SortX")
    for decls, initial in [([boolean], r'\dv{SortB{}}("true")'), ([integer], number),
                           ([boolean, integer], number), ([boolean, integer, safe], number)]:
        probe = profile(decls, initial)
        assert json.loads(run(model, *probe, "--deployed", carries).stdout)["p3"] == "yes"
        assert json.loads(run(main, *probe, "--verify", carries).stdout) == {"finals": [initial]}

    call = "peel{}(" + "succ{}(" * 40 + "zero{}()" + ")" * 41
    start.write_text(call)
    tiny = ("tools/recursive.kore", "RECURSIVE", start, "--json",
            "functional-attribute-meaning=functional-axiom", "constructor-attribute-meaning=no-confusion")
    for replay in ([], ["--verify"]):
        assert json.loads(run(main, *tiny, "--eval-mode=cbv", *replay).stdout) == {"finals": ["zero{}()"]}
    for mode in ([], ["--eval-mode=auto"], ["--eval-mode=step"]):
        assert json.loads(run(main, *tiny, *mode, "--verify").stdout) == {"unsupported": "unsupported:search-bound"}
    # D-01 through D-03. The recursive definition already contributes one indexed head.
    many = Path(tmp) / "many.kore"
    base = Path("tools/recursive.kore").read_text()
    for count in (256, 257):
        extra = "\n".join([
            "  symbol f0{}() : Nat{} [function{}()]",
            r"  axiom{R} \equals{Nat{},R}(f0{}(), zero{}()) []",
            *("  symbol f%d{}(Nat{}) : Nat{} [function{}()]\n" % i
              + r"  axiom{R} \equals{Nat{},R}(f%d{}(X:Nat{}), X:Nat{}) []" % i
              for i in range(1, count - 1)),
        ])
        many.write_text(base.replace("endmodule", extra + "\nendmodule"))
        for mode in ("auto", "cbv"):
            start.write_text(call)
            result = run(main, many, *tiny[1:], "--eval-mode=" + mode, "--verify")
            expected = ({"unsupported": "unsupported:search-bound"} if count == 256 and mode == "auto"
                        else {"finals": ["zero{}()"]})
            assert json.loads(result.stdout) == expected, (count, mode, result.stdout)
            if count == 257:
                start.write_text("f0{}()")
                result = run(main, many, *tiny[1:], "--eval-mode=" + mode, "--verify")
                assert json.loads(result.stdout) == {"finals": ["zero{}()"]}
    start.write_text(call)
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
