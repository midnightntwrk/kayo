"""Validate the Lean 4.37 lake check --from-export JSON protocol."""
import json

REQUIRED_PARANOID_CHECKERS = {
    "nanoda",
    "lean4lean",
    "con-ron",
    "con-leche",
    "Lean paranoid",
    "Lean default",
}
PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require_step(steps, name, *, allow_skipped=False):
    step = steps.get(name)
    allowed = ("success", "skipped") if allow_skipped else ("success",)
    if not isinstance(step, dict) or step.get("judgement") not in allowed:
        raise SystemExit(f"missing or unsuccessful {name} report: {step}")
    return step


def checked_axioms(step):
    try:
        message = step["output"]["str"]["string"]
    except (KeyError, TypeError):
        raise SystemExit(f"malformed axiom report: {step}") from None
    if message == "Uses no axioms":
        return set()
    prefix = "Uses axioms: "
    if not isinstance(message, str) or not message.startswith(prefix):
        raise SystemExit(f"unrecognized axiom report: {message!r}")
    names = [name.strip() for name in message[len(prefix):].split(",")]
    used = set(names)
    if "" in used or len(used) != len(names) or not used <= PERMITTED_AXIOMS:
        raise SystemExit(f"invalid or unexpected axioms: {names}")
    return used


def unique_fields(pairs):
    fields = dict(pairs)
    if len(fields) != len(pairs):
        raise SystemExit("duplicate field in lake check report")
    return fields


def invalid_constant(value):
    raise SystemExit(f"invalid JSON constant in lake check report: {value}")


def validate_report(raw, *, fast_mode=False, no_sandbox=False):
    try:
        report = json.loads(raw, object_pairs_hook=unique_fields, parse_constant=invalid_constant)
    except json.JSONDecodeError as err:
        raise SystemExit(f"invalid lake check JSON: {err}") from None
    if not isinstance(report, dict) or report.get("judgement") != "accepted":
        raise SystemExit(f"lake check rejected combined roots: {report}")
    sandboxed = report.get("sandboxed")
    if not isinstance(sandboxed, bool) or (not no_sandbox and not sandboxed):
        raise SystemExit(f"invalid sandbox status: {sandboxed!r}")
    body = report.get("report")
    if not isinstance(body, dict):
        raise SystemExit("missing lake check report")
    for name in ("resolve_dependencies", "build_report"):
        require_step(body, name, allow_skipped=True)
    axioms = checked_axioms(require_step(body, "check_axioms"))
    kernels = body.get("kernel_reports")
    if not isinstance(kernels, dict):
        raise SystemExit("missing kernel reports")
    required = {"Lean default"} if fast_mode else REQUIRED_PARANOID_CHECKERS
    for name in sorted(required.union(kernels)):
        require_step(kernels, name)
    return sandboxed, sorted(kernels), sorted(axioms)
