pub(crate) const OPTIONS: &str = "set_option autoImplicit false\nset_option linter.unusedVariables false\nset_option linter.constructorNameAsVariable false\nset_option match.ignoreUnusedAlts true\nset_option maxRecDepth 16384\nset_option maxHeartbeats 8000000\n";

#[path = "../../../../../../lean/kayo-prelude/embedded.rs"]
mod embedded;

pub(crate) fn standalone(out: &mut String) {
    common(out);
    out.push_str("namespace KayoSpec\n");
}

pub(crate) fn common(out: &mut String) {
    out.push_str(OPTIONS);
    for &(_, src) in embedded::SOURCES {
        for line in src.lines() {
            if !line.starts_with("public import")
                && !matches!(line, "module" | "@[expose] public section")
            {
                out.push_str(line);
                out.push('\n');
            }
        }
    }
}
