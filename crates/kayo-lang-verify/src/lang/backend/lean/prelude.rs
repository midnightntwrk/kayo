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

#[cfg(test)]
mod tests {
    use super::{common, embedded};

    const ROOT_MODULE: &str = include_str!("../../../../../../lean/kayo-prelude/KayoPrelude.lean");

    #[test]
    fn every_embedded_prelude_source_affects_the_fingerprint() {
        let imported = ROOT_MODULE
            .lines()
            .filter_map(|line| line.strip_prefix("public import "))
            .map(|module| format!("{}.lean", module.trim().replace('.', "/")))
            .collect::<Vec<_>>();
        let embedded_paths = embedded::SOURCES
            .iter()
            .map(|&(path, _)| path.to_owned())
            .collect::<Vec<_>>();
        assert_eq!(
            embedded_paths, imported,
            "embedded::SOURCES must list exactly the modules KayoPrelude.lean imports, in order"
        );

        let mut emitted = String::new();
        common(&mut emitted);
        let emitted_lines = emitted.lines().collect::<std::collections::HashSet<_>>();
        for &(path, src) in embedded::SOURCES {
            let body = src
                .lines()
                .filter(|line| {
                    !line.starts_with("public import")
                        && !matches!(*line, "module" | "@[expose] public section")
                        && !line.trim().is_empty()
                })
                .collect::<Vec<_>>();
            assert!(!body.is_empty(), "embedded prelude source `{path}` is empty");
            for line in body {
                assert!(
                    emitted_lines.contains(line),
                    "line `{line}` of `{path}` is missing from the emitted prelude"
                );
            }
        }
    }
}
