#[path = "../../lean/kayo-prelude/embedded.rs"]
mod embedded;

pub(super) fn hash_prelude(hasher: &mut blake3::Hasher, workspace: &std::path::Path) {
    println!(
        "cargo:rerun-if-changed={}",
        workspace.join("lean/kayo-prelude/embedded.rs").display()
    );
    for &(file, source) in embedded::SOURCES {
        let rel = format!("lean/kayo-prelude/{file}");
        println!("cargo:rerun-if-changed={}", workspace.join(&rel).display());
        super::update_len_prefixed(hasher, rel.as_bytes());
        super::update_len_prefixed(hasher, source.as_bytes());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_embedded_prelude_source_affects_the_fingerprint() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mut actual = blake3::Hasher::new();
        hash_prelude(&mut actual, &root);
        let mut expected = blake3::Hasher::new();
        let exports = include_str!("../../lean/kayo-prelude/KayoPrelude.lean");
        for name in exports
            .lines()
            .filter_map(|line| line.strip_prefix("public import "))
        {
            let rel = format!("lean/kayo-prelude/{}.lean", name.replace('.', "/"));
            crate::update_len_prefixed(&mut expected, rel.as_bytes());
            crate::update_len_prefixed(
                &mut expected,
                &std::fs::read(root.join(rel)).expect("source"),
            );
        }
        assert_eq!(actual.finalize(), expected.finalize());
    }
}
