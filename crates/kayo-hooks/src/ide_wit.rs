#![forbid(unsafe_code)]
//! Fixed WIT contract (`kayo:ide-provider@0.1.0`) for WebAssembly Component IDE providers.

/// Embedded WIT source defining the `kayo:ide-provider@0.1.0` contract.
pub const IDE_PROVIDER_WIT: &str = include_str!("../wit/kayo-ide-provider.wit");

/// Canonical WIT package identifier for Kayo IDE provider components.
pub const IDE_PROVIDER_PACKAGE: &str = "kayo:ide-provider@0.1.0";

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ide_provider_wit_declares_expected_package() {
        assert!(
            IDE_PROVIDER_WIT.contains(&format!("package {IDE_PROVIDER_PACKAGE};")),
            "WIT contract must declare package `{IDE_PROVIDER_PACKAGE}`"
        );
    }

    #[cfg(feature = "wit-validate")]
    #[test]
    fn ide_provider_wit_validates_with_wit_parser() {
        crate::validate_wit_document(IDE_PROVIDER_WIT)
            .expect("kayo-ide-provider.wit must validate with wit-parser");

        let mut resolve = wit_parser::Resolve::new();
        let group = wit_parser::UnresolvedPackageGroup::parse(
            "kayo-ide-provider.wit",
            IDE_PROVIDER_WIT,
        )
        .expect("parse kayo-ide-provider.wit");
        let pkg_id = resolve
            .push_group(group)
            .expect("resolve kayo-ide-provider.wit");
        let pkg = &resolve.packages[pkg_id];
        assert_eq!(pkg.name.to_string(), IDE_PROVIDER_PACKAGE);

        let iface_id = *pkg
            .interfaces
            .get("provider")
            .expect("package must define `provider` interface");
        let iface = &resolve.interfaces[iface_id];
        for func_name in ["analyze", "hover-at", "eval-query"] {
            assert!(
                iface.functions.contains_key(func_name),
                "interface `provider` must declare function `{func_name}`"
            );
        }

        let world_id = *pkg
            .worlds
            .get("ide-provider")
            .expect("package must define `ide-provider` world");
        let world = &resolve.worlds[world_id];
        assert!(
            world.exports.contains_key(&wit_parser::WorldKey::Interface(iface_id)),
            "world `ide-provider` must export interface `provider`"
        );
    }
}
