#![forbid(unsafe_code)]
//! Fixed WIT contract (`kayo:step-driver@0.1.0`) for WebAssembly Component step drivers.

/// Embedded WIT source defining the `kayo:step-driver@0.1.0` contract.
pub const KAYO_STEP_DRIVER_WIT: &str = include_str!("../wit/kayo-step-driver.wit");

/// Canonical WIT package identifier for Kayo step-driver components.
pub const STEP_DRIVER_PACKAGE: &str = "kayo:step-driver@0.1.0";

/// Exported WIT interface local name inside [`STEP_DRIVER_PACKAGE`].
pub const STEP_DRIVER_INTERFACE_NAME: &str = "driver";

/// Fully-qualified WIT interface identifier exported by step-driver components.
pub const STEP_DRIVER_INTERFACE: &str = "kayo:step-driver/driver@0.1.0";

/// WIT world name exported by step-driver components.
pub const STEP_DRIVER_WORLD: &str = "step-driver";

/// WIT function name returning the canonical executable machine digest.
pub const STEP_DRIVER_FN_EXEC_DIGEST: &str = "exec-digest";

/// WIT function name returning the JSON schema metadata for the driven machine.
pub const STEP_DRIVER_FN_DESCRIBE: &str = "describe";

/// WIT function name initializing the machine state and tapes from JSON.
pub const STEP_DRIVER_FN_INIT: &str = "init";

/// WIT function name executing a single automatic or input step.
pub const STEP_DRIVER_FN_STEP: &str = "step";

/// WIT function name running automatic rules until quiescent or step budget reached.
pub const STEP_DRIVER_FN_RESUME: &str = "resume";

/// All exported WIT function names of [`STEP_DRIVER_INTERFACE`].
pub const STEP_DRIVER_FUNCTIONS: &[&str] = &[
    STEP_DRIVER_FN_EXEC_DIGEST,
    STEP_DRIVER_FN_DESCRIBE,
    STEP_DRIVER_FN_INIT,
    STEP_DRIVER_FN_STEP,
    STEP_DRIVER_FN_RESUME,
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn step_driver_wit_declares_expected_package_and_symbols() {
        assert!(
            KAYO_STEP_DRIVER_WIT.contains(&format!("package {STEP_DRIVER_PACKAGE};")),
            "WIT contract must declare package `{STEP_DRIVER_PACKAGE}`"
        );
        assert!(
            KAYO_STEP_DRIVER_WIT.contains(&format!("interface {STEP_DRIVER_INTERFACE_NAME}")),
            "WIT contract must declare interface `{STEP_DRIVER_INTERFACE_NAME}`"
        );
        assert!(
            KAYO_STEP_DRIVER_WIT.contains(&format!("world {STEP_DRIVER_WORLD}")),
            "WIT contract must declare world `{STEP_DRIVER_WORLD}`"
        );
        for func_name in STEP_DRIVER_FUNCTIONS {
            assert!(
                KAYO_STEP_DRIVER_WIT.contains(&format!("{func_name}: func(")),
                "WIT contract must declare function `{func_name}`"
            );
        }
    }

    #[cfg(feature = "wit-validate")]
    #[test]
    fn step_driver_wit_validates_with_wit_parser() {
        crate::validate_wit_document(KAYO_STEP_DRIVER_WIT)
            .expect("kayo-step-driver.wit must validate with wit-parser");

        let mut resolve = wit_parser::Resolve::new();
        let group = wit_parser::UnresolvedPackageGroup::parse(
            "kayo-step-driver.wit",
            KAYO_STEP_DRIVER_WIT,
        )
        .expect("parse kayo-step-driver.wit");
        let pkg_id = resolve
            .push_group(group)
            .expect("resolve kayo-step-driver.wit");
        let pkg = &resolve.packages[pkg_id];
        assert_eq!(pkg.name.to_string(), STEP_DRIVER_PACKAGE);

        let iface_id = *pkg
            .interfaces
            .get(STEP_DRIVER_INTERFACE_NAME)
            .expect("package must define `driver` interface");
        let iface = &resolve.interfaces[iface_id];
        assert_eq!(iface.functions.len(), STEP_DRIVER_FUNCTIONS.len());
        for func_name in STEP_DRIVER_FUNCTIONS {
            assert!(
                iface.functions.contains_key(*func_name),
                "interface `{STEP_DRIVER_INTERFACE_NAME}` must declare function `{func_name}`"
            );
        }

        let world_id = *pkg
            .worlds
            .get(STEP_DRIVER_WORLD)
            .expect("package must define `step-driver` world");
        let world = &resolve.worlds[world_id];
        assert!(
            world
                .exports
                .contains_key(&wit_parser::WorldKey::Interface(iface_id)),
            "world `{STEP_DRIVER_WORLD}` must export interface `{STEP_DRIVER_INTERFACE_NAME}`"
        );
    }
}
