#![forbid(unsafe_code)]
//! Integration tests verifying `kayo-storage` CAS crash-refinement specs under `crash_dst`.

use std::path::{Path, PathBuf};

use kayo_lang_eval::core_eval::{
    CrashCoverageMode, CrashDiagnosis, CrashRefinementConfig, CrashStatus, check_crash_refinement,
};
use kayo_lang_eval::lang::load_and_elaborate;

fn storage_spec_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kayo-storage/spec")
}

#[test]
fn cas_durable_pin_and_gc_sweep_pass_crash_refinement() {
    let entry = storage_spec_dir().join("cas_store.kayo");
    let (_program, core) = load_and_elaborate(&entry).expect("elaborate cas_store.kayo");
    let config = CrashRefinementConfig::default();

    for refinement in ["CasDurablePinRefinesCas", "CasGcSweepOrderRefinesCas"] {
        let report = check_crash_refinement(&core, refinement, &config);
        assert_eq!(
            report.status,
            CrashStatus::Passed,
            "expected {refinement} to pass crash refinement: {report:#?}"
        );
        assert_eq!(
            report.coverage,
            CrashCoverageMode::Exhaustive,
            "expected exhaustive coverage for {refinement}: {report:#?}"
        );
        assert!(
            report.images_checked > 0,
            "expected checked crash images for {refinement}: {report:#?}"
        );
        assert!(
            report.depth2_images > 0,
            "expected depth-2 crash images for {refinement}: {report:#?}"
        );
        assert!(
            report.failures.is_empty(),
            "expected zero failures for {refinement}: {report:#?}"
        );
    }
}

#[test]
fn cas_buggy_pin_no_sync_fails_with_missing_barrier() {
    let entry = storage_spec_dir().join("cas_store_buggy.kayo");
    let (_program, core) = load_and_elaborate(&entry).expect("elaborate cas_store_buggy.kayo");
    let config = CrashRefinementConfig::default();

    let report = check_crash_refinement(&core, "CasBuggyPinNoSyncRefinesCas", &config);
    assert_eq!(
        report.status,
        CrashStatus::Failed,
        "expected CasBuggyPinNoSyncRefinesCas to fail crash refinement: {report:#?}"
    );
    assert!(
        !report.failures.is_empty(),
        "expected concrete crash failure for CasBuggyPinNoSyncRefinesCas: {report:#?}"
    );

    for failure in &report.failures {
        match &failure.diagnosis {
            CrashDiagnosis::MissingBarrier {
                sites,
                verified_images,
            } => {
                assert!(
                    *verified_images > 0,
                    "expected positive verified_images on barrier repair: {failure:#?}"
                );
                assert!(
                    sites.iter().any(|site| {
                        site.machine == "CasBuggyPinNoSync"
                            && site.before_rule == "pin"
                            && site.after_rule.as_deref() == Some("register_root")
                            && site.barrier_tape == "disk"
                            && site.barrier_rule == "sync_all"
                    }),
                    "expected MissingBarrier between pin and register_root on disk.sync_all, got: {sites:#?}"
                );
            }
            other => panic!("expected MissingBarrier diagnosis, got: {other:#?}"),
        }
    }
}
