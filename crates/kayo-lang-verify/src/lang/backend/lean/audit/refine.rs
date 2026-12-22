//! `KayoRefineChallenge` verification of a `kayo2lean v2` package.
//!
//! One run: source policy (global `@[simp]`, banned constructs, `import all` scope, `#[proof_only]`
//! relations outside the challenge), `lake comparator [--paranoid]` of `Pkg.Challenge` against
//! `Pkg.Proofs` inside the Lake sandbox, an export policy pass, and the frozen 6-tuple computed
//! from one `leanexport` of the solution. A sidecar premise is proved only when its
//! `thm_e2e_discharged_*` theorem was accepted in this same comparator run.

use super::super::stmt_digest::ExportIndex;
use super::super::v2::{V2Manifest, lint_v2_source, proof_only_mentions};
use super::{
    AuditSummary, BUNDLED_KERNELS, PERMITTED_AXIOMS, build_modules, check_toolchain,
    checked_output, collect_lean_files, declares_module, executable_digest, lake_command,
    lake_comparator, module_targets, proc_err, sandbox_required, toolchain_bin, trusted_prelude,
    validate_lake_comparator_json, verify_prelude_resolution,
};
use crate::lang::cache::FrozenSixTuple;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Error};
use std::path::Path;

/// Trust status of a premise after a comparator run.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum PremiseStatus {
    /// Unproved assumption.
    Assumed,
    /// Discharged by a sidecar theorem accepted in the same comparator run.
    Proved,
}

/// Outcome of [`verify_refine_challenge`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefineVerdict {
    /// Comparator evidence.
    pub summary: AuditSummary,
    /// Frozen 6-tuple recomputed by this run.
    pub six: FrozenSixTuple,
    /// Status of every premise a sidecar targets.
    pub premises: BTreeMap<String, PremiseStatus>,
    /// Number of constants in the statement cone.
    pub stmt_cone_len: usize,
}

fn other(detail: impl Into<String>) -> Error {
    Error::other(detail.into())
}

/// Source policy of every Lean module of package `pkg` in `dir`.
///
/// # Errors
/// Returns the list of violations.
pub fn lint_v2_package(dir: &Path, manifest: &V2Manifest) -> io::Result<()> {
    let pkg = &manifest.package;
    let mut files = Vec::new();
    collect_lean_files(dir, &mut files)?;
    let mut violations = Vec::new();
    let challenge_path = dir.join(pkg).join("Challenge.lean");
    for path in files {
        let rel = path
            .strip_prefix(dir)
            .unwrap_or(&path)
            .to_string_lossy()
            .into_owned();
        let src = fs::read_to_string(&path)?;
        violations.extend(lint_v2_source(&rel, &src));
        let may_import_all =
            rel == format!("{pkg}/Proofs.lean") || rel == format!("{pkg}/Gen.lean");
        for line in src.lines() {
            if let Some(target) = line.trim().strip_prefix("import all ") {
                let own = target.trim() == format!("{pkg}.Impl");
                if !may_import_all || !own {
                    violations.push(format!(
                        "{rel}: `import all {}` is only allowed on the own Impl in Proofs/Gen",
                        target.trim()
                    ));
                }
            }
        }
        if path == challenge_path {
            let leaked = proof_only_mentions(&src, pkg, &manifest.proof_only);
            if !leaked.is_empty() {
                violations.push(format!("{rel} names #[proof_only] relation(s) {leaked:?}"));
            }
        }
    }
    if declares_module(dir, "KayoPrelude")? {
        violations.push("package shadows the trusted KayoPrelude module".to_owned());
    }
    if violations.is_empty() {
        Ok(())
    } else {
        violations.sort();
        violations.dedup();
        Err(other(format!(
            "kayo2lean v2 policy rejected the package:\n  - {}",
            violations.join("\n  - ")
        )))
    }
}

fn export_to_string(dir: &Path, module: &str, roots: &BTreeSet<&String>) -> io::Result<String> {
    let out = lake_command()
        .current_dir(dir)
        .args(["env", "leanexport", module, "--"])
        .args(roots.iter().map(|r| r.as_str()))
        .timeout(std::time::Duration::from_secs(600))
        .run()
        .map_err(proc_err)?;
    if !out.success() {
        return Err(other(format!(
            "leanexport {module} failed ({}): {}",
            out.status,
            out.stderr_lossy()
        )));
    }
    String::from_utf8(out.stdout).map_err(|e| other(format!("non-UTF8 leanexport output: {e}")))
}

fn toolchain_id(dir: &Path) -> io::Result<kayo_cas_core::ContentDigest> {
    let pin = fs::read_to_string(dir.join("lean-toolchain"))?;
    let bin = toolchain_bin()?;
    let mut tools = BTreeMap::new();
    for exe in ["lean", "lake", "leanchecker"]
        .into_iter()
        .chain(BUNDLED_KERNELS.iter().map(|k| k.exe))
    {
        let path = bin.join(exe);
        if path.is_file() {
            tools.insert(exe.to_owned(), executable_digest(&path)?);
        }
    }
    Ok(FrozenSixTuple::toolchain_digest(&pin, &tools))
}

/// Frozen 6-tuple of the solution export `ndjson`.
///
/// # Errors
/// Returns an error for malformed exports or missing roots.
pub fn six_tuple_from_export(
    ndjson: &str,
    manifest: &V2Manifest,
    toolchain_id: kayo_cas_core::ContentDigest,
    comparator_cfg_digest: kayo_cas_core::ContentDigest,
    dep_manifest_digest: kayo_cas_core::ContentDigest,
) -> io::Result<(FrozenSixTuple, BTreeSet<String>)> {
    let index = ExportIndex::parse(ndjson).map_err(|e| other(e.to_string()))?;
    let violations = index
        .package_violations(&format!("{}.", manifest.package))
        .map_err(|e| other(e.to_string()))?;
    if !violations.is_empty() {
        return Err(other(format!(
            "Lean totality/isolation policy rejected package:\n  - {}",
            violations.join("\n  - ")
        )));
    }
    let stmt = index
        .digests(&manifest.theorems, &manifest.subject_roots)
        .map_err(|e| other(e.to_string()))?;
    let leaked: Vec<&String> = stmt
        .stmt_cone
        .iter()
        .filter(|c| manifest.proof_only.contains(c))
        .collect();
    if !leaked.is_empty() {
        return Err(other(format!(
            "#[proof_only] relation(s) {leaked:?} occur in the frozen statement cone"
        )));
    }
    let bound = |roots: &[String]| -> io::Result<kayo_cas_core::ContentDigest> {
        if roots.is_empty() {
            return Ok(stmt.subject_bound_digest);
        }
        index
            .digests(roots, &manifest.subject_roots)
            .map(|d| d.subject_bound_digest)
            .map_err(|e| other(e.to_string()))
    };
    let six = FrozenSixTuple {
        stmt_digest: stmt.stmt_digest,
        subject_bound_impl: bound(&manifest.impl_roots)?,
        subject_bound_spec: bound(&manifest.spec_roots)?,
        toolchain_id,
        comparator_cfg_digest,
        dep_manifest_digest,
    };
    Ok((six, stmt.stmt_cone))
}

fn check_comparator_echo(cfg_path: &Path, manifest: &V2Manifest) -> io::Result<()> {
    let cfg: serde_json::Value =
        serde_json::from_slice(&fs::read(cfg_path)?).map_err(Error::other)?;
    let echo_theorems: Vec<String> = cfg
        .get("theorem_names")
        .and_then(serde_json::Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|v| v.as_str().map(ToOwned::to_owned))
        .collect();
    if echo_theorems != manifest.theorems
        || cfg
            .get("challenge_module")
            .and_then(serde_json::Value::as_str)
            != Some(manifest.challenge_module.as_str())
        || cfg
            .get("solution_module")
            .and_then(serde_json::Value::as_str)
            != Some(manifest.solution_module.as_str())
    {
        return Err(other(
            "comparator.json differs from the frozen kayo-v2.toml manifest",
        ));
    }
    Ok(())
}

fn premise_statuses(manifest: &V2Manifest, accepted: &[String]) -> BTreeMap<String, PremiseStatus> {
    let accepted: BTreeSet<&String> = accepted.iter().collect();
    manifest
        .sidecar_theorems
        .iter()
        .map(|(theorem, premise)| {
            let status = if accepted.contains(theorem) {
                PremiseStatus::Proved
            } else {
                PremiseStatus::Assumed
            };
            (premise.clone(), status)
        })
        .collect()
}

/// Verify the `kayo2lean v2` package in `dir` against its frozen challenge.
///
/// When `expected` is given (proof-only / autoresearch lane), any difference of the recomputed
/// 6-tuple, including statement drift, rejects the run.
///
/// # Errors
/// Returns an error for policy violations, comparator rejection, missing kernels, statement drift,
/// or a 6-tuple mismatch.
pub fn verify_refine_challenge(
    dir: &Path,
    paranoid: bool,
    expected: Option<&FrozenSixTuple>,
) -> io::Result<RefineVerdict> {
    check_toolchain(dir)?;
    let manifest: V2Manifest = toml::from_str(&fs::read_to_string(dir.join("kayo-v2.toml"))?)
        .map_err(|e| other(format!("invalid kayo-v2.toml: {e}")))?;
    lint_v2_package(dir, &manifest)?;
    let mut modules = vec![
        format!("{}.Spec", manifest.package),
        format!("{}.Impl", manifest.package),
        manifest.challenge_module.clone(),
        manifest.solution_module.clone(),
    ];
    modules.dedup();
    build_modules(dir, &modules, &modules, "lake build (kayo2lean v2 package)")?;
    let prelude = trusted_prelude()?;
    verify_prelude_resolution(dir, &prelude)?;

    let cfg_path = dir.join("comparator.json");
    check_comparator_echo(&cfg_path, &manifest)?;
    let parsed = lake_comparator(dir, &cfg_path, paranoid)?;
    let kernels = validate_lake_comparator_json(&parsed, paranoid, &manifest.solution_module)?;
    if parsed.report.config.theorem_names != manifest.theorems
        || parsed.report.config.permitted_axioms != PERMITTED_AXIOMS
    {
        return Err(other(
            "lake comparator echoed different obligations or permitted axioms",
        ));
    }

    let roots: BTreeSet<&String> = manifest
        .theorems
        .iter()
        .chain(&manifest.subject_roots)
        .chain(&manifest.impl_roots)
        .chain(&manifest.spec_roots)
        .collect();
    let export = export_to_string(dir, &manifest.solution_module, &roots)?;
    let lake_manifest = fs::read(dir.join("lake-manifest.json"))?;
    let comparator_cfg_digest = FrozenSixTuple::comparator_digest(
        &manifest.challenge_module,
        &manifest.solution_module,
        &manifest.theorems,
        &PERMITTED_AXIOMS,
        paranoid,
        sandbox_required(),
    );
    let (six, cone) = six_tuple_from_export(
        &export,
        &manifest,
        toolchain_id(dir)?,
        comparator_cfg_digest,
        FrozenSixTuple::dep_manifest_digest(&lake_manifest),
    )?;
    drop(export);
    if let Some(expected) = expected {
        let drift = expected.drift(&six);
        if !drift.is_empty() {
            return Err(other(format!(
                "proof-only lane rejected: frozen 6-tuple drifted in {}",
                drift.join(", ")
            )));
        }
    }
    let premises = premise_statuses(&manifest, &parsed.report.config.theorem_names);
    let summary_line = format!(
        "lake comparator verified {} theorem(s) ({} kernels: {}, sandboxed={})",
        manifest.theorems.len(),
        kernels.len(),
        kernels.join(", "),
        parsed.sandboxed,
    );
    Ok(RefineVerdict {
        summary: AuditSummary {
            judgement: parsed.judgement,
            sandboxed: parsed.sandboxed,
            paranoid,
            axioms: PERMITTED_AXIOMS.iter().map(|s| (*s).to_owned()).collect(),
            kernels,
            modules: modules.len(),
            theorems: manifest.theorems.len(),
            theorem_names: manifest.theorems.clone(),
            summary_line,
        },
        six,
        premises,
        stmt_cone_len: cone.len(),
    })
}

/// Run `lake comparator` on the package without the source policy pass, for adversarial tests
/// that check the comparator itself rejects a submission.
///
/// # Errors
/// Returns the comparator rejection.
pub fn raw_refine_comparator(dir: &Path, paranoid: bool) -> io::Result<Vec<String>> {
    let manifest: V2Manifest = toml::from_str(&fs::read_to_string(dir.join("kayo-v2.toml"))?)
        .map_err(|e| other(format!("invalid kayo-v2.toml: {e}")))?;
    let cfg_path = dir.join("comparator.json");
    let parsed = lake_comparator(dir, &cfg_path, paranoid)?;
    validate_lake_comparator_json(&parsed, paranoid, &manifest.solution_module)
}

/// `lake build` of the named modules of a v2 package.
///
/// # Errors
/// Returns build failures.
pub fn build_v2_modules(dir: &Path, modules: &[String]) -> io::Result<String> {
    let out = lake_command()
        .current_dir(dir)
        .arg("build")
        .args(module_targets(modules))
        .timeout(std::time::Duration::from_secs(600))
        .run()
        .map_err(proc_err)?;
    checked_output(&out, "lake build (kayo2lean v2 modules)")
}

#[cfg(test)]
mod tests {
    use super::super::super::v2::tests::toy;
    use super::super::super::v2::{V2Decl, V2Options, bitvec_width_cast, write_v2_package};
    use super::*;
    use crate::lang::ast::ConstNatExpr;
    use std::time::Instant;

    const SIM_R: &str = "namespace Toy\n\ndef simR (a b : Nat) : Prop := a = b\n\nend Toy\n\n";

    const REFINES_PROOF: &str = "by
  apply KayoPrelude.Refines.absorbUB
  refine ⟨⟨?_, ?_, ?_⟩, ⟨{
    Idx := Unit
    ord := fun _ _ => False
    wf := ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩
    R := fun _ a b => Toy.simR a b
    Rc := fun q _ _ => nomatch q
    init_sim := ?_
    step_sim := ?_
    ends_sim := ?_
    after_call_sim := ?_ }⟩⟩
  · intro _ _
    exact ⟨Toy.implInit, rfl⟩
  · intro s _
    exact Or.inl ⟨[Ev.tick], Toy.implStep s, rfl, rfl⟩
  · intro _ _ q
    exact nomatch q
  · intro _ s1 h
    exact ⟨(), s1, h.trans rfl, rfl⟩
  · intro _ s1 es s1' s2 hR hs
    have hR' : s1 = s2 := hR
    subst hR'
    exact Or.inl ⟨(), s1', .single hs, rfl⟩
  · intro _ s1 es k s1' s2 hR ht
    have hR' : s1 = s2 := hR
    subst hR'
    cases ht with
    | ret h => exact ⟨s1, .ofTerm (.ret h), fun _ hk => by cases hk⟩
    | abort h => exact h.elim
    | call _ =>
      rename_i q
      exact nomatch q
  · intro q
    exact nomatch q";

    const SUCC_POS_PROOF: &str = "by\n  intro n\n  show 0 < n + 1\n  omega";

    const SIDECAR: &str = "module\n\npublic import Toy.Spec\n\nset_option autoImplicit false\n\nnamespace Toy.Challenge\n\npublic theorem thm_e2e_discharged_arith_fast : Toy.Laws.arith.law_fast := PROOF\n\nend Toy.Challenge\n";

    fn lake_lock() -> fs::File {
        let path = std::env::temp_dir().join("kayo-v2-run/lake.lock");
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("lake lock dir");
        }
        let file = fs::OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .open(&path)
            .expect("open lake lock");
        file.lock().expect("lock lake lock");
        file
    }

    fn write(dir: &Path, rel: &str, contents: &str) {
        let path = dir.join(rel);
        fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        fs::write(path, contents).expect("write");
    }

    fn edit(dir: &Path, rel: &str, from: &str, to: &str) -> String {
        let path = dir.join(rel);
        let old = fs::read_to_string(&path).expect("read");
        assert!(old.contains(from), "{rel} lacks {from:?}");
        fs::write(&path, old.replacen(from, to, 1)).expect("write");
        old
    }

    fn timed<T>(label: &str, f: impl FnOnce() -> T) -> T {
        let start = Instant::now();
        let out = f();
        eprintln!("[kayo2lean v2 live] {label}: {:.2?}", start.elapsed());
        out
    }

    fn live_package(dir: &Path) {
        let mut pkg = toy();
        let n = ConstNatExpr::var("N".to_owned());
        let one = ConstNatExpr::lit(1).expect("lit");
        let cast = bitvec_width_cast(
            "x",
            "(1 + N)",
            &one.add(&n).expect("sum"),
            &n.add(&one).expect("sum"),
        )
        .expect("Presburger-equal widths");
        pkg.spec.push(V2Decl {
            name: "widen".to_owned(),
            source: format!(
                "def widen {{N : Nat}} (x : BitVec (1 + N)) : BitVec (N + 1) := {cast}\n"
            ),
        });
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let opts = V2Options {
            prelude_dir: root.join("lean/kayo-prelude"),
            plausible_dir: Some(root.join("lean/kayo-plausible")),
        };
        write_v2_package(&pkg, &opts, dir).expect("write v2 package");
        write(
            dir,
            "Toy/Sidecar/Proofs/Fast.lean",
            &SIDECAR.replace("PROOF", "True.intro"),
        );
        edit(
            dir,
            "Toy/Proofs.lean",
            "namespace Toy.Challenge\n",
            &format!("{SIM_R}namespace Toy.Challenge\n"),
        );
        edit(
            dir,
            "Toy/Proofs.lean",
            ":= by\n  sorry",
            &format!(":= {REFINES_PROOF}"),
        );
        edit(
            dir,
            "Toy/Proofs.lean",
            ":= by\n  sorry",
            &format!(":= {SUCC_POS_PROOF}"),
        );
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "one end-to-end scenario: live package, six-kernel judgement, and frozen-statement drift checks"
    )]
    fn v2_refinement_is_judged_by_six_sandboxed_kernels_and_freezes_its_statement() {
        let _lock = lake_lock();
        let tmp = tempfile::tempdir().expect("tempdir");
        let dir = tmp.path();
        live_package(dir);

        let verdict = timed("valid proof, paranoid comparator + 6-tuple", || {
            verify_refine_challenge(dir, true, None)
        })
        .expect("valid v2 refinement accepted");
        assert_eq!(verdict.summary.judgement, "accepted");
        assert!(
            verdict.summary.sandboxed,
            "comparator ran outside the sandbox"
        );
        assert_eq!(
            verdict.summary.kernels.len(),
            6,
            "{:?}",
            verdict.summary.kernels
        );
        for kernel in super::super::PARANOID_CHECKERS {
            assert!(
                verdict.summary.kernels.iter().any(|k| k == kernel),
                "missing {kernel}"
            );
        }
        assert_eq!(
            verdict.premises.get("arith.fast"),
            Some(&PremiseStatus::Proved)
        );
        assert!(verdict.stmt_cone_len > 0);
        eprintln!("[kayo2lean v2 live] {}", verdict.summary.summary_line);
        let frozen = verdict.six;

        edit(
            dir,
            "Toy/Proofs.lean",
            SUCC_POS_PROOF,
            "by\n  intro n\n  exact Nat.succ_pos n",
        );
        let proof_only = timed("proof-only edit, proof-only lane", || {
            verify_refine_challenge(dir, true, Some(&frozen))
        })
        .expect("proof edit keeps the frozen 6-tuple");
        assert_eq!(proof_only.six, frozen);

        let impl_src = edit(
            dir,
            "Toy/Impl.lean",
            "def implStep (n : Nat) : Nat := n + 1",
            "def implStep (n : Nat) : Nat := n.succ",
        );
        let drift = timed("hidden Subject edit, proof-only lane", || {
            verify_refine_challenge(dir, true, Some(&frozen))
        })
        .expect_err("hidden Subject edit must not pass the proof-only lane")
        .to_string();
        assert!(drift.contains("drifted in subject_bound_impl"), "{drift}");
        assert!(
            !drift.contains("stmt_digest"),
            "hidden Subject edit moved the statement: {drift}"
        );
        fs::write(dir.join("Toy/Impl.lean"), impl_src).expect("restore Impl");

        let proofs_src = edit(
            dir,
            "Toy/Proofs.lean",
            "public theorem law_arith_succ_pos : Toy.Laws.arith.law_succ_pos :=",
            "public theorem law_arith_succ_pos : ∀ n : Nat, 0 < n + 1 :=",
        );
        let stmt = timed("statement drift, paranoid comparator", || {
            verify_refine_challenge(dir, true, None)
        })
        .expect_err("statement drift must be rejected")
        .to_string();
        assert!(
            stmt.contains("statement do not match: 'Toy.Challenge.law_arith_succ_pos'"),
            "statement drift rejected for another reason: {stmt}"
        );
        fs::write(dir.join("Toy/Proofs.lean"), proofs_src).expect("restore Proofs");

        write(
            dir,
            "Toy/Sidecar/Proofs/Fast.lean",
            &SIDECAR.replace(
                "PROOF",
                "by\n  have : 2 + 2 = 4 := by native_decide\n  exact True.intro",
            ),
        );
        let policy = verify_refine_challenge(dir, true, None)
            .expect_err("native_decide must be rejected by policy")
            .to_string();
        assert!(policy.contains("native_decide"), "{policy}");
        let raw = timed("native_decide, raw paranoid comparator", || {
            raw_refine_comparator(dir, true)
        })
        .expect_err("the comparator itself must reject native_decide")
        .to_string();
        assert!(
            raw.contains("Illegal axiom detected") && raw.contains("native_decide"),
            "native_decide rejected for another reason: {raw}"
        );
        write(
            dir,
            "Toy/Sidecar/Proofs/Fast.lean",
            &SIDECAR.replace("PROOF", "True.intro"),
        );

        timed("Toy.Gen build", || {
            build_v2_modules(dir, &["Toy.Gen".to_owned()])
        })
        .expect("KayoPlausible generators build");
    }
}
