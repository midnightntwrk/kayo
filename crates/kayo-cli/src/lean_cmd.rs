//! Pinned Lean builds and proof auditing.

use crate::{CliError, cache_adapter::CasArtifactCache, compile_project_or_path};
use kayo_dsl::lang::backend::lean::{LeanBackend, MetaConfig, MetaKind, TOOLCHAIN, emit_meta};
use kayo_dsl::lang::cache::{
    ArtifactCache, CacheArtifactKind, CacheKey, ToolchainId, update_len_prefixed,
};
use kayo_kore::ContentDigest;
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    fs,
    io::Write as _,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::Instant,
};

const LEAN_RECEIPT_NAMESPACE: &str = "lean-freeze-receipt";
const LEAN_RECEIPT_SCHEMA: u16 = 1;
const DOMAIN_LEAN_RECEIPT: &[u8] = b"kayo-cli:v1:lean-freeze-receipt\0";

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct LeanFreezeReceipt {
    freeze_sha: ContentDigest,
    module_hashes: BTreeMap<String, ContentDigest>,
    audit_script_sha: ContentDigest,
    verified_ok: bool,
}

fn compute_lean_receipt_inputs(
    dir: &Path,
    freeze_path: &Path,
    modules: &[String],
) -> Result<(ContentDigest, LeanFreezeReceipt, usize), CliError> {
    let freeze = fs::read_to_string(freeze_path)?;
    let freeze_sha = ContentDigest::from_bytes(*blake3::hash(freeze.as_bytes()).as_bytes());
    let audit_script_sha = ContentDigest::from_bytes(*blake3::hash(include_bytes!("Audit.lean")).as_bytes());
    let toolchain_bytes = fs::read(dir.join("lean-toolchain")).unwrap_or_default();
    let lakefile_bytes = fs::read(dir.join("lakefile.lean")).unwrap_or_default();

    let mut module_hashes = BTreeMap::new();
    for module in modules {
        let rel_path = format!("{}.lean", module.replace('.', "/"));
        let bytes = fs::read(dir.join(&rel_path))?;
        let digest = ContentDigest::from_bytes(*blake3::hash(&bytes).as_bytes());
        module_hashes.insert(module.clone(), digest);
    }

    let mut hasher = blake3::Hasher::new();
    hasher.update(DOMAIN_LEAN_RECEIPT);
    hasher.update(freeze_sha.as_bytes());
    hasher.update(audit_script_sha.as_bytes());
    update_len_prefixed(&mut hasher, &toolchain_bytes);
    update_len_prefixed(&mut hasher, &lakefile_bytes);
    let mod_count = u64::try_from(module_hashes.len()).unwrap_or(u64::MAX);
    hasher.update(&mod_count.to_le_bytes());
    for (name, digest) in &module_hashes {
        update_len_prefixed(&mut hasher, name.as_bytes());
        hasher.update(digest.as_bytes());
    }
    let payload_digest = ContentDigest::from_bytes(*hasher.finalize().as_bytes());
    Ok((
        payload_digest,
        LeanFreezeReceipt {
            freeze_sha,
            module_hashes,
            audit_script_sha,
            verified_ok: true,
        },
        freeze.lines().skip(3).count(),
    ))
}

fn try_lean_receipt_hit(
    cache: &dyn ArtifactCache,
    toolchain: &ToolchainId,
    payload_digest: ContentDigest,
    expected: &LeanFreezeReceipt,
) -> bool {
    let key = CacheKey::new(
        LEAN_RECEIPT_NAMESPACE,
        LEAN_RECEIPT_SCHEMA,
        toolchain.clone(),
        payload_digest,
    );
    let Ok(Some(blob_digest)) = cache.get_ref(LEAN_RECEIPT_NAMESPACE, &key) else {
        return false;
    };
    let Ok(Some(blob)) = cache.get_blob(&blob_digest) else {
        return false;
    };
    if blob.kind != CacheArtifactKind::LeanReceipt || blob.schema != LEAN_RECEIPT_SCHEMA {
        return false;
    }
    serde_json::from_slice::<LeanFreezeReceipt>(&blob.payload)
        .is_ok_and(|stored| stored.verified_ok && stored == *expected)
}

fn store_lean_receipt(
    cache: &dyn ArtifactCache,
    toolchain: &ToolchainId,
    payload_digest: ContentDigest,
    receipt: &LeanFreezeReceipt,
) {
    let Ok(payload) = serde_json::to_vec(receipt) else {
        return;
    };
    let key = CacheKey::new(
        LEAN_RECEIPT_NAMESPACE,
        LEAN_RECEIPT_SCHEMA,
        toolchain.clone(),
        payload_digest,
    );
    if let Ok(lease) = cache.acquire_lease(LEAN_RECEIPT_NAMESPACE)
        && let Ok(digest) =
            cache.put_blob(CacheArtifactKind::LeanReceipt, LEAN_RECEIPT_SCHEMA, &[], &payload)
    {
        let _ = cache.put_ref(LEAN_RECEIPT_NAMESPACE, &key, digest);
        drop(lease);
    }
}

/// Machine property and proof package options.
#[derive(Debug, clap::Args)]
pub struct MetaArgs {
    /// Source file or kayo.toml project.
    file: PathBuf,
    /// Sealed machine or compose name.
    #[arg(long)]
    machine: String,
    /// One of determinism, invariant, confluence, noninterference.
    #[arg(long, value_parser = parse_kind)]
    kind: MetaKind,
    /// Pinned Lake package directory.
    #[arg(long)]
    out: PathBuf,
    /// Comma-separated public tapes.
    #[arg(long, value_delimiter = ',')]
    public: Vec<String>,
    /// Optional complement of the public tapes.
    #[arg(long, value_delimiter = ',')]
    secret: Vec<String>,
    /// Public Bool tape authorizing disclosure.
    #[arg(long)]
    disclosure: Option<String>,
    /// Kayo predicate over tape names. Defaults to a conserved sum from a step law.
    #[arg(long)]
    invariant: Option<String>,
    /// Kayo predicate for final states.
    #[arg(long = "final")]
    final_predicate: Option<String>,
    /// Check the generated module with Lean.
    #[arg(long)]
    build: bool,
    /// Build and check transitive axioms.
    #[arg(long)]
    audit: bool,
}

fn parse_kind(s: &str) -> Result<MetaKind, String> {
    match s {
        "determinism" => Ok(MetaKind::Determinism),
        "invariant" => Ok(MetaKind::InvariantProgress),
        "confluence" => Ok(MetaKind::Confluence),
        "noninterference" => Ok(MetaKind::NonInterference),
        _ => Err("expected determinism, invariant, confluence or noninterference".to_owned()),
    }
}

fn meta(args: &MetaArgs) -> Result<bool, CliError> {
    let core = compile_project_or_path(&args.file)?.core;
    let cfg = MetaConfig {
        public_tapes: args.public.clone(),
        secret_tapes: args.secret.clone(),
        disclosure: args.disclosure.clone(),
        invariant: args.invariant.clone(),
        final_predicate: args.final_predicate.clone(),
    };
    let proof = emit_meta(&core, &args.machine, args.kind, &cfg)?;
    let prelude = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/kayo-prelude");
    LeanBackend::write_modular_project(&core, &args.out, &prelude)?;
    let path = args
        .out
        .join(format!("{}Meta{:?}.lean", args.machine, args.kind));
    fs::write(&path, proof)?;
    println!("Wrote {}", path.display());
    if args.audit {
        run(&LeanCommand::Audit {
            dir: args.out.clone(),
        })
    } else if args.build {
        run(&LeanCommand::Build {
            dir: args.out.clone(),
            heartbeats: false,
        })
    } else {
        Ok(true)
    }
}

/// Operations on a generated Lake package.
#[derive(Debug, clap::Subcommand)]
pub enum LeanCommand {
    /// Generate and optionally audit a machine certification project.
    Certify(crate::certify_cmd::CertifyArgs),
    /// Generate a determinism, invariant, confluence or noninterference proof or counterexample.
    Meta(Box<MetaArgs>),
    /// Emit typed statements and executable `KayoPlausible` checks for unresolved laws.
    Obligations {
        /// Source file or kayo.toml project.
        file: PathBuf,
        /// Directory to create or update.
        #[arg(long)]
        out: PathBuf,
    },
    /// Generate a Lake package, preserving unchanged files.
    Emit {
        /// Source file or kayo.toml project.
        file: PathBuf,
        /// Directory to create or update.
        #[arg(long)]
        out: PathBuf,
    },
    /// Build the project with its pinned toolchain.
    Build {
        /// Lake project directory.
        dir: PathBuf,
        /// Report Lean heartbeats for generated modules.
        #[arg(long)]
        heartbeats: bool,
    },
    /// Check every project declaration and scan sources for forbidden tokens.
    #[command(long_flag = "audit-axioms")]
    Audit {
        /// Lake project directory.
        dir: PathBuf,
    },
    /// Record theorem statements and their definition dependencies.
    #[command(long_flag = "freeze-record")]
    FreezeRecord {
        /// Lake project directory.
        dir: PathBuf,
        /// Fingerprint file to write.
        #[arg(long)]
        out: PathBuf,
    },
    /// Verify theorem statements and their definition dependencies.
    #[command(long_flag = "freeze-check")]
    FreezeCheck {
        /// Lake project directory.
        dir: PathBuf,
        /// Previously recorded fingerprint file.
        #[arg(long)]
        freeze: PathBuf,
    },
}

fn collect_modules(dir: &Path, prefix: &str, out: &mut Vec<String>) -> Result<(), CliError> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let name = entry.file_name();
        let name = name.to_string_lossy();
        if name == ".lake" || name == "lakefile.lean" {
            continue;
        }
        if entry.file_type()?.is_dir() {
            collect_modules(&path, &format!("{prefix}{name}."), out)?;
        } else if let Some(stem) = name.strip_suffix(".lean") {
            let module = format!("{prefix}{stem}");
            if module.split('.').any(|s| {
                s.is_empty()
                    || !s
                        .chars()
                        .all(|c| c.is_alphanumeric() || matches!(c, '_' | '\''))
            }) {
                return Err(CliError::InvalidArgument(format!(
                    "unsupported Lean module path {}",
                    path.display()
                )));
            }
            out.push(module);
        }
    }
    Ok(())
}

fn audit(dir: &Path, cmd: &LeanCommand, modules: &[String]) -> Result<bool, CliError> {
    let mut audit = Command::new("lake");
    audit
        .current_dir(dir)
        .args(["env", "lean", "--stdin"])
        .stdin(Stdio::piped())
        .env("KAYO_AUDIT_MODULES", modules.join(","))
        .env_remove("KAYO_FREEZE_FILE")
        .env_remove("KAYO_FREEZE_MODE");
    match cmd {
        LeanCommand::FreezeRecord { out, .. } => {
            audit
                .env("KAYO_FREEZE_MODE", "record")
                .env("KAYO_FREEZE_FILE", std::path::absolute(out)?);
        }
        LeanCommand::FreezeCheck { freeze, .. } => {
            audit.env("KAYO_FREEZE_FILE", std::path::absolute(freeze)?);
        }
        _ => {}
    }
    let mut child = audit.spawn()?;
    let mut input = child
        .stdin
        .take()
        .ok_or_else(|| CliError::InvalidArgument("missing Lean input pipe".to_owned()))?;
    for module in modules {
        writeln!(input, "import «{}»", module.replace('.', "».«"))?;
    }
    input.write_all(include_bytes!("Audit.lean"))?;
    drop(input);
    Ok(child.wait()?.success())
}

pub(super) fn run(cmd: &LeanCommand) -> Result<bool, CliError> {
    let dir = match cmd {
        LeanCommand::Certify(args) => return crate::certify_cmd::run(args),
        LeanCommand::Meta(args) => return meta(args),
        LeanCommand::Obligations { file, out } => {
            let core = kayo_dsl::lang::elaborate_project_or_path(file)?;
            let report = kayo_dsl::lang::prove::prove_core_laws_with_z3(&core)?;
            kayo_dsl::lang::backend::lean::obligations::write(&core, &report, out)?;
            println!("Wrote {} pending law(s) in {}", report.unknown, out.display());
            return Ok(true);
        }
        LeanCommand::Emit { file, out } => {
            let prelude = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/kayo-prelude");
            let core = compile_project_or_path(file)?.core;
            let count = LeanBackend::write_modular_project(&core, out, &prelude)?;
            println!("Wrote {count} changed files in {}", out.display());
            return Ok(true);
        }
        LeanCommand::Build { dir, .. }
        | LeanCommand::Audit { dir }
        | LeanCommand::FreezeRecord { dir, .. }
        | LeanCommand::FreezeCheck { dir, .. } => dir,
    };
    if fs::read_to_string(dir.join("lean-toolchain"))?.trim() != TOOLCHAIN {
        return Err(CliError::InvalidArgument(format!("expected {TOOLCHAIN}")));
    }
    let mut modules = vec![];
    collect_modules(dir, "", &mut modules)?;
    modules.sort();

    // `CA-33`: Skip re-checking Lean proofs when every module, `freeze.txt`, `Audit.lean`, and
    // Lean toolchain version match a previously kernel-verified `LeanFreezeReceipt` in CAS.
    let receipt_ctx = if let LeanCommand::FreezeCheck { freeze, .. } = cmd {
        let cas_dir = dir.join(".lake/kayo-cas");
        match (
            CasArtifactCache::open(&cas_dir),
            compute_lean_receipt_inputs(dir, freeze, &modules),
        ) {
            (Ok(cache), Ok((payload_digest, expected_receipt, theorem_count))) => {
                let tc = ToolchainId::detect_external_tools();
                if try_lean_receipt_hit(&cache, &tc, payload_digest, &expected_receipt) {
                    println!(
                        "Verified cached Lean freeze receipt ({} modules, key={})",
                        modules.len(),
                        &payload_digest.to_string()[..12]
                    );
                    println!("Verified {theorem_count} theorems against {}", freeze.display());
                    return Ok(true);
                }
                Some((cache, tc, payload_digest, expected_receipt))
            }
            _ => None,
        }
    } else {
        None
    };

    let start = Instant::now();
    let mut build = Command::new("lake");
    build
        .current_dir(dir)
        .arg("-R")
        .arg(format!("-Ksources={}", modules.join(",")));
    if matches!(
        cmd,
        LeanCommand::Build {
            heartbeats: true,
            ..
        }
    ) {
        build.arg("-Kheartbeats=true").env("KAYO_HEARTBEATS", "1");
    }
    let ok = build.arg("build").status()?.success();
    println!("Lake build took {:.3}s", start.elapsed().as_secs_f64());
    if !ok || matches!(cmd, LeanCommand::Build { .. }) {
        return Ok(ok);
    }
    let audited = audit(dir, cmd, &modules)?;
    if audited
        && let Some((cache, tc, payload_digest, receipt)) = receipt_ctx
    {
        store_lean_receipt(&cache, &tc, payload_digest, &receipt);
    }
    Ok(audited)
}

#[cfg(test)]
mod tests {
    use super::*;
    use kayo_dsl::lang::cache::MemoryCache;
    use tempfile::tempdir;

    #[test]
    fn lean_freeze_receipt_skips_unchanged_and_invalidates_on_module_or_toolchain_edit() {
        let dir = tempdir().expect("tempdir");
        fs::write(dir.path().join("lean-toolchain"), format!("{TOOLCHAIN}\n")).expect("tc");
        fs::write(dir.path().join("lakefile.lean"), "package demo\n").expect("lakefile");
        fs::create_dir_all(dir.path().join("Spec")).expect("mkdir");
        fs::write(dir.path().join("Spec/Ast.lean"), "def x := 1\n").expect("ast");
        let freeze = dir.path().join("freeze.txt");
        fs::write(&freeze, "kayo-freeze/v3\nthm|abc|def\n").expect("freeze");

        let modules = vec!["Spec.Ast".to_owned()];
        let (digest1, receipt1, _) =
            compute_lean_receipt_inputs(dir.path(), &freeze, &modules).expect("inputs");
        let cache = MemoryCache::new();
        let tc1 = ToolchainId::dev().with_lean_version("Lean 4.37.0");

        assert!(!try_lean_receipt_hit(&cache, &tc1, digest1, &receipt1));
        store_lean_receipt(&cache, &tc1, digest1, &receipt1);
        assert!(try_lean_receipt_hit(&cache, &tc1, digest1, &receipt1));

        // Lean toolchain change must miss.
        let tc2 = ToolchainId::dev().with_lean_version("Lean 4.38.0");
        assert!(!try_lean_receipt_hit(&cache, &tc2, digest1, &receipt1));

        // 1-byte edit to any Lean module must miss.
        fs::write(dir.path().join("Spec/Ast.lean"), "def x := 2\n").expect("edit ast");
        let (digest2, receipt2, _) =
            compute_lean_receipt_inputs(dir.path(), &freeze, &modules).expect("inputs2");
        assert_ne!(digest1, digest2);
        assert!(!try_lean_receipt_hit(&cache, &tc1, digest2, &receipt2));
    }
}
