//! Bundle schema version, compile-time build fingerprint, and `manifest.json` metadata.

use std::fs::{self, File};
use std::io::Read;
use std::path::Path;
use std::sync::OnceLock;

use blake3::Hasher;
use kayo_hooks::HookId;
use kayo_kore::ContentDigest;
use serde::{Deserialize, Serialize};

use crate::{BundleError, codec};

/// Current binary bundle schema version.
pub const BUNDLE_SCHEMA_VERSION: u32 = 1;

/// Canonical filename for the human-inspectable bundle manifest.
pub const MANIFEST_FILE_NAME: &str = "manifest.json";

/// Canonical filename for the compressed hot-path IR payload.
pub const PAYLOAD_FILE_NAME: &str = "bundle.ir.zst";

/// Canonical filename for the optional lazy cold provenance table.
pub const PROVENANCE_FILE_NAME: &str = "provenance.prov.zst";

/// Canonical filename for optional standard textual KORE output.
pub const STANDARD_KORE_FILE_NAME: &str = "definition.kore";

const BUILD_FINGERPRINT_DOMAIN: &[u8] = b"kayo-bundle:v2:build-fingerprint";

static CURRENT_COMPILER_EXE_DIGEST: OnceLock<Option<String>> = OnceLock::new();

/// Compile-time toolchain and compiler binary fingerprint embedded in bundle manifests.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct BuildFingerprint {
    /// Workspace package version.
    pub version: String,
    /// Schema version of serialized bundle payloads.
    pub schema_version: u32,
    /// Target CPU architecture compiled into the binary.
    pub target_arch: String,
    /// Target operating system compiled into the binary.
    pub target_os: String,
    /// Optional compile-time Git revision supplied via `KAYO_GIT_REV`.
    pub git_rev: Option<String>,
    /// Optional hex-encoded `BLAKE3` digest of the compiler binary that emitted this bundle.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub compiler_exe_digest: Option<String>,
}

impl BuildFingerprint {
    /// Returns the build and compiler binary fingerprint for the current process.
    #[must_use]
    pub fn current() -> Self {
        Self {
            version: env!("CARGO_PKG_VERSION").to_owned(),
            schema_version: BUNDLE_SCHEMA_VERSION,
            target_arch: std::env::consts::ARCH.to_owned(),
            target_os: std::env::consts::OS.to_owned(),
            git_rev: option_env!("KAYO_GIT_REV").map(str::to_owned),
            compiler_exe_digest: current_compiler_exe_digest(),
        }
    }

    /// Computes a deterministic domain-separated BLAKE3 digest over all fingerprint fields.
    #[must_use]
    pub fn fingerprint_digest(&self) -> ContentDigest {
        let mut hasher = Hasher::new();
        hash_field(&mut hasher, BUILD_FINGERPRINT_DOMAIN);
        hash_field(&mut hasher, self.version.as_bytes());
        hasher.update(&self.schema_version.to_le_bytes());
        hash_field(&mut hasher, self.target_arch.as_bytes());
        hash_field(&mut hasher, self.target_os.as_bytes());
        hash_optional_field(&mut hasher, self.git_rev.as_deref());
        hash_optional_field(&mut hasher, self.compiler_exe_digest.as_deref());
        ContentDigest::from_bytes(*hasher.finalize().as_bytes())
    }
}

/// Top-level `manifest.json` written alongside a compressed bundle payload.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BundleManifest {
    /// Schema format version.
    pub schema_version: u32,
    /// Main module name.
    pub main_module: String,
    /// Canonical BLAKE3 digest of the normalized KORE definition.
    pub definition_digest: ContentDigest,
    /// BLAKE3 checksum of the compressed hot IR payload (`bundle.ir.zst`).
    pub payload_checksum: ContentDigest,
    /// Optional BLAKE3 checksum of the lazy cold provenance side-channel (`provenance.prov.zst`).
    pub provenance_checksum: Option<ContentDigest>,
    /// Sorted, deduplicated builtin hooks referenced by this definition.
    pub used_hooks: Vec<HookId>,
    /// Total number of sentences across all modules in the compiled definition.
    pub sentence_count: u32,
    /// Whether standard textual `definition.kore` was emitted alongside the binary bundle.
    pub has_standard_kore: bool,
    /// Build fingerprint that produced this bundle.
    pub build: BuildFingerprint,
}

impl BundleManifest {
    /// Validates that [`Self::schema_version`] matches [`BUNDLE_SCHEMA_VERSION`].
    ///
    /// # Errors
    /// Returns [`BundleError::UnsupportedSchema`] when the manifest version is unsupported.
    pub fn validate_schema(&self) -> Result<(), BundleError> {
        if self.schema_version != BUNDLE_SCHEMA_VERSION {
            return Err(BundleError::UnsupportedSchema {
                found: self.schema_version,
            });
        }
        Ok(())
    }

    /// Returns `true` when this bundle includes an optional `provenance.prov.zst` side-channel.
    #[must_use]
    pub const fn has_cold_provenance(&self) -> bool {
        self.provenance_checksum.is_some()
    }

    /// Loads and validates `manifest.json` from `bundle_dir`.
    ///
    /// # Errors
    /// Returns [`BundleError::Io`] on read failure, [`BundleError::Json`] if `manifest.json`
    /// is malformed, or [`BundleError::UnsupportedSchema`] if `schema_version` is unsupported.
    pub fn load(bundle_dir: &Path) -> Result<Self, BundleError> {
        let bytes = fs::read(bundle_dir.join(MANIFEST_FILE_NAME))?;
        let manifest: Self = serde_json::from_slice(&bytes)?;
        manifest.validate_schema()?;
        Ok(manifest)
    }

    /// Atomically writes this manifest as pretty-printed `manifest.json` inside `bundle_dir`.
    ///
    /// # Errors
    /// Returns [`BundleError::Json`] if serialization fails or [`BundleError::Io`] on write failure.
    pub fn save(&self, bundle_dir: &Path) -> Result<(), BundleError> {
        let mut bytes = serde_json::to_vec_pretty(self)?;
        bytes.push(b'\n');
        codec::write_atomic(&bundle_dir.join(MANIFEST_FILE_NAME), &bytes)
    }
}

fn hash_field(hasher: &mut Hasher, bytes: &[u8]) {
    let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    hasher.update(&len.to_le_bytes());
    hasher.update(bytes);
}

fn hash_optional_field(hasher: &mut Hasher, value: Option<&str>) {
    match value {
        Some(text) => {
            hasher.update(&[1]);
            hash_field(hasher, text.as_bytes());
        }
        None => {
            hasher.update(&[0]);
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn current_compiler_exe_digest() -> Option<String> {
    CURRENT_COMPILER_EXE_DIGEST
        .get_or_init(|| {
            let path = std::env::current_exe().ok()?;
            let mut file = File::open(path).ok()?;
            let mut hasher = Hasher::new();
            let mut buf = vec![0_u8; 64 * 1024];
            loop {
                match file.read(&mut buf) {
                    Ok(0) => break,
                    Ok(n) => {
                        hasher.update(&buf[..n]);
                    }
                    Err(_) => return None,
                }
            }
            Some(hasher.finalize().to_hex().to_string())
        })
        .clone()
}

#[cfg(target_arch = "wasm32")]
fn current_compiler_exe_digest() -> Option<String> {
    CURRENT_COMPILER_EXE_DIGEST.get_or_init(|| None).clone()
}
