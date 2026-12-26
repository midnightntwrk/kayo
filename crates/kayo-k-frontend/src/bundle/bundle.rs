//! Unified compiled bundle layout, hot IR payload encoding, integrity checks, and verification.

use std::fs;
use std::io;
use std::path::Path;
use std::sync::Arc;

use kayo_hooks::HookId;
use kayo_kore::{ContentDigest, Definition, digest_bytes, digest_definition};
use serde::{Deserialize, Serialize};

use super::codec::{self, DEFAULT_COMPRESSION_LEVEL};
use super::manifest::{
    BUNDLE_SCHEMA_VERSION, BuildFingerprint, BundleManifest, PAYLOAD_FILE_NAME,
    PROVENANCE_FILE_NAME, STANDARD_KORE_FILE_NAME,
};
use super::provenance::{ColdProvenanceTable, SentenceProvenance};
use super::telemetry::{StageTimer, TelemetrySink};
use super::BundleError;

/// Compressed hot-path IR payload persisted in `bundle.ir.zst`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct HotBundlePayload {
    /// Compiled KORE definition.
    pub definition: Definition,
    /// Builtin hooks referenced by the compiled definition.
    pub used_hooks: Vec<HookId>,
    /// Compact hot-path provenance retained in memory for rule attribution and dependency pruning.
    pub sentence_provenance: Vec<SentenceProvenance>,
    /// Ordered module names present in `definition`.
    pub module_names: Vec<String>,
    /// Input source digests `(source_key, digest)` for cache invalidation.
    pub source_digests: Vec<(String, ContentDigest)>,
}

impl HotBundlePayload {
    /// Counts total sentences across all modules in [`Self::definition`].
    #[must_use]
    pub fn sentence_count(&self) -> usize {
        self.definition
            .modules
            .iter()
            .map(|module| module.sentences.len())
            .sum()
    }

    /// Encodes this payload with Postcard and default Zstd compression.
    ///
    /// # Errors
    /// Returns [`BundleError::Codec`] or [`BundleError::Io`] on encoding or compression failure.
    pub fn encode(&self) -> Result<Vec<u8>, BundleError> {
        encode_payload(self)
    }

    /// Encodes this payload with Postcard and the specified Zstd `compression_level`.
    ///
    /// # Errors
    /// Returns [`BundleError::Codec`] or [`BundleError::Io`] on encoding or compression failure.
    pub fn encode_with_level(&self, compression_level: i32) -> Result<Vec<u8>, BundleError> {
        encode_counted(self, compression_level)
    }

    /// Decodes a Zstd-compressed Postcard [`HotBundlePayload`].
    ///
    /// # Errors
    /// Returns [`BundleError::Io`] or [`BundleError::Codec`] on decompression or decode failure.
    pub fn decode(compressed: &[u8]) -> Result<Self, BundleError> {
        decode_payload(compressed)
    }
}

/// Encodes a [`HotBundlePayload`] into compressed Zstd + Postcard bytes.
///
/// # Errors
/// Returns [`BundleError::Codec`] or [`BundleError::Io`] on serialization or compression failure.
pub fn encode_payload(payload: &HotBundlePayload) -> Result<Vec<u8>, BundleError> {
    encode_counted(payload, DEFAULT_COMPRESSION_LEVEL)
}

#[cfg(test)]
thread_local! {
    static PAYLOAD_ENCODE_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static DEFINITION_DIGEST_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn encode_counted(payload: &HotBundlePayload, compression_level: i32) -> Result<Vec<u8>, BundleError> {
    #[cfg(test)]
    PAYLOAD_ENCODE_CALLS.with(|calls| calls.set(calls.get() + 1));
    codec::encode_zstd_postcard(payload, compression_level)
}

fn digest_definition_counted(definition: &Definition) -> ContentDigest {
    #[cfg(test)]
    DEFINITION_DIGEST_CALLS.with(|calls| calls.set(calls.get() + 1));
    digest_definition(definition)
}

/// Compressed payload bytes produced once by [`CompiledBundle::build_encoded`] and reusable by
/// [`CompiledBundle::save_encoded`].
#[derive(Clone, Debug)]
pub struct EncodedPayload {
    level: i32,
    bytes: Arc<[u8]>,
    checksum: ContentDigest,
    definition_digest: ContentDigest,
}

impl EncodedPayload {
    /// Zstd compression level used to produce [`Self::bytes`].
    #[must_use]
    pub const fn compression_level(&self) -> i32 {
        self.level
    }

    /// Compressed Postcard + Zstd payload bytes.
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// BLAKE3 checksum of [`Self::bytes`].
    #[must_use]
    pub const fn checksum(&self) -> ContentDigest {
        self.checksum
    }

    /// Definition digest of the payload encoded in [`Self::bytes`].
    #[must_use]
    pub const fn definition_digest(&self) -> ContentDigest {
        self.definition_digest
    }

    fn matches(&self, manifest: &BundleManifest, compression_level: i32) -> bool {
        self.level == compression_level
            && self.checksum == manifest.payload_checksum
            && self.definition_digest == manifest.definition_digest
    }
}

/// Decodes compressed Zstd + Postcard bytes into a [`HotBundlePayload`].
///
/// # Errors
/// Returns [`BundleError::Io`] or [`BundleError::Codec`] on decompression or deserialization failure.
pub fn decode_payload(compressed: &[u8]) -> Result<HotBundlePayload, BundleError> {
    codec::decode_zstd_postcard(compressed)
}

/// Options controlling how a [`CompiledBundle`] is written to a bundle directory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BundleWriteOptions {
    /// Emit standard textual `definition.kore` alongside the binary bundle.
    pub emit_standard_kore: bool,
    /// Zstd compression level (`0` selects library default; defaults to `3`).
    pub compression_level: i32,
    /// Perform an in-memory decode shadow check before persisting artifacts.
    pub verify_roundtrip: bool,
}

impl Default for BundleWriteOptions {
    fn default() -> Self {
        Self {
            emit_standard_kore: false,
            compression_level: DEFAULT_COMPRESSION_LEVEL,
            verify_roundtrip: false,
        }
    }
}

/// Unified compiled bundle holding a validated [`BundleManifest`] and [`HotBundlePayload`].
///
/// Loading a [`CompiledBundle`] reads `manifest.json` and `bundle.ir.zst` only; optional
/// `provenance.prov.zst` stays cold on disk until explicitly loaded via [`ColdProvenanceTable::load`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledBundle {
    /// Human-inspectable bundle manifest.
    pub manifest: BundleManifest,
    /// Compressed hot-path IR payload.
    pub payload: HotBundlePayload,
}

impl CompiledBundle {
    /// Constructs a canonical in-memory [`CompiledBundle`] from compilation outputs.
    ///
    /// Sorts and deduplicates `used_hooks`, derives `module_names` and `sentence_count` from
    /// `definition`, and computes canonical BLAKE3 digests.
    ///
    /// # Errors
    /// Returns [`BundleError::InvalidBundle`] if the sentence count exceeds `u32::MAX`, or
    /// [`BundleError::Codec`]/[`BundleError::Io`] if initial payload checksum encoding fails.
    pub fn build(
        main_module: impl Into<String>,
        definition: Definition,
        used_hooks: Vec<HookId>,
        sentence_provenance: Vec<SentenceProvenance>,
        source_digests: Vec<(String, ContentDigest)>,
    ) -> Result<Self, BundleError> {
        Self::build_encoded(
            main_module,
            definition,
            used_hooks,
            sentence_provenance,
            source_digests,
        )
        .map(|(bundle, _)| bundle)
    }

    /// Same as [`Self::build`], additionally returning the payload bytes encoded at
    /// [`DEFAULT_COMPRESSION_LEVEL`] so [`Self::save_encoded`] can persist them without a second
    /// Postcard + Zstd encode or definition digest.
    ///
    /// # Errors
    /// Same as [`Self::build`].
    pub fn build_encoded(
        main_module: impl Into<String>,
        definition: Definition,
        mut used_hooks: Vec<HookId>,
        sentence_provenance: Vec<SentenceProvenance>,
        source_digests: Vec<(String, ContentDigest)>,
    ) -> Result<(Self, EncodedPayload), BundleError> {
        used_hooks.sort_unstable();
        used_hooks.dedup();

        let module_names = definition
            .modules
            .iter()
            .map(|module| module.name.as_str().to_owned())
            .collect();
        let definition_digest = digest_definition_counted(&definition);
        let total_sentences: usize = definition
            .modules
            .iter()
            .map(|module| module.sentences.len())
            .sum();
        let sentence_count = u32::try_from(total_sentences)
            .map_err(|_| BundleError::InvalidBundle("sentence count exceeds u32::MAX".to_owned()))?;

        let payload = HotBundlePayload {
            definition,
            used_hooks: used_hooks.clone(),
            sentence_provenance,
            module_names,
            source_digests,
        };
        let encoded_bytes = encode_payload(&payload)?;
        let payload_checksum = digest_bytes(&encoded_bytes);

        let manifest = BundleManifest {
            schema_version: BUNDLE_SCHEMA_VERSION,
            main_module: main_module.into(),
            definition_digest,
            payload_checksum,
            provenance_checksum: None,
            used_hooks,
            sentence_count,
            has_standard_kore: false,
            build: BuildFingerprint::current(),
        };
        let encoded = EncodedPayload {
            level: DEFAULT_COMPRESSION_LEVEL,
            bytes: Arc::from(encoded_bytes),
            checksum: payload_checksum,
            definition_digest,
        };

        Ok((Self { manifest, payload }, encoded))
    }

    /// Performs an in-memory encode/decode shadow check verifying payload and digest round-trip fidelity.
    ///
    /// # Errors
    /// Returns [`BundleError::RoundtripMismatch`] if the decoded payload or definition digest differs,
    /// or [`BundleError::Codec`]/[`BundleError::Io`] on codec failure.
    pub fn verify_roundtrip(&self) -> Result<(), BundleError> {
        let compressed = encode_payload(&self.payload)?;
        verify_encoded_payload(&self.payload, &compressed, self.manifest.definition_digest)
    }

    /// Persists this bundle like [`Self::save`], reusing `encoded` from [`Self::build_encoded`].
    ///
    /// The encoded bytes, payload checksum, and definition digest are reused only when `encoded`
    /// was produced at `options.compression_level` and its checksum and definition digest equal
    /// [`Self::manifest`]; otherwise this falls back to [`Self::save`]. `encoded` and
    /// [`Self::manifest`] describe the payload at build time, so [`Self::payload`] must not be
    /// mutated between [`Self::build_encoded`] and this call; `options.verify_roundtrip` decodes
    /// the reused bytes and compares them against [`Self::payload`].
    ///
    /// # Errors
    /// Same as [`Self::save`].
    pub fn save_encoded(
        &self,
        encoded: &EncodedPayload,
        bundle_dir: &Path,
        cold_provenance: Option<&ColdProvenanceTable>,
        options: BundleWriteOptions,
    ) -> Result<BundleManifest, BundleError> {
        if !encoded.matches(&self.manifest, options.compression_level) {
            return self.save(bundle_dir, cold_provenance, options);
        }
        self.persist(
            bundle_dir,
            cold_provenance,
            options,
            PreparedPayload {
                bytes: &encoded.bytes,
                checksum: encoded.checksum,
                definition_digest: encoded.definition_digest,
            },
        )
    }

    /// Atomically persists this bundle directory (`bundle.ir.zst`, optional `provenance.prov.zst`,
    /// optional `definition.kore`, and finally `manifest.json`).
    ///
    /// Returns the finalized [`BundleManifest`] written to `manifest.json`.
    ///
    /// # Errors
    /// Returns [`BundleError::RoundtripMismatch`] if `options.verify_roundtrip` detects a mismatch,
    /// or [`BundleError::Io`]/[`BundleError::Codec`]/[`BundleError::Json`] on persistence failure.
    pub fn save(
        &self,
        bundle_dir: &Path,
        cold_provenance: Option<&ColdProvenanceTable>,
        options: BundleWriteOptions,
    ) -> Result<BundleManifest, BundleError> {
        let payload_bytes = self.payload.encode_with_level(options.compression_level)?;
        let definition_digest = digest_definition_counted(&self.payload.definition);
        let checksum = digest_bytes(&payload_bytes);
        self.persist(
            bundle_dir,
            cold_provenance,
            options,
            PreparedPayload {
                bytes: &payload_bytes,
                checksum,
                definition_digest,
            },
        )
    }

    fn persist(
        &self,
        bundle_dir: &Path,
        cold_provenance: Option<&ColdProvenanceTable>,
        options: BundleWriteOptions,
        prepared: PreparedPayload<'_>,
    ) -> Result<BundleManifest, BundleError> {
        fs::create_dir_all(bundle_dir)?;

        let PreparedPayload {
            bytes: payload_bytes,
            checksum: payload_checksum,
            definition_digest,
        } = prepared;
        if options.verify_roundtrip {
            verify_encoded_payload(&self.payload, payload_bytes, definition_digest)?;
        }

        let provenance_checksum = if let Some(cold) = cold_provenance {
            let prov_bytes = codec::encode_zstd_postcard(cold, options.compression_level)?;
            if options.verify_roundtrip {
                let decoded_cold: ColdProvenanceTable = codec::decode_zstd_postcard(&prov_bytes)?;
                if decoded_cold != *cold {
                    return Err(BundleError::RoundtripMismatch {
                        detail: "cold provenance table differed after round-trip decode".to_owned(),
                    });
                }
            }
            let checksum = digest_bytes(&prov_bytes);
            codec::write_atomic(&bundle_dir.join(PROVENANCE_FILE_NAME), &prov_bytes)?;
            Some(checksum)
        } else {
            remove_if_exists(&bundle_dir.join(PROVENANCE_FILE_NAME))?;
            None
        };

        if options.emit_standard_kore {
            let mut kore_text = self.payload.definition.to_kore_string();
            kore_text.push('\n');
            codec::write_atomic(
                &bundle_dir.join(STANDARD_KORE_FILE_NAME),
                kore_text.as_bytes(),
            )?;
        } else {
            remove_if_exists(&bundle_dir.join(STANDARD_KORE_FILE_NAME))?;
        }

        codec::write_atomic(&bundle_dir.join(PAYLOAD_FILE_NAME), payload_bytes)?;

        let sentence_count = u32::try_from(self.payload.sentence_count())
            .map_err(|_| BundleError::InvalidBundle("sentence count exceeds u32::MAX".to_owned()))?;
        let mut used_hooks = self.payload.used_hooks.clone();
        used_hooks.sort_unstable();
        used_hooks.dedup();

        let written_manifest = BundleManifest {
            schema_version: BUNDLE_SCHEMA_VERSION,
            main_module: self.manifest.main_module.clone(),
            definition_digest,
            payload_checksum,
            provenance_checksum,
            used_hooks,
            sentence_count,
            has_standard_kore: options.emit_standard_kore,
            build: self.manifest.build.clone(),
        };
        written_manifest.save(bundle_dir)?;
        Ok(written_manifest)
    }

    /// Persists this bundle while recording observational timing into `telemetry`.
    ///
    /// # Errors
    /// Returns the same errors as [`Self::save`].
    pub fn save_with_telemetry(
        &self,
        bundle_dir: &Path,
        cold_provenance: Option<&ColdProvenanceTable>,
        options: BundleWriteOptions,
        telemetry: &dyn TelemetrySink,
    ) -> Result<BundleManifest, BundleError> {
        let timer = StageTimer::start(telemetry, "bundle.save")
            .with_count(u64::from(self.manifest.sentence_count));
        let manifest = self.save(bundle_dir, cold_provenance, options)?;
        let _ = timer.finish();
        Ok(manifest)
    }

    /// Loads `manifest.json` and `bundle.ir.zst` from `bundle_dir`, always verifying BLAKE3 integrity.
    ///
    /// Does not read `provenance.prov.zst` or `definition.kore`.
    ///
    /// # Errors
    /// Returns [`BundleError::UnsupportedSchema`] for unknown schema versions,
    /// [`BundleError::ChecksumMismatch`] if `bundle.ir.zst` fails BLAKE3 verification,
    /// [`BundleError::DefinitionDigestMismatch`] if the decoded definition digest disagrees with
    /// `manifest.json`, [`BundleError::InvalidBundle`] on structural mismatch, or I/O/codec errors.
    pub fn load(bundle_dir: &Path) -> Result<Self, BundleError> {
        let manifest = BundleManifest::load(bundle_dir)?;
        let compressed = fs::read(bundle_dir.join(PAYLOAD_FILE_NAME))?;
        codec::verify_checksum(&compressed, manifest.payload_checksum)?;

        let payload = decode_payload(&compressed)?;
        let actual_definition_digest = digest_definition_counted(&payload.definition);
        if actual_definition_digest != manifest.definition_digest {
            return Err(BundleError::DefinitionDigestMismatch {
                expected: manifest.definition_digest,
                actual: actual_definition_digest,
            });
        }

        let actual_sentences = u32::try_from(payload.sentence_count())
            .map_err(|_| BundleError::InvalidBundle("sentence count exceeds u32::MAX".to_owned()))?;
        if actual_sentences != manifest.sentence_count {
            return Err(BundleError::InvalidBundle(format!(
                "manifest sentence_count {} does not match decoded definition sentence count {actual_sentences}",
                manifest.sentence_count
            )));
        }

        Ok(Self { manifest, payload })
    }

    /// Loads a [`CompiledBundle`] while recording observational timing into `telemetry`.
    ///
    /// # Errors
    /// Returns the same errors as [`Self::load`].
    pub fn load_with_telemetry(
        bundle_dir: &Path,
        telemetry: &dyn TelemetrySink,
    ) -> Result<Self, BundleError> {
        let mut timer = StageTimer::start(telemetry, "bundle.load");
        let bundle = Self::load(bundle_dir)?;
        timer.set_count(u64::from(bundle.manifest.sentence_count));
        let _ = timer.finish();
        Ok(bundle)
    }

    /// Lazily loads and verifies the optional `provenance.prov.zst` associated with this bundle.
    ///
    /// # Errors
    /// Returns [`BundleError::MissingColdProvenance`] if no cold provenance was recorded in
    /// [`Self::manifest`], [`BundleError::ChecksumMismatch`] on corruption, or I/O/codec errors.
    pub fn load_cold_provenance(&self, bundle_dir: &Path) -> Result<ColdProvenanceTable, BundleError> {
        let expected = self
            .manifest
            .provenance_checksum
            .ok_or(BundleError::MissingColdProvenance)?;
        ColdProvenanceTable::load_verified(bundle_dir, expected)
    }
}

#[derive(Clone, Copy)]
struct PreparedPayload<'a> {
    bytes: &'a [u8],
    checksum: ContentDigest,
    definition_digest: ContentDigest,
}

fn verify_encoded_payload(
    original: &HotBundlePayload,
    compressed: &[u8],
    expected_definition_digest: ContentDigest,
) -> Result<(), BundleError> {
    let decoded = decode_payload(compressed)?;
    if decoded != *original {
        return Err(BundleError::RoundtripMismatch {
            detail: "hot bundle payload differed after round-trip decode".to_owned(),
        });
    }
    let decoded_digest = digest_definition_counted(&decoded.definition);
    if decoded_digest != expected_definition_digest {
        return Err(BundleError::RoundtripMismatch {
            detail: format!(
                "definition digest mismatch after round-trip decode: expected {expected_definition_digest}, got {decoded_digest}"
            ),
        });
    }
    Ok(())
}

fn remove_if_exists(path: &Path) -> Result<(), BundleError> {
    match fs::remove_file(path) {
        Ok(()) => Ok(()),
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(err) => Err(BundleError::Io(err)),
    }
}

#[cfg(test)]
mod single_encode_tests {
    use super::{
        BundleWriteOptions, CompiledBundle, DEFINITION_DIGEST_CALLS, PAYLOAD_ENCODE_CALLS,
    };
    use super::super::manifest::PAYLOAD_FILE_NAME;
    use kayo_kore::{Definition, digest_bytes, digest_definition, parse_definition};
    use tempfile::TempDir;

    fn reset_counters() {
        PAYLOAD_ENCODE_CALLS.with(|calls| calls.set(0));
        DEFINITION_DIGEST_CALLS.with(|calls| calls.set(0));
    }

    fn encode_calls() -> usize {
        PAYLOAD_ENCODE_CALLS.with(std::cell::Cell::get)
    }

    fn digest_calls() -> usize {
        DEFINITION_DIGEST_CALLS.with(std::cell::Cell::get)
    }

    fn sample_definition() -> Definition {
        parse_definition(
            r#"[]
            module MAIN
              sort SortInt{} []
              symbol one{}() : SortInt{} [constructor{}()]
              axiom{} \exists{SortInt{}}(X:SortInt{}, \equals{SortInt{}, SortInt{}}(X:SortInt{}, one{}())) [label{}("ax")]
            endmodule [main{}()]"#,
        )
        .expect("sample definition parses")
    }

    #[test]
    fn build_then_save_encoded_encodes_and_digests_exactly_once() {
        let dir = TempDir::new().expect("create temp dir");
        reset_counters();
        let (bundle, encoded) =
            CompiledBundle::build_encoded("MAIN", sample_definition(), Vec::new(), Vec::new(), Vec::new())
                .expect("bundle builds");
        let manifest = bundle
            .save_encoded(&encoded, dir.path(), None, BundleWriteOptions::default())
            .expect("bundle saves");
        assert_eq!(encode_calls(), 1, "build + save must encode the payload once");
        assert_eq!(digest_calls(), 1, "build + save must digest the definition once");

        assert_eq!(manifest.payload_checksum, encoded.checksum());
        assert_eq!(manifest.definition_digest, encoded.definition_digest());
        assert_eq!(manifest.definition_digest, digest_definition(&bundle.payload.definition));
        let on_disk = std::fs::read(dir.path().join(PAYLOAD_FILE_NAME)).expect("payload written");
        assert_eq!(on_disk.as_slice(), encoded.bytes());
        assert_eq!(digest_bytes(&on_disk), manifest.payload_checksum);

        let loaded = CompiledBundle::load(dir.path()).expect("saved bundle loads and verifies");
        assert_eq!(loaded.payload, bundle.payload);
        assert_eq!(loaded.manifest, manifest);
    }

    #[test]
    fn save_encoded_matches_plain_save_artifacts() {
        let encoded_dir = TempDir::new().expect("create temp dir");
        let plain_dir = TempDir::new().expect("create temp dir");
        let (bundle, encoded) =
            CompiledBundle::build_encoded("MAIN", sample_definition(), Vec::new(), Vec::new(), Vec::new())
                .expect("bundle builds");
        let options = BundleWriteOptions {
            emit_standard_kore: true,
            verify_roundtrip: true,
            ..BundleWriteOptions::default()
        };
        let via_encoded = bundle
            .save_encoded(&encoded, encoded_dir.path(), None, options)
            .expect("save_encoded");
        let via_plain = bundle.save(plain_dir.path(), None, options).expect("save");
        assert_eq!(via_encoded, via_plain);
        assert_eq!(
            std::fs::read(encoded_dir.path().join(PAYLOAD_FILE_NAME)).expect("read"),
            std::fs::read(plain_dir.path().join(PAYLOAD_FILE_NAME)).expect("read")
        );
    }

    #[test]
    fn save_encoded_reencodes_on_level_or_manifest_mismatch() {
        let (mut bundle, encoded) =
            CompiledBundle::build_encoded("MAIN", sample_definition(), Vec::new(), Vec::new(), Vec::new())
                .expect("bundle builds");

        let level_dir = TempDir::new().expect("create temp dir");
        reset_counters();
        let other_level = BundleWriteOptions {
            compression_level: encoded.compression_level() + 2,
            ..BundleWriteOptions::default()
        };
        bundle
            .save_encoded(&encoded, level_dir.path(), None, other_level)
            .expect("save at other level");
        assert_eq!(encode_calls(), 1, "a different level must re-encode");
        assert_eq!(digest_calls(), 1, "a re-encode must re-digest the definition");
        CompiledBundle::load(level_dir.path()).expect("re-encoded bundle loads");

        bundle.payload.definition.modules[0].sentences.pop();
        bundle.manifest.definition_digest = digest_definition(&bundle.payload.definition);
        let patched_dir = TempDir::new().expect("create temp dir");
        reset_counters();
        let manifest = bundle
            .save_encoded(&encoded, patched_dir.path(), None, BundleWriteOptions::default())
            .expect("save patched bundle");
        assert_eq!(encode_calls(), 1, "a patched manifest must not reuse stale bytes");
        let loaded = CompiledBundle::load(patched_dir.path()).expect("patched bundle loads");
        assert_eq!(loaded.payload, bundle.payload);
        assert_eq!(loaded.manifest, manifest);
    }

    #[test]
    fn plain_build_encodes_once() {
        reset_counters();
        let bundle = CompiledBundle::build("MAIN", sample_definition(), Vec::new(), Vec::new(), Vec::new())
            .expect("bundle builds");
        assert_eq!(encode_calls(), 1);
        assert_eq!(digest_calls(), 1);
        assert_eq!(
            bundle.manifest.definition_digest,
            digest_definition(&bundle.payload.definition)
        );
    }
}
