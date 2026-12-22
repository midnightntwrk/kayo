#![forbid(unsafe_code)]
//! Unified compiled bundle format, hot/cold provenance metadata, build fingerprint, and telemetry.

pub mod bundle;
pub mod codec;
pub mod manifest;
pub mod provenance;
pub use kayo_telemetry as telemetry;

use kayo_kore::ContentDigest;
use thiserror::Error;

pub use bundle::{
    BundleWriteOptions, CompiledBundle, HotBundlePayload, decode_payload, encode_payload,
};
pub use codec::{
    DEFAULT_COMPRESSION_LEVEL, MAX_DECODED_BYTES, decode_zstd_postcard,
    decode_zstd_postcard_bounded, encode_zstd_postcard, verify_checksum, write_atomic,
};
pub use manifest::{
    BUNDLE_SCHEMA_VERSION, BuildFingerprint, BundleManifest, MANIFEST_FILE_NAME,
    PAYLOAD_FILE_NAME, PROVENANCE_FILE_NAME, STANDARD_KORE_FILE_NAME,
};
pub use provenance::{
    ColdProvenanceTable, MacroTraceEntry, NodeOrigin, SentenceProvenance,
};
pub use telemetry::{
    CollectingTelemetrySink, JsonLinesTelemetrySink, MonotonicClock, NullTelemetrySink, StageTimer,
    TelemetryEvent, TelemetrySink,
};

/// Errors encountered while reading, validating, or writing a compiled bundle.
#[derive(Debug, Error)]
pub enum BundleError {
    /// Underlying filesystem or compression I/O error.
    #[error("bundle I/O error: {0}")]
    Io(#[from] std::io::Error),
    /// Payload or provenance checksum did not match `manifest.json`.
    #[error("bundle checksum mismatch: expected {expected}, got {actual}")]
    ChecksumMismatch {
        /// Checksum recorded in `manifest.json`.
        expected: ContentDigest,
        /// Checksum computed from the artifact bytes.
        actual: ContentDigest,
    },
    /// Manifest schema version is unsupported by this binary.
    #[error("unsupported bundle schema version {found} (supported: {BUNDLE_SCHEMA_VERSION})")]
    UnsupportedSchema {
        /// Schema version found on disk.
        found: u32,
    },
    /// Failed to serialize or parse JSON metadata or telemetry output.
    #[error("bundle JSON error: {0}")]
    Json(#[from] serde_json::Error),
    /// Failed to serialize or deserialize a binary payload with Postcard.
    #[error("bundle binary codec error: {0}")]
    Codec(#[from] postcard::Error),
    /// Decoded definition digest did not match `manifest.json`.
    #[error("bundle definition digest mismatch: expected {expected}, got {actual}")]
    DefinitionDigestMismatch {
        /// Digest recorded in `manifest.json`.
        expected: ContentDigest,
        /// Digest computed from the decoded definition.
        actual: ContentDigest,
    },
    /// Cold provenance was requested for a bundle that has no `provenance.prov.zst`.
    #[error("bundle does not contain cold provenance data")]
    MissingColdProvenance,
    /// Round-trip verification detected a discrepancy between original and decoded payloads.
    #[error("bundle round-trip verification failed: {detail}")]
    RoundtripMismatch {
        /// Description of the detected mismatch.
        detail: String,
    },
    /// Bundle metadata or structure violated an invariant.
    #[error("invalid bundle: {0}")]
    InvalidBundle(String),
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::io::{self, Write};
    use std::sync::{Arc, Mutex};

    use kayo_hooks::{HookId, lookup_hook};
    use kayo_kore::{Definition, Span, digest_bytes, digest_definition, parse_definition};
    use tempfile::TempDir;

    use crate::{
        BUNDLE_SCHEMA_VERSION, BuildFingerprint, BundleError, BundleManifest, BundleWriteOptions,
        ColdProvenanceTable, CollectingTelemetrySink, CompiledBundle, JsonLinesTelemetrySink,
        MANIFEST_FILE_NAME, MacroTraceEntry, NodeOrigin, NullTelemetrySink, PAYLOAD_FILE_NAME,
        PROVENANCE_FILE_NAME, STANDARD_KORE_FILE_NAME, SentenceProvenance, StageTimer,
        TelemetryEvent, TelemetrySink, decode_payload, encode_payload,
    };

    const SAMPLE_KORE: &str = r#"
    [source{}("sample")]

    module BOOL
      hooked-sort SortBool{} [hook{}("BOOL.Bool")]
      hooked-symbol notBool{}(SortBool{}) : SortBool{} [hook{}("BOOL.not")]
    endmodule []

    module MAIN
      import BOOL []
      hooked-sort SortInt{} [hook{}("INT.Int")]
      hooked-symbol addInt{}(SortInt{}, SortInt{}) : SortInt{} [hook{}("INT.add")]
      axiom{} \equals{SortInt{}, SortInt{}}(addInt{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("2")), \dv{SortInt{}}("3")) [label{}("add-one-two")]
    endmodule [main{}()]
    "#;

    fn sample_definition() -> Definition {
        parse_definition(SAMPLE_KORE).expect("sample KORE definition should parse")
    }

    fn sample_hooks() -> Vec<HookId> {
        let mut hooks = Vec::new();
        for name in ["INT.add", "BOOL.not", "INT.add", "BOOL.Bool"] {
            let desc = lookup_hook(name).expect("core builtin hook should exist");
            hooks.push(desc.id);
        }
        hooks
    }

    fn sample_bundle() -> CompiledBundle {
        let definition = sample_definition();
        let sentence_provenance = vec![SentenceProvenance {
            sentence_index: 3,
            file_index: 0,
            span: Span::new(10, 48),
            label: Some("add-one-two".to_owned()),
        }];
        let source_digests = vec![(
            "main.k".to_owned(),
            digest_bytes(b"module MAIN rule 1 + 2 => 3 endmodule"),
        )];
        CompiledBundle::build(
            "MAIN",
            definition,
            sample_hooks(),
            sentence_provenance,
            source_digests,
        )
        .expect("sample bundle should build")
    }

    fn sample_cold_provenance() -> ColdProvenanceTable {
        let mut table = ColdProvenanceTable::new();
        let main_file = table
            .intern_file("semantics/main.k")
            .expect("intern main.k");
        let prelude_file = table
            .intern_file("semantics/prelude.k")
            .expect("intern prelude.k");
        let duplicate_main = table
            .intern_file("semantics/main.k")
            .expect("re-intern main.k");
        assert_eq!(main_file, duplicate_main);

        let outer_macro = table
            .push_macro_trace(MacroTraceEntry {
                macro_name: "outer-macro".to_owned(),
                call_site_file_index: main_file,
                call_site_span: Span::new(0, 12),
                parent_trace_index: None,
            })
            .expect("push outer macro trace");
        let inner_macro = table
            .push_macro_trace(MacroTraceEntry {
                macro_name: "inner-macro".to_owned(),
                call_site_file_index: prelude_file,
                call_site_span: Span::new(20, 35),
                parent_trace_index: Some(outer_macro),
            })
            .expect("push inner macro trace");
        table.push_node_origin(NodeOrigin {
            sentence_index: 3,
            node_index: 0,
            file_index: main_file,
            span: Span::new(10, 48),
            macro_trace_index: Some(inner_macro),
        });
        table
    }

    #[derive(Clone, Default)]
    struct SharedBuffer {
        bytes: Arc<Mutex<Vec<u8>>>,
    }

    impl SharedBuffer {
        fn contents(&self) -> String {
            let raw = self
                .bytes
                .lock()
                .expect("shared buffer mutex should not be poisoned")
                .clone();
            String::from_utf8(raw).expect("telemetry stream must be valid UTF-8")
        }
    }

    impl Write for SharedBuffer {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            self.bytes
                .lock()
                .expect("shared buffer mutex should not be poisoned")
                .extend_from_slice(buf);
            Ok(buf.len())
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn current_fingerprint_is_deterministic_and_matches_schema_version() {
        let first = BuildFingerprint::current();
        let second = BuildFingerprint::current();
        assert_eq!(first, second);
        assert_eq!(first.schema_version, BUNDLE_SCHEMA_VERSION);
        assert_eq!(first.target_arch, std::env::consts::ARCH);
        assert_eq!(first.target_os, std::env::consts::OS);
        assert_eq!(
            first.compiler_exe_digest.as_deref(),
            kayo_cas_core::exe_fingerprint(),
            "build fingerprint must capture the pinned running-executable digest"
        );
        #[cfg(target_os = "linux")]
        assert!(
            first.compiler_exe_digest.is_some(),
            "native Linux build fingerprint must capture compiler binary digest"
        );
        assert_eq!(first.fingerprint_digest(), second.fingerprint_digest());

        let mut modified = first.clone();
        modified.git_rev = Some("0123456789abcdef".to_owned());
        assert_ne!(first.fingerprint_digest(), modified.fingerprint_digest());

        let mut modified_exe = first.clone();
        modified_exe.compiler_exe_digest = Some("deadbeef".to_owned());
        assert_ne!(
            first.fingerprint_digest(),
            modified_exe.fingerprint_digest()
        );

        NullTelemetrySink.record(TelemetryEvent {
            stage: "compile".to_owned(),
            duration_micros: 42,
            count: Some(1),
        });
    }

    #[test]
    fn save_and_load_full_bundle_with_cold_provenance_and_standard_kore() {
        let dir = TempDir::new().expect("create temp dir");
        let bundle = sample_bundle();
        let cold = sample_cold_provenance();
        let options = BundleWriteOptions {
            emit_standard_kore: true,
            verify_roundtrip: true,
            ..BundleWriteOptions::default()
        };

        let written_manifest = bundle
            .save(dir.path(), Some(&cold), options)
            .expect("save full bundle");
        assert!(written_manifest.has_cold_provenance());
        assert!(written_manifest.has_standard_kore);
        assert_eq!(written_manifest.main_module, "MAIN");
        assert_eq!(written_manifest.sentence_count, 6);
        assert_eq!(written_manifest.used_hooks.len(), 3);
        assert!(dir.path().join(MANIFEST_FILE_NAME).is_file());
        assert!(dir.path().join(PAYLOAD_FILE_NAME).is_file());
        assert!(dir.path().join(PROVENANCE_FILE_NAME).is_file());
        assert!(dir.path().join(STANDARD_KORE_FILE_NAME).is_file());

        let loaded = CompiledBundle::load(dir.path()).expect("load hot bundle");
        assert_eq!(loaded.manifest, written_manifest);
        assert_eq!(loaded.payload, bundle.payload);
        assert_eq!(
            loaded.payload.module_names,
            vec!["BOOL".to_owned(), "MAIN".to_owned()]
        );

        let loaded_cold = loaded
            .load_cold_provenance(dir.path())
            .expect("load cold provenance via bundle");
        assert_eq!(loaded_cold, cold);
        assert_eq!(loaded_cold.file_path(0), Some("semantics/main.k"));
        assert_eq!(loaded_cold.origins_for_sentence(3).count(), 1);
        let chain = loaded_cold.macro_chain(1);
        assert_eq!(chain.len(), 2);
        assert_eq!(chain[0].macro_name, "inner-macro");
        assert_eq!(chain[1].macro_name, "outer-macro");

        let direct_cold = ColdProvenanceTable::load(dir.path()).expect("load cold provenance directly");
        assert_eq!(direct_cold, cold);

        let kore_text = fs::read_to_string(dir.path().join(STANDARD_KORE_FILE_NAME))
            .expect("read definition.kore");
        let reparsed = parse_definition(&kore_text).expect("reparse emitted definition.kore");
        assert_eq!(digest_definition(&reparsed), written_manifest.definition_digest);
    }

    #[test]
    fn save_and_load_minimal_bundle_without_cold_provenance_or_standard_kore() {
        let dir = TempDir::new().expect("create temp dir");
        let bundle = sample_bundle();
        bundle.verify_roundtrip().expect("in-memory round-trip verifies");

        let written_manifest = bundle
            .save(dir.path(), None, BundleWriteOptions::default())
            .expect("save minimal bundle");
        assert!(!written_manifest.has_cold_provenance());
        assert!(!written_manifest.has_standard_kore);
        assert!(!dir.path().join(PROVENANCE_FILE_NAME).exists());
        assert!(!dir.path().join(STANDARD_KORE_FILE_NAME).exists());

        let loaded = CompiledBundle::load(dir.path()).expect("load minimal bundle");
        assert_eq!(loaded.payload, bundle.payload);
        assert!(matches!(
            ColdProvenanceTable::load(dir.path()),
            Err(BundleError::MissingColdProvenance)
        ));
        assert_eq!(
            ColdProvenanceTable::load_optional(dir.path()).expect("optional cold provenance"),
            None
        );

        let encoded = encode_payload(&bundle.payload).expect("encode hot payload");
        let decoded = decode_payload(&encoded).expect("decode hot payload");
        assert_eq!(decoded, bundle.payload);
    }

    #[test]
    fn hot_bundle_load_does_not_read_cold_provenance_file() {
        let dir = TempDir::new().expect("create temp dir");
        let bundle = sample_bundle();
        let cold = sample_cold_provenance();
        bundle
            .save(dir.path(), Some(&cold), BundleWriteOptions::default())
            .expect("save bundle with cold provenance");

        let prov_path = dir.path().join(PROVENANCE_FILE_NAME);
        fs::remove_file(&prov_path).expect("remove cold provenance file");

        let loaded = CompiledBundle::load(dir.path())
            .expect("hot bundle load must succeed without reading provenance.prov.zst");
        assert_eq!(loaded.payload, bundle.payload);
        assert!(loaded.manifest.has_cold_provenance());

        assert!(matches!(
            ColdProvenanceTable::load(dir.path()),
            Err(BundleError::Io(_))
        ));
    }

    #[test]
    fn single_bit_corruption_in_payload_or_provenance_triggers_checksum_mismatch() {
        let dir = TempDir::new().expect("create temp dir");
        let bundle = sample_bundle();
        let cold = sample_cold_provenance();
        bundle
            .save(dir.path(), Some(&cold), BundleWriteOptions::default())
            .expect("save bundle");

        let prov_path = dir.path().join(PROVENANCE_FILE_NAME);
        let mut prov_bytes = fs::read(&prov_path).expect("read provenance.prov.zst");
        assert!(!prov_bytes.is_empty());
        let last_prov = prov_bytes.len() - 1;
        prov_bytes[last_prov] ^= 0x01;
        fs::write(&prov_path, &prov_bytes).expect("write corrupted provenance.prov.zst");

        let hot_still_ok = CompiledBundle::load(dir.path())
            .expect("corrupted cold provenance must not affect hot bundle loading");
        assert_eq!(hot_still_ok.payload, bundle.payload);
        assert!(matches!(
            ColdProvenanceTable::load(dir.path()),
            Err(BundleError::ChecksumMismatch { .. })
        ));

        let payload_path = dir.path().join(PAYLOAD_FILE_NAME);
        let mut payload_bytes = fs::read(&payload_path).expect("read bundle.ir.zst");
        assert!(!payload_bytes.is_empty());
        let last_payload = payload_bytes.len() - 1;
        payload_bytes[last_payload] ^= 0x01;
        fs::write(&payload_path, &payload_bytes).expect("write corrupted bundle.ir.zst");

        assert!(matches!(
            CompiledBundle::load(dir.path()),
            Err(BundleError::ChecksumMismatch { .. })
        ));
    }

    #[test]
    fn unsupported_schema_version_is_rejected() {
        let dir = TempDir::new().expect("create temp dir");
        let bundle = sample_bundle();
        let mut manifest = bundle
            .save(dir.path(), None, BundleWriteOptions::default())
            .expect("save bundle");
        manifest.schema_version = BUNDLE_SCHEMA_VERSION + 99;
        manifest.save(dir.path()).expect("overwrite manifest with future schema");

        let err = CompiledBundle::load(dir.path()).expect_err("future schema must be rejected");
        assert!(matches!(
            err,
            BundleError::UnsupportedSchema { found } if found == BUNDLE_SCHEMA_VERSION + 99
        ));

        let manifest_err = BundleManifest::load(dir.path())
            .expect_err("manifest load must also reject unsupported schema");
        assert!(matches!(
            manifest_err,
            BundleError::UnsupportedSchema { found } if found == BUNDLE_SCHEMA_VERSION + 99
        ));
    }

    #[test]
    fn telemetry_sinks_and_stage_timer_record_observational_output() {
        let collecting = CollectingTelemetrySink::new();
        {
            let _guard = StageTimer::start(&collecting, "frontend.parse").with_count(12);
        }
        let lowering = StageTimer::start(&collecting, "frontend.lower").with_count(6);
        let _elapsed = lowering.finish();

        let events = collecting.snapshot();
        assert_eq!(events.len(), 2);
        assert_eq!(events[0].stage, "frontend.parse");
        assert_eq!(events[0].count, Some(12));
        assert_eq!(events[1].stage, "frontend.lower");
        assert_eq!(events[1].count, Some(6));
        assert_eq!(
            collecting.total_micros(),
            events[0].duration_micros.saturating_add(events[1].duration_micros)
        );

        let ndjson = collecting
            .to_json_lines()
            .expect("serialize collecting sink to NDJSON");
        let lines: Vec<&str> = ndjson.lines().collect();
        assert_eq!(lines.len(), 2);
        let first_roundtrip: TelemetryEvent =
            serde_json::from_str(lines[0]).expect("parse first NDJSON line");
        assert_eq!(first_roundtrip, events[0]);

        let chrome_json = collecting
            .to_chrome_trace_json()
            .expect("render Chrome Trace JSON");
        let parsed_trace: serde_json::Value =
            serde_json::from_str(&chrome_json).expect("Chrome Trace JSON must parse");
        let trace_events = parsed_trace
            .get("traceEvents")
            .and_then(serde_json::Value::as_array)
            .expect("traceEvents array present");
        assert_eq!(trace_events.len(), 2);
        assert_eq!(trace_events[0]["name"], "frontend.parse");
        assert_eq!(trace_events[0]["ph"], "X");
        assert_eq!(trace_events[0]["args"]["count"], 12);

        let buffer = SharedBuffer::default();
        let streaming = JsonLinesTelemetrySink::new(buffer.clone());
        let dir = TempDir::new().expect("create temp dir");
        let bundle = sample_bundle();
        let manifest_with_telemetry = bundle
            .save_with_telemetry(dir.path(), None, BundleWriteOptions::default(), &streaming)
            .expect("save with telemetry");
        let loaded = CompiledBundle::load_with_telemetry(dir.path(), &streaming)
            .expect("load with telemetry");
        streaming.flush().expect("flush NDJSON sink");

        assert_eq!(streaming.write_error_count(), 0);
        let streamed_text = buffer.contents();
        let streamed_lines: Vec<&str> = streamed_text.lines().collect();
        assert_eq!(streamed_lines.len(), 2);
        let save_event: TelemetryEvent =
            serde_json::from_str(streamed_lines[0]).expect("parse bundle.save event");
        let load_event: TelemetryEvent =
            serde_json::from_str(streamed_lines[1]).expect("parse bundle.load event");
        assert_eq!(save_event.stage, "bundle.save");
        assert_eq!(save_event.count, Some(6));
        assert_eq!(load_event.stage, "bundle.load");
        assert_eq!(load_event.count, Some(6));

        let dir_null = TempDir::new().expect("create second temp dir");
        let manifest_null = bundle
            .save_with_telemetry(
                dir_null.path(),
                None,
                BundleWriteOptions::default(),
                &NullTelemetrySink,
            )
            .expect("save with null telemetry");
        assert_eq!(manifest_with_telemetry, manifest_null);
        assert_eq!(loaded.manifest, manifest_null);
    }
}
