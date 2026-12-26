#![forbid(unsafe_code)]
//! Shared IDE semantic provider and verification-overlay boundary contracts (`kayo:ide-provider@0.1.0`).

use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use serde::{Deserialize, Serialize};

use crate::lang::ide::{IdeDiagnostic, IdeHover, IdeRange, IdeSymbol};

/// Cooperative cancellation and generation-staleness token shared across IDE requests.
///
/// Each [`Self::cancel`] call advances the internal monotonic generation counter:
/// - Single-request callers observe cancellation via [`Self::is_cancelled`].
/// - Multi-revision callers capture [`Self::snapshot_gen`] before starting work and poll
///   [`Self::is_stale`] to detect superseded revisions.
#[derive(Debug, Clone, Default)]
pub struct CancelToken(Arc<AtomicU64>);

impl CancelToken {
    /// Creates a fresh, uncancelled token at generation `0`.
    #[must_use]
    pub fn new() -> Self {
        Self(Arc::new(AtomicU64::new(0)))
    }

    /// Signals cancellation and advances the generation counter.
    pub fn cancel(&self) {
        self.0.fetch_add(1, Ordering::AcqRel);
    }

    /// Returns `true` once [`Self::cancel`] has been called at least once.
    #[must_use]
    pub fn is_cancelled(&self) -> bool {
        self.generation() != 0
    }

    /// Returns the current monotonic generation counter.
    #[must_use]
    pub fn generation(&self) -> u64 {
        self.0.load(Ordering::Acquire)
    }

    /// Captures the current generation for subsequent [`Self::is_stale`] checks.
    #[must_use]
    pub fn snapshot_gen(&self) -> u64 {
        self.generation()
    }

    /// Returns `true` when the token has advanced past `snapshot`.
    #[must_use]
    pub fn is_stale(&self, snapshot: u64) -> bool {
        self.generation() != snapshot
    }
}

/// Secondary diagnostic location and message linked from a primary diagnostic.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IdeRelatedInfo {
    /// Optional document URI (`None` defaults to the primary diagnostic's document).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub uri: Option<String>,
    /// 1-based source range of the related location.
    pub range: IdeRange,
    /// Explanation of how this location relates to the primary diagnostic.
    pub message: String,
}

/// Directed cross-reference edge from a symbol use site to its definition site.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IdeRef {
    /// Optional URI of the use site (`None` defaults to the analyzed document).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub use_uri: Option<String>,
    /// Source range of the symbol use.
    pub use_range: IdeRange,
    /// Optional URI of the definition site (`None` defaults to the analyzed document).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub def_uri: Option<String>,
    /// Source range of the symbol definition.
    pub def_range: IdeRange,
    /// Optional symbol name along the edge.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    /// Optional symbol kind label (e.g. `"fn"`, `"var"`, `"type"`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kind: Option<String>,
}

/// Actionable inline annotation (code lens) attached to a source range.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IdeCodeLens {
    /// Source range anchoring the lens.
    pub range: IdeRange,
    /// Visible lens label.
    pub title: String,
    /// Optional command identifier executed when the lens is invoked.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub command: Option<String>,
    /// Serialized arguments passed to `command`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub arguments: Vec<String>,
}

/// Inline virtual hint anchored at a 1-based `(line, col)` source position.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IdeInlayHint {
    /// 1-based target line.
    pub line: u32,
    /// 1-based target column.
    pub col: u32,
    /// Visible hint text.
    pub label: String,
    /// Hint kind label (e.g. `"type"`, `"parameter"`, `"proof"`).
    pub kind: String,
}

/// Declared capabilities and World-1 identity advertised by an [`IdeSemanticProvider`].
#[expect(
    clippy::struct_excessive_bools,
    reason = "capability flags match the declared IDE provider contract"
)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IdeCapabilities {
    /// Name of the loaded specification package or entry module.
    pub spec_name: String,
    /// Hex-encoded World-1 canonical digest of the specification.
    pub world1_digest: String,
    /// Whether the specification declares a target grammar.
    pub has_grammar: bool,
    /// Name of the active target grammar, if any.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub grammar_name: Option<String>,
    /// Target document file extensions handled by this provider (lowercase, no leading `.`).
    #[serde(default)]
    pub extensions: Vec<String>,
    /// Whether a semantic diagnostics entrypoint (`[ide] diag`) is configured.
    pub has_diag: bool,
    /// Whether a symbol outline entrypoint (`[ide] symbols`) is configured.
    pub has_symbols: bool,
    /// Whether a reference graph entrypoint (`[ide] refs`) is configured.
    pub has_refs: bool,
    /// Whether a hover entrypoint (`[ide] hover`) is configured.
    pub has_hover: bool,
    /// Number of `law` declarations in the specification.
    pub law_count: usize,
    /// Number of `machine` declarations in the specification.
    pub machine_count: usize,
}

/// Semantic analysis output produced for a workspace or single-document snapshot.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct IdeSemanticOutput {
    /// Diagnostics emitted for the analyzed document(s).
    #[serde(default)]
    pub diagnostics: Vec<IdeDiagnostic>,
    /// Document or workspace symbols.
    #[serde(default)]
    pub symbols: Vec<IdeSymbol>,
    /// Directed use-to-definition reference edges.
    #[serde(default)]
    pub refs: Vec<IdeRef>,
    /// Declaration interface digests for early-cutoff change detection.
    #[serde(default)]
    pub interface_digests: BTreeMap<String, String>,
}

/// Failure returned by [`IdeSemanticProvider`] or [`IdeVerifyOverlayProvider`] operations.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error, Serialize, Deserialize)]
#[serde(tag = "kind", content = "detail", rename_all = "snake_case")]
pub enum IdeProviderError {
    /// The operation was cancelled via its [`CancelToken`].
    #[error("IDE provider operation cancelled")]
    Cancelled,
    /// Evaluation exceeded its configured step, fuel, or memory budget.
    #[error("IDE provider budget exceeded: {0}")]
    BudgetExceeded(String),
    /// The loaded specification or World-2 query failed or refused.
    #[error("IDE provider spec error: {0}")]
    SpecError(String),
    /// Evaluation stopped at a value that its declared type does not admit.
    #[error("IDE provider soundness fault: {0}")]
    SoundnessFault(String),
    /// The requested capability or entrypoint is not supported by this provider.
    #[error("IDE provider operation unsupported: {0}")]
    Unsupported(String),
}

/// Core semantic IDE provider boundary (`kayo:ide-provider@0.1.0`), decoupled from transport
/// (LSP, MCP, CLI, WASM).
pub trait IdeSemanticProvider: Send + Sync {
    /// Returns the static capabilities and World-1 identity of the loaded specification.
    fn capabilities(&self) -> IdeCapabilities;

    /// Analyzes the open document map `docs` (with optional focused document `focus_uri`).
    ///
    /// # Errors
    ///
    /// Returns [`IdeProviderError`] on cancellation, budget exhaustion, spec refusal, or
    /// unsupported configuration.
    fn analyze(
        &self,
        docs: &BTreeMap<String, String>,
        focus_uri: Option<&str>,
        cancel: &CancelToken,
    ) -> Result<IdeSemanticOutput, IdeProviderError>;

    /// Resolves hover markdown at 1-based `(line, col)` in `uri`.
    ///
    /// # Errors
    ///
    /// Returns [`IdeProviderError`] on cancellation, budget exhaustion, spec refusal, or
    /// unsupported hover entrypoint.
    fn hover(
        &self,
        docs: &BTreeMap<String, String>,
        uri: &str,
        line: u32,
        col: u32,
        cancel: &CancelToken,
    ) -> Result<Option<IdeHover>, IdeProviderError>;

    /// Evaluates a named World-2 query or pure function with JSON arguments.
    ///
    /// # Errors
    ///
    /// Returns [`IdeProviderError`] on cancellation, budget exhaustion, spec refusal, or
    /// unknown/unsupported query.
    fn eval_query(
        &self,
        query_name: &str,
        args: &[serde_json::Value],
        cancel: &CancelToken,
    ) -> Result<serde_json::Value, IdeProviderError>;
}

/// Request payload for ad-hoc law verification via [`IdeVerifyOverlayProvider::try_law`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TryLawRequest {
    /// Kayo `law` expression or declaration source to verify.
    pub law_expr: String,
    /// Optional solver resource limit override.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rlimit: Option<u32>,
}

/// Solver verdict returned by [`IdeVerifyOverlayProvider::try_law`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TryLawVerdict {
    /// Verdict status (`"proved"`, `"refuted"`, `"unknown"`, `"tool_error"`).
    pub status: String,
    /// Optional human-readable solver summary or diagnostic detail.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
    /// Optional concrete counterexample witness when refuted.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub counterexample: Option<String>,
}

/// Optional verification-overlay provider supplying proof code lenses, inlay hints, and ad-hoc
/// law verification on top of an [`IdeSemanticProvider`].
pub trait IdeVerifyOverlayProvider: Send + Sync {
    /// Returns proof or verification code lenses for `uri`.
    ///
    /// # Errors
    ///
    /// Returns [`IdeProviderError`] on cancellation, budget exhaustion, or verification failure.
    fn code_lenses(
        &self,
        uri: &str,
        text: &str,
        cancel: &CancelToken,
    ) -> Result<Vec<IdeCodeLens>, IdeProviderError>;

    /// Returns verification or inferred-type inlay hints for `uri`.
    ///
    /// # Errors
    ///
    /// Returns [`IdeProviderError`] on cancellation, budget exhaustion, or verification failure.
    fn inlay_hints(
        &self,
        uri: &str,
        text: &str,
        cancel: &CancelToken,
    ) -> Result<Vec<IdeInlayHint>, IdeProviderError>;

    /// Checks an ad-hoc `law` expression against the loaded specification.
    ///
    /// # Errors
    ///
    /// Returns [`IdeProviderError`] on cancellation, budget exhaustion, spec refusal, or
    /// unsupported solver.
    fn try_law(
        &self,
        request: &TryLawRequest,
        cancel: &CancelToken,
    ) -> Result<TryLawVerdict, IdeProviderError>;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::ide::IdeSeverity;

    fn sample_range() -> IdeRange {
        IdeRange {
            start_line: 1,
            start_col: 1,
            end_line: 1,
            end_col: 8,
        }
    }

    #[test]
    fn cancel_token_tracks_cancellation_and_generation_staleness() {
        let token = CancelToken::new();
        let peer = token.clone();
        assert!(!token.is_cancelled());
        assert_eq!(token.generation(), 0);
        let g0 = token.snapshot_gen();
        assert!(!peer.is_stale(g0));

        token.cancel();
        assert!(token.is_cancelled());
        assert!(peer.is_cancelled());
        assert_eq!(peer.generation(), 1);
        assert!(peer.is_stale(g0));

        let g1 = peer.snapshot_gen();
        assert!(!token.is_stale(g1));
        peer.cancel();
        assert_eq!(token.generation(), 2);
        assert!(token.is_stale(g1));
    }

    #[test]
    fn semantic_contract_dtos_roundtrip_json() {
        let caps = IdeCapabilities {
            spec_name: "toy-lang".to_owned(),
            world1_digest: "deadbeef".to_owned(),
            has_grammar: true,
            grammar_name: Some("ToyLang".to_owned()),
            extensions: vec!["toy".to_owned()],
            has_diag: true,
            has_symbols: true,
            has_refs: true,
            has_hover: true,
            law_count: 2,
            machine_count: 1,
        };
        let caps_json = serde_json::to_string(&caps).expect("serialize IdeCapabilities");
        let caps_back: IdeCapabilities =
            serde_json::from_str(&caps_json).expect("deserialize IdeCapabilities");
        assert_eq!(caps, caps_back);

        let related = IdeRelatedInfo {
            uri: Some("file:///a.toy".to_owned()),
            range: sample_range(),
            message: "first defined here".to_owned(),
        };
        let related_back: IdeRelatedInfo =
            serde_json::from_str(&serde_json::to_string(&related).expect("serialize related"))
                .expect("deserialize related");
        assert_eq!(related, related_back);

        let output = IdeSemanticOutput {
            diagnostics: vec![IdeDiagnostic {
                range: sample_range(),
                severity: IdeSeverity::Error,
                code: Some("dup-let".to_owned()),
                message: "duplicate binding".to_owned(),
                hint: Some("rename the binding".to_owned()),
                fix: None,
                related: Vec::new(),
            }],
            symbols: vec![IdeSymbol {
                name: "x".to_owned(),
                kind: "variable".to_owned(),
                range: sample_range(),
                selection_range: sample_range(),
            }],
            refs: vec![IdeRef {
                use_uri: None,
                use_range: sample_range(),
                def_uri: Some("file:///a.toy".to_owned()),
                def_range: sample_range(),
                name: Some("x".to_owned()),
                kind: Some("var".to_owned()),
            }],
            interface_digests: BTreeMap::from([("Value::check".to_owned(), "0123".to_owned())]),
        };
        let output_back: IdeSemanticOutput =
            serde_json::from_str(&serde_json::to_string(&output).expect("serialize output"))
                .expect("deserialize output");
        assert_eq!(output, output_back);
    }

    #[test]
    fn verify_overlay_and_error_dtos_roundtrip_json() {
        let lens = IdeCodeLens {
            range: sample_range(),
            title: "Proved".to_owned(),
            command: Some("kayo.showProof".to_owned()),
            arguments: vec!["law_a".to_owned()],
        };
        let lens_back: IdeCodeLens =
            serde_json::from_str(&serde_json::to_string(&lens).expect("serialize lens"))
                .expect("deserialize lens");
        assert_eq!(lens, lens_back);

        let hint = IdeInlayHint {
            line: 2,
            col: 5,
            label: ": Int".to_owned(),
            kind: "type".to_owned(),
        };
        let hint_back: IdeInlayHint =
            serde_json::from_str(&serde_json::to_string(&hint).expect("serialize hint"))
                .expect("deserialize hint");
        assert_eq!(hint, hint_back);

        let req = TryLawRequest {
            law_expr: "forall x: U8. x == x".to_owned(),
            rlimit: Some(100_000),
        };
        let req_back: TryLawRequest =
            serde_json::from_str(&serde_json::to_string(&req).expect("serialize TryLawRequest"))
                .expect("deserialize TryLawRequest");
        assert_eq!(req, req_back);

        let verdict = TryLawVerdict {
            status: "refuted".to_owned(),
            detail: Some("counterexample found".to_owned()),
            counterexample: Some("x = 0".to_owned()),
        };
        let verdict_back: TryLawVerdict = serde_json::from_str(
            &serde_json::to_string(&verdict).expect("serialize TryLawVerdict"),
        )
        .expect("deserialize TryLawVerdict");
        assert_eq!(verdict, verdict_back);

        let errs = [
            IdeProviderError::Cancelled,
            IdeProviderError::BudgetExceeded("step limit".to_owned()),
            IdeProviderError::SpecError("unknown-var".to_owned()),
            IdeProviderError::SoundnessFault("result of `f`".to_owned()),
            IdeProviderError::Unsupported("hover".to_owned()),
        ];
        for err in errs {
            let back: IdeProviderError =
                serde_json::from_str(&serde_json::to_string(&err).expect("serialize error"))
                    .expect("deserialize error");
            assert_eq!(err, back);
        }
    }
}
