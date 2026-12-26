#![forbid(unsafe_code)]
//! Differential comparison harness and leg runners for `kayo-lang`.
//!
//! Every backend leg (`core-eval`, `symbolic`, `native`, `lean`, `tooling`, `kore-lean`) is evaluated against a
//! single canonical `kayo-val/1` outcome representation, with explicit anti-shortcut structural gates
//! and separation between shared frontend static refusals and backend runtime execution so stubs
//! never masquerade as passing tests.

use crate::lang::core_ir::{TestDecl, TypeExpr};
use crate::lang::backend::lean::{LeanClosingPolicy, batch_source, single_source};
use crate::lang::backend::native::{
    NativeBackend, NativeEmitReport, check_native_idents, emit_batch_native_lib_with_limits,
    emit_shard_lib,
};
use crate::lang::backend::symbolic::decode::{Decoded, decode_final};
use crate::lang::backend::symbolic::{KoreProfile, SymbolicBackend, emit_validated_kore};
use crate::lang::backend::tooling::ToolingBackend;
use crate::lang::backend::Backend as _;
use crate::lang::check::check_and_elaborate;
use crate::lang::core_eval::{
    EvalOutcome, NormativeLimits, Val, eval_program_with_limits, eval_test_with_limits,
    eval_wasm_hook_runtime,
};
use crate::lang::core_ir::{CoreProgram, CoreTy, IntWidth, MachineRef};
use crate::lang::corpus::CorpusSource;
use crate::lang::parser::parse_program;
use crate::lang::span::LangError;
use crate::lang::u256::KayoU256;
use crate::lang::val::EvalFlow;
use kayo_hooks::{SmallInt, WasmHookRuntime};
use kayo_kore::{Pattern, parse_definition, parse_pattern, validate_definition, validate_pattern};
use kayo_symbolic::{
    ExecutionBudget, ExternalHookRegistry, ExternalHookValue, NativeSymbolicEngine, RunRequest,
    RuntimeConfig, SymbolicEngine as _,
};
use kayo_telemetry::NullTelemetrySink;
use kayo_verify::{Determination, Judged, VerdictKind};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::io::{BufRead as _, BufReader};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
/// Default wall-clock limit for vector and object KORE runs.
pub const KORE_LEAN_TIMEOUT_SECS: u64 = 180;

pub use crate::lang::adapter_proto::{
    AdapterFrameRequest, AdapterFrameResponse, KAYO_ADAPTER_PROTOCOL, handle_adapter_request,
};

/// Differential evaluator leg under comparison.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CompareLeg {
    /// `A1`: Sealed Core-IR reference interpreter (`core_eval`).
    CoreEval,
    /// `A2`: `SymbolicLayer` KORE emission + real `kayo-symbolic` execution.
    Symbolic,
    /// `A3`: `NativeLayer` `#![no_std]` Rust emission + `rustc` compile & execute.
    Native,
    /// `A4`: `LeanLayer` zero-`sorry` Lean 4 emission + structural/kernel check.
    Lean,
    /// `A5`: `ToolingLayer` `TextMate` / Tree-sitter / `unparse` validation.
    Tooling,
    /// `A6`: strict-expression `KAYO-SPEC` executed by the kernel-checked `kore-lean` interpreter.
    KoreLean,
}

impl CompareLeg {
    /// Execution order shared by every audit.
    pub const CANONICAL: [Self; 5] = [
        Self::CoreEval,
        Self::Native,
        Self::Symbolic,
        Self::KoreLean,
        Self::Lean,
    ];

    /// All standard backend comparison legs (excluding the reference `CoreEval`).
    pub const ALL_BACKENDS: [Self; 5] = [
        Self::Symbolic,
        Self::Native,
        Self::Lean,
        Self::Tooling,
        Self::KoreLean,
    ];

    /// Stable kebab-case identifier for CLI and JSON output.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CoreEval => "core-eval",
            Self::Symbolic => "symbolic",
            Self::Native => "native",
            Self::Lean => "lean",
            Self::Tooling => "tooling",
            Self::KoreLean => "kore-lean",
        }
    }

    /// Parse a leg identifier from CLI text.
    ///
    /// # Errors
    ///
    /// Returns an error string on an unrecognized leg name.
    pub fn parse_name(s: &str) -> Result<Self, String> {
        match s.trim() {
            "core-eval" | "core_eval" | "a1" => Ok(Self::CoreEval),
            "symbolic" | "a2" => Ok(Self::Symbolic),
            "native" | "rust" | "a3" => Ok(Self::Native),
            "lean" | "lean4" | "a4" => Ok(Self::Lean),
            "tooling" | "a5" => Ok(Self::Tooling),
            "kore-lean" | "korelean" | "kore_lean" | "a6" => Ok(Self::KoreLean),
            other => Err(format!(
                "unknown compare leg `{other}` (expected core-eval, symbolic, native, lean, tooling, kore-lean)"
            )),
        }
    }
}

/// Whether a refusal happened in the shared static checker or during runtime evaluation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum RefusalPhase {
    /// Rejected statically during parse or `A1` elaboration.
    Static,
    /// Rejected dynamically during execution (e.g., `int-underflow`, `assertion-failed`).
    Runtime,
}

/// Why a requested comparison has no execution evidence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, thiserror::Error)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum NotRunReason {
    /// No cases were available for execution.
    #[error("0 cases")]
    NoCases,
    /// Omitted from the flow configuration.
    #[error("disabled by manifest [[subject]]")]
    DisabledByManifest,
    /// Omitted from the explicit leg list.
    #[error("disabled by --legs")]
    DisabledByCli,
    /// Only the reference was requested.
    #[error("disabled by --fast")]
    FastMode,
    /// Required executable could not be found.
    #[error("toolchain missing ({tool})")]
    ToolchainMissing {
        /// Executable name.
        tool: String,
    },
    /// Detected toolchain does not match the repository pin.
    #[error("toolchain mismatch (expected {want}, detected {got})")]
    ToolchainMismatch {
        /// Pinned version.
        want: String,
        /// Detected version.
        got: String,
    },
}

/// Canonical `kayo-val/1` outcome shared across every leg.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum CanonicalOutcome {
    /// Normal termination with canonical value rendering.
    Finished {
        /// Canonical `kayo-val/1` value representation.
        value: String,
    },
    /// Canonical refusal with refusal reason code.
    Refused {
        /// Canonical refusal code.
        code: String,
        /// Static vs runtime refusal phase.
        phase: RefusalPhase,
    },
    /// Honest coverage gap (not counted as agreement!).
    Incomplete {
        /// Structured reason explaining what is not yet lowered or verified.
        reason: String,
    },
    /// Unexpected compiler/runtime error or crash.
    Error {
        /// Diagnostic message.
        message: String,
    },
    /// The run contradicts what the checker established, as in [`EvalOutcome::SoundnessFault`].
    /// It is a defect of Kayo, and no comparison, pin, or declared gap accepts it.
    SoundnessFault {
        /// Which check failed.
        reason: String,
    },
    /// Leg is not applicable to this program (e.g., `tooling` on a spec with no `grammar`).
    NotApplicable,
    /// No execution was attempted.
    NotRun {
        /// Reason for skipping execution.
        reason: NotRunReason,
    },
}

impl CanonicalOutcome {
    /// Whether execution reached a value or a refusal.
    #[must_use]
    pub const fn is_completed(&self) -> bool {
        matches!(self, Self::Finished { .. } | Self::Refused { .. })
    }

    /// The reason of a [`CanonicalOutcome::SoundnessFault`].
    #[must_use]
    pub fn soundness_fault(&self) -> Option<&str> {
        match self {
            Self::SoundnessFault { reason } => Some(reason),
            Self::Finished { .. }
            | Self::Refused { .. }
            | Self::Incomplete { .. }
            | Self::Error { .. }
            | Self::NotApplicable
            | Self::NotRun { .. } => None,
        }
    }
}

/// Compares two leg outcomes as independent evidence, without favouring either side.
///
/// Only completed outcomes decide: equal ones hold, and different ones (including a static and a
/// runtime refusal with the same code) do not. A soundness fault on either side does not hold, also
/// against an equal fault. Every other pair is [`Determination::Inconclusive`], also when both legs
/// stopped for the same reason.
#[must_use]
pub fn compare_outcomes(left: &CanonicalOutcome, right: &CanonicalOutcome) -> Determination {
    if left.soundness_fault().is_some() || right.soundness_fault().is_some() {
        Determination::DoesNotHold
    } else if !left.is_completed() || !right.is_completed() {
        Determination::Inconclusive
    } else if left == right {
        Determination::Holds
    } else {
        Determination::DoesNotHold
    }
}

/// Outcomes of running one leg twice on the same input.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NondeterminismProbe {
    /// Outcome of the first run.
    pub first: CanonicalOutcome,
    /// Outcome of the second run.
    pub second: CanonicalOutcome,
}

impl NondeterminismProbe {
    /// Calls `run` twice. `run` must evaluate the leg each time instead of reading a cache.
    #[must_use]
    pub fn run(mut run: impl FnMut() -> CanonicalOutcome) -> Self {
        Self {
            first: run(),
            second: run(),
        }
    }

    /// Runs `leg` twice on `core`.
    #[must_use]
    pub fn run_core_leg(
        leg: CompareLeg,
        core: &CoreProgram,
        wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
        limits: NormativeLimits,
    ) -> Self {
        Self::run(|| evaluate_core_leg_with_timeout(leg, core, wasm_hooks, None, limits, true))
    }

    /// Whether the leg is deterministic on this input, as decided by [`compare_outcomes`].
    #[must_use]
    pub fn determination(&self) -> Determination {
        compare_outcomes(&self.first, &self.second)
    }
}

/// Verdict for a single `(program, leg)` pair compared against the `core-eval` reference.
///
/// The variants carry the evidence of a [`Determination`]; see [`LegVerdict::determination`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "kebab-case")]
pub enum LegVerdict {
    /// Runtime execution result (or runtime refusal) matches reference bit-for-bit.
    Agree,
    /// Shared static refusal matches reference (tracked separately from runtime execution!).
    StaticRefusalAgree,
    /// Leg produced the exact incomplete outcome declared by the case's `gap` pin.
    GapAgree,
    /// Leg honestly reported an unimplemented/stubbed coverage gap.
    Incomplete {
        /// Gap reason identifier.
        reason: String,
    },
    /// Hard mismatch between leg output and reference oracle!
    Disagree {
        /// Reference outcome.
        expected: CanonicalOutcome,
        /// Leg outcome.
        actual: CanonicalOutcome,
    },
    /// Unexpected leg crash or compiler failure.
    Error {
        /// Diagnostic message.
        message: String,
    },
    /// The leg or its reference ended in [`CanonicalOutcome::SoundnessFault`].
    SoundnessFault {
        /// Which check failed.
        reason: String,
    },
    /// Leg does not apply to this program.
    NotApplicable,
    /// No execution was attempted.
    NotRun {
        /// Reason for skipping execution.
        reason: NotRunReason,
    },
}

impl LegVerdict {
    /// Grades this verdict: skipped legs are [`VerdictKind::NotEvaluated`], and crashes and missing
    /// toolchains are [`VerdictKind::ToolError`].
    #[must_use]
    pub const fn kind(&self) -> VerdictKind {
        match self {
            Self::Agree | Self::StaticRefusalAgree => VerdictKind::Pass,
            Self::Disagree { .. } | Self::SoundnessFault { .. } => VerdictKind::Fail,
            Self::Incomplete { .. } | Self::GapAgree => VerdictKind::Inconclusive,
            Self::Error { .. }
            | Self::NotRun {
                reason:
                    NotRunReason::ToolchainMissing { .. } | NotRunReason::ToolchainMismatch { .. },
            } => VerdictKind::ToolError,
            Self::NotApplicable | Self::NotRun { .. } => VerdictKind::NotEvaluated,
        }
    }

    /// The determination this verdict is evidence for.
    #[must_use]
    pub const fn determination(&self) -> Determination {
        self.kind().to_determination()
    }
}

impl Judged for LegVerdict {
    fn verdict_kind(&self) -> VerdictKind {
        self.kind()
    }
}

impl From<&LegVerdict> for Determination {
    fn from(verdict: &LegVerdict) -> Self {
        verdict.determination()
    }
}

/// Per-case comparison result across all requested legs.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CaseCompareResult {
    /// Case identifier (file stem).
    pub id: String,
    /// Source file path.
    pub path: PathBuf,
    /// Reference outcome from `core-eval`.
    pub reference: CanonicalOutcome,
    /// Verdict per requested leg.
    pub legs: BTreeMap<String, LegVerdict>,
}

/// Aggregate scoreboard for one leg across a suite of cases.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct LegSummary {
    /// Runtime execution cases agreeing bit-for-bit with reference.
    pub runtime_agree: usize,
    /// Total runtime-executable cases (valid specs + runtime refusals).
    pub runtime_total: usize,
    /// Static refusal cases matching reference (separated so backend scores aren't inflated).
    pub static_refusal_agree: usize,
    /// Cases honestly marked `Incomplete`.
    pub incomplete: usize,
    /// Hard disagreements (bugs or broken lowering), including soundness faults.
    pub disagree: usize,
    /// Unexpected errors/crashes.
    pub error: usize,
    /// Not-applicable cases (e.g., `tooling` without `grammar`).
    pub not_applicable: usize,
    /// Cases skipped before execution.
    pub not_run: usize,
    /// Breakdown of `Incomplete` counts by reason (highest-leverage hill-climb targets!).
    pub blockers: BTreeMap<String, usize>,
}

/// Complete differential comparison report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompareReport {
    /// Ordered per-case comparison results.
    pub cases: Vec<CaseCompareResult>,
    /// Per-leg aggregate scoreboard.
    pub summaries: BTreeMap<String, LegSummary>,
}

impl CompareReport {
    /// Returns `true` if there are zero hard disagreements and zero unexpected errors across all legs.
    #[must_use]
    pub fn is_consistent(&self) -> bool {
        self.summaries
            .values()
            .all(|s| s.disagree == 0 && s.error == 0)
    }

    /// Render a concise human-readable scoreboard.
    #[must_use]
    pub fn render_text(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "kayo-lang differential scoreboard ({} cases):",
            self.cases.len()
        );
        for (leg, sum) in &self.summaries {
            let _ = writeln!(
                out,
                "  {leg:<10} runtime: {:>2}/{:<2} | static-refusal: {:>2} | incomplete: {:>2} | not run: {} | disagree: {} | error: {}",
                sum.runtime_agree,
                sum.runtime_total,
                sum.static_refusal_agree,
                sum.incomplete,
                sum.not_run,
                sum.disagree,
                sum.error
            );
            for (reason, count) in &sum.blockers {
                let _ = writeln!(out, "             blocker: {reason} ({count})");
            }
        }
        for case in &self.cases {
            for (leg, verdict) in &case.legs {
                match verdict {
                    LegVerdict::Disagree { expected, actual } => {
                        let _ = writeln!(
                            out,
                            "  DISAGREE [{leg}] {}: expected={expected:?} actual={actual:?}",
                            case.id
                        );
                    }
                    LegVerdict::Error { message } => {
                        let _ = writeln!(out, "  ERROR    [{leg}] {}: {message}", case.id);
                    }
                    LegVerdict::SoundnessFault { reason } => {
                        let _ = writeln!(out, "  FAULT    [{leg}] {}: {reason}", case.id);
                    }
                    LegVerdict::Agree
                    | LegVerdict::StaticRefusalAgree
                    | LegVerdict::GapAgree
                    | LegVerdict::Incomplete { .. }
                    | LegVerdict::NotApplicable
                    | LegVerdict::NotRun { .. } => {}
                }
            }
        }
        out
    }
}

pub use kayo_lang_core::lang::canonical::{
    canonicalize_val, canonicalize_val_for, canonicalize_val_typed, escape_canonical_str,
};

/// Validate a live `core_eval` [`Val`] against an expected [`CoreTy`] (enforcing exact integer
/// width tags and structural type agreement).
///
/// # Errors
/// Returns a human-readable mismatch description if `val` does not inhabit `ty`.
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive Val vs CoreTy structural and integer-width check"
)]
pub fn check_val_against_ty(val: &Val, ty: &CoreTy) -> Result<(), String> {
    match ty {
        CoreTy::TypeParam(_) | CoreTy::Nat(_) => Ok(()),
        CoreTy::Unit => matches!(val, Val::Unit)
            .then_some(())
            .ok_or_else(|| format!("expected Unit, got {}", canonicalize_val_typed(val))),
        CoreTy::Bool => matches!(val, Val::Bool(_))
            .then_some(())
            .ok_or_else(|| format!("expected Bool, got {}", canonicalize_val_typed(val))),
        CoreTy::Str => matches!(val, Val::Str(_))
            .then_some(())
            .ok_or_else(|| format!("expected Str, got {}", canonicalize_val_typed(val))),
        CoreTy::Bytes => matches!(val, Val::Bytes(_))
            .then_some(())
            .ok_or_else(|| format!("expected Bytes, got {}", canonicalize_val_typed(val))),
        CoreTy::Float(crate::lang::core_ir::FloatWidth::F32) => matches!(val, Val::F32(_))
            .then_some(())
            .ok_or_else(|| format!("expected F32, got {}", canonicalize_val_typed(val))),
        CoreTy::Float(crate::lang::core_ir::FloatWidth::F64) => matches!(val, Val::F64(_))
            .then_some(())
            .ok_or_else(|| format!("expected F64, got {}", canonicalize_val_typed(val))),
        CoreTy::Int(expected_w) => match (expected_w, val) {
            (IntWidth::Int, Val::Z(_) | Val::Int(IntWidth::Int, _))
            | (IntWidth::U256, Val::U256(_)) => Ok(()),
            (IntWidth::U8, Val::Int(IntWidth::U8, n)) if (0..=i128::from(u8::MAX)).contains(n) => {
                Ok(())
            }
            (IntWidth::U16, Val::Int(IntWidth::U16, n))
                if (0..=i128::from(u16::MAX)).contains(n) =>
            {
                Ok(())
            }
            (IntWidth::U32, Val::Int(IntWidth::U32, n))
                if (0..=i128::from(u32::MAX)).contains(n) =>
            {
                Ok(())
            }
            (IntWidth::U64, Val::Int(IntWidth::U64, n))
                if (0..=i128::from(u64::MAX)).contains(n) =>
            {
                Ok(())
            }
            (IntWidth::I64, Val::Int(IntWidth::I64, n))
                if (i128::from(i64::MIN)..=i128::from(i64::MAX)).contains(n) =>
            {
                Ok(())
            }
            _ => Err(format!(
                "expected {expected_w:?}, got {}",
                canonicalize_val_typed(val)
            )),
        },
        CoreTy::Pair(a, b) => match val {
            Val::Tuple(va, vb) => {
                check_val_against_ty(va, a)?;
                check_val_against_ty(vb, b)
            }
            _ => Err(format!("expected Pair, got {}", canonicalize_val_typed(val))),
        },
        CoreTy::List(elem) => match val {
            Val::List(xs) => {
                for x in xs {
                    check_val_against_ty(x, elem)?;
                }
                Ok(())
            }
            _ => Err(format!("expected List, got {}", canonicalize_val_typed(val))),
        },
        CoreTy::Option(inner) => match val {
            Val::None => Ok(()),
            Val::Some(v) => check_val_against_ty(v, inner),
            _ => Err(format!(
                "expected Option, got {}",
                canonicalize_val_typed(val)
            )),
        },
        CoreTy::Result(ok_ty, err_ty) => match val {
            Val::Ok(v) => check_val_against_ty(v, ok_ty),
            Val::Err(v) => check_val_against_ty(v, err_ty),
            _ => Err(format!(
                "expected Result, got {}",
                canonicalize_val_typed(val)
            )),
        },
        CoreTy::Map(k_ty, v_ty) => match val {
            Val::Map(entries) => {
                for (k, v) in entries.iter() {
                    check_val_against_ty(k, k_ty)?;
                    check_val_against_ty(v, v_ty)?;
                }
                Ok(())
            }
            _ => Err(format!("expected Map, got {}", canonicalize_val_typed(val))),
        },
        CoreTy::Set(elem) => match val {
            Val::Set(xs) => {
                for x in xs.iter() {
                    check_val_against_ty(x, elem)?;
                }
                Ok(())
            }
            _ => Err(format!("expected Set, got {}", canonicalize_val_typed(val))),
        },
        CoreTy::Struct(name, _) => match val {
            Val::Struct(sv) if &sv.name == name || name == "Tapes" => {
                Ok(())
            }
            _ => Err(format!(
                "expected Struct({name}), got {}",
                canonicalize_val_typed(val)
            )),
        },
        CoreTy::Tapes(_) => match val {
            Val::Struct(_) => Ok(()),
            _ => Err(format!(
                "expected Tapes struct, got {}",
                canonicalize_val_typed(val)
            )),
        },
        CoreTy::Enum(name, _) => match val {
            _ if val.variant_path().is_some_and(|(e, _)| e == name) => Ok(()),
            _ => Err(format!(
                "expected Enum({name}), got {}",
                canonicalize_val_typed(val)
            )),
        },
        CoreTy::MachineState(MachineRef { name: m, .. }) => match val {
            Val::Unit => Ok(()),
            _ if val
                .variant_path()
                .is_some_and(|(e, _)| e == m || e == format!("{m}__State")) =>
            {
                Ok(())
            }
            _ => Err(format!(
                "expected MachineState({m}), got {}",
                canonicalize_val_typed(val)
            )),
        },
        CoreTy::Trace(machine_ref @ MachineRef { name: m, .. }) => match val {
            Val::List(steps) => {
                let step_ty = CoreTy::Step(machine_ref.clone());
                for s in steps {
                    check_val_against_ty(s, &step_ty)?;
                }
                Ok(())
            }
            _ => Err(format!(
                "expected Trace<{m}>, got {}",
                canonicalize_val_typed(val)
            )),
        },
        CoreTy::Step(MachineRef { name: m, .. }) => match val {
            Val::Step(step) if &step.machine == m => Ok(()),
            _ => Err(format!(
                "expected Step<{m}>, got {}",
                canonicalize_val_typed(val)
            )),
        },
    }
}

#[derive(Debug)]
enum CanonVal {
    Unit,
    Bool,
    Int(String),
    Str,
    Bytes,
    None,
    Some(Box<Self>),
    Ok(Box<Self>),
    Err(Box<Self>),
    Tuple(Box<Self>, Box<Self>),
    List(Vec<Self>),
    Map(Vec<(Self, Self)>),
    Set(Vec<Self>),
    Struct(String),
    Ctor(String),
    Step(String),
    F32,
    F64,
}

struct CanonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> CanonParser<'a> {
    fn new(s: &'a str) -> Self {
        Self {
            bytes: s.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn rest(&self) -> &'a str {
        std::str::from_utf8(&self.bytes[self.pos..]).unwrap_or("")
    }

    fn consume_lit(&mut self, lit: &str) -> bool {
        self.skip_ws();
        if self.rest().starts_with(lit) {
            self.pos += lit.len();
            true
        } else {
            false
        }
    }

    fn expect_lit(&mut self, lit: &str) -> Result<(), String> {
        if self.consume_lit(lit) {
            Ok(())
        } else {
            Err(format!("expected `{lit}` near `{}`", self.preview()))
        }
    }

    fn preview(&self) -> String {
        self.rest().chars().take(24).collect()
    }

    fn take_ident(&mut self) -> Result<String, String> {
        self.skip_ws();
        let start = self.pos;
        while self.pos < self.bytes.len()
            && (self.bytes[self.pos].is_ascii_alphanumeric() || self.bytes[self.pos] == b'_')
        {
            self.pos += 1;
        }
        if self.pos == start {
            return Err(format!("expected identifier near `{}`", self.preview()));
        }
        Ok(std::str::from_utf8(&self.bytes[start..self.pos])
            .unwrap_or("")
            .to_owned())
    }

    fn parse_str_lit(&mut self) -> Result<(), String> {
        self.expect_lit("\"")?;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if b == b'\\' {
                if self.pos < self.bytes.len() {
                    self.pos += 1;
                }
            } else if b == b'"' {
                return Ok(());
            }
        }
        Err("unterminated string literal".to_owned())
    }

    #[expect(clippy::too_many_lines, reason = "recursive descent parser for all kayo-val/1 heads")]
    fn parse_val(&mut self) -> Result<CanonVal, String> {
        self.skip_ws();
        let head = self.take_ident()?;
        match head.as_str() {
            "unit" => Ok(CanonVal::Unit),
            "none" => Ok(CanonVal::None),
            "bool" => {
                self.expect_lit("(")?;
                if !(self.consume_lit("true") || self.consume_lit("false")) {
                    return Err(format!("invalid bool payload near `{}`", self.preview()));
                }
                self.expect_lit(")")?;
                Ok(CanonVal::Bool)
            }
            "int" => {
                self.expect_lit("(")?;
                self.skip_ws();
                let start = self.pos;
                if self.pos < self.bytes.len() && self.bytes[self.pos] == b'-' {
                    self.pos += 1;
                }
                let digits_start = self.pos;
                while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
                if self.pos == digits_start {
                    return Err(format!("invalid int payload near `{}`", self.preview()));
                }
                let raw = std::str::from_utf8(&self.bytes[start..self.pos])
                    .unwrap_or("")
                    .to_owned();
                self.expect_lit(")")?;
                Ok(CanonVal::Int(raw))
            }
            "f32" => {
                self.expect_lit("(0x")?;
                let start = self.pos;
                while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_hexdigit() {
                    self.pos += 1;
                }
                if self.pos - start != 8 {
                    return Err(format!("invalid f32 payload near `{}`", self.preview()));
                }
                self.expect_lit(")")?;
                Ok(CanonVal::F32)
            }
            "f64" => {
                self.expect_lit("(0x")?;
                let start = self.pos;
                while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_hexdigit() {
                    self.pos += 1;
                }
                if self.pos - start != 16 {
                    return Err(format!("invalid f64 payload near `{}`", self.preview()));
                }
                self.expect_lit(")")?;
                Ok(CanonVal::F64)
            }
            "str" => {
                self.expect_lit("(")?;
                self.parse_str_lit()?;
                self.expect_lit(")")?;
                Ok(CanonVal::Str)
            }
            "bytes" => {
                self.expect_lit("([")?;
                if !self.consume_lit("])") {
                    loop {
                        self.skip_ws();
                        let start = self.pos;
                        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                            self.pos += 1;
                        }
                        if self.pos == start {
                            return Err(format!("invalid byte near `{}`", self.preview()));
                        }
                        if self.consume_lit(",") {
                            continue;
                        }
                        self.expect_lit("])")?;
                        break;
                    }
                }
                Ok(CanonVal::Bytes)
            }
            "some" => {
                self.expect_lit("(")?;
                let v = self.parse_val()?;
                self.expect_lit(")")?;
                Ok(CanonVal::Some(Box::new(v)))
            }
            "ok" => {
                self.expect_lit("(")?;
                let v = self.parse_val()?;
                self.expect_lit(")")?;
                Ok(CanonVal::Ok(Box::new(v)))
            }
            "err" => {
                self.expect_lit("(")?;
                let v = self.parse_val()?;
                self.expect_lit(")")?;
                Ok(CanonVal::Err(Box::new(v)))
            }
            "tuple" => {
                self.expect_lit("(")?;
                let a = self.parse_val()?;
                self.expect_lit(",")?;
                let b = self.parse_val()?;
                self.expect_lit(")")?;
                Ok(CanonVal::Tuple(Box::new(a), Box::new(b)))
            }
            "list" => {
                self.expect_lit("([")?;
                let mut items = Vec::new();
                if !self.consume_lit("])") {
                    loop {
                        items.push(self.parse_val()?);
                        if self.consume_lit(",") {
                            continue;
                        }
                        self.expect_lit("])")?;
                        break;
                    }
                }
                Ok(CanonVal::List(items))
            }
            "map" => {
                self.expect_lit("({")?;
                let mut items = Vec::new();
                if !self.consume_lit("})") {
                    loop {
                        let k = self.parse_val()?;
                        self.expect_lit("=>")?;
                        let v = self.parse_val()?;
                        items.push((k, v));
                        if self.consume_lit(",") {
                            continue;
                        }
                        self.expect_lit("})")?;
                        break;
                    }
                }
                Ok(CanonVal::Map(items))
            }
            "set" => {
                self.expect_lit("({")?;
                let mut items = Vec::new();
                if !self.consume_lit("})") {
                    loop {
                        items.push(self.parse_val()?);
                        if self.consume_lit(",") {
                            continue;
                        }
                        self.expect_lit("})")?;
                        break;
                    }
                }
                Ok(CanonVal::Set(items))
            }
            "struct" => {
                self.expect_lit("(")?;
                let name = self.take_ident()?;
                self.parse_brace_fields()?;
                self.expect_lit(")")?;
                Ok(CanonVal::Struct(name))
            }
            "ctor" => {
                self.expect_lit("(")?;
                let enum_name = self.take_ident()?;
                self.expect_lit("::")?;
                let _variant = self.take_ident()?;
                if self.consume_lit("(") && !self.consume_lit(")") {
                    loop {
                        let _ = self.parse_val()?;
                        if self.consume_lit(",") {
                            continue;
                        }
                        self.expect_lit(")")?;
                        break;
                    }
                }
                self.expect_lit(")")?;
                Ok(CanonVal::Ctor(enum_name))
            }
            "ctor_struct" => {
                self.expect_lit("(")?;
                let enum_name = self.take_ident()?;
                self.expect_lit("::")?;
                let _variant = self.take_ident()?;
                self.parse_brace_fields()?;
                self.expect_lit(")")?;
                Ok(CanonVal::Ctor(enum_name))
            }
            "step" => {
                self.expect_lit("(")?;
                let machine = self.take_ident()?;
                self.expect_lit(",")?;
                self.expect_lit("state=")?;
                let _ = self.parse_val()?;
                self.expect_lit(",")?;
                self.expect_lit("tapes=")?;
                self.parse_brace_fields()?;
                self.expect_lit(",")?;
                self.expect_lit("event=")?;
                let _ = self.parse_val()?;
                self.expect_lit(")")?;
                Ok(CanonVal::Step(machine))
            }
            other => Err(format!("unexpected canonical value head `{other}`")),
        }
    }

    fn parse_brace_fields(&mut self) -> Result<(), String> {
        self.expect_lit("{")?;
        if !self.consume_lit("}") {
            loop {
                let _field = self.take_ident()?;
                self.expect_lit(":")?;
                let _val = self.parse_val()?;
                if self.consume_lit(",") {
                    continue;
                }
                self.expect_lit("}")?;
                break;
            }
        }
        Ok(())
    }
}

fn check_int_range(raw: &str, w: IntWidth) -> Result<(), String> {
    match w {
        IntWidth::Int => Ok(()),
        IntWidth::U256 => {
            if raw.starts_with('-') || KayoU256::from_str_radix(raw, 10).is_none() {
                Err(format!("integer `{raw}` out of range for U256"))
            } else {
                Ok(())
            }
        }
        IntWidth::U8 => raw
            .parse::<u8>()
            .map(|_| ())
            .map_err(|_| format!("integer `{raw}` out of range for U8")),
        IntWidth::U16 => raw
            .parse::<u16>()
            .map(|_| ())
            .map_err(|_| format!("integer `{raw}` out of range for U16")),
        IntWidth::U32 => raw
            .parse::<u32>()
            .map(|_| ())
            .map_err(|_| format!("integer `{raw}` out of range for U32")),
        IntWidth::U64 => raw
            .parse::<u64>()
            .map(|_| ())
            .map_err(|_| format!("integer `{raw}` out of range for U64")),
        IntWidth::I64 => raw
            .parse::<i64>()
            .map(|_| ())
            .map_err(|_| format!("integer `{raw}` out of range for I64")),
    }
}

#[expect(clippy::too_many_lines, reason = "exhaustive CanonVal vs CoreTy check")]
fn check_canon_val_against_ty(val: &CanonVal, ty: &CoreTy) -> Result<(), String> {
    match ty {
        CoreTy::TypeParam(_) | CoreTy::Nat(_) => Ok(()),
        CoreTy::Unit => matches!(val, CanonVal::Unit)
            .then_some(())
            .ok_or_else(|| format!("expected Unit, got {val:?}")),
        CoreTy::Bool => matches!(val, CanonVal::Bool)
            .then_some(())
            .ok_or_else(|| format!("expected Bool, got {val:?}")),
        CoreTy::Str => matches!(val, CanonVal::Str)
            .then_some(())
            .ok_or_else(|| format!("expected Str, got {val:?}")),
        CoreTy::Bytes => matches!(val, CanonVal::Bytes)
            .then_some(())
            .ok_or_else(|| format!("expected Bytes, got {val:?}")),
        CoreTy::Int(w) => match val {
            CanonVal::Int(raw) => check_int_range(raw, *w),
            _ => Err(format!("expected {w:?}, got {val:?}")),
        },
        CoreTy::Float(crate::lang::core_ir::FloatWidth::F32) => matches!(val, CanonVal::F32)
            .then_some(())
            .ok_or_else(|| format!("expected F32, got {val:?}")),
        CoreTy::Float(crate::lang::core_ir::FloatWidth::F64) => matches!(val, CanonVal::F64)
            .then_some(())
            .ok_or_else(|| format!("expected F64, got {val:?}")),
        CoreTy::Pair(a, b) => match val {
            CanonVal::Tuple(va, vb) => {
                check_canon_val_against_ty(va, a)?;
                check_canon_val_against_ty(vb, b)
            }
            _ => Err(format!("expected Pair, got {val:?}")),
        },
        CoreTy::List(elem) => match val {
            CanonVal::List(xs) => {
                for x in xs {
                    check_canon_val_against_ty(x, elem)?;
                }
                Ok(())
            }
            _ => Err(format!("expected List, got {val:?}")),
        },
        CoreTy::Option(inner) => match val {
            CanonVal::None => Ok(()),
            CanonVal::Some(v) => check_canon_val_against_ty(v, inner),
            _ => Err(format!("expected Option, got {val:?}")),
        },
        CoreTy::Result(ok_ty, err_ty) => match val {
            CanonVal::Ok(v) => check_canon_val_against_ty(v, ok_ty),
            CanonVal::Err(v) => check_canon_val_against_ty(v, err_ty),
            _ => Err(format!("expected Result, got {val:?}")),
        },
        CoreTy::Map(k_ty, v_ty) => match val {
            CanonVal::Map(entries) => {
                for (k, v) in entries {
                    check_canon_val_against_ty(k, k_ty)?;
                    check_canon_val_against_ty(v, v_ty)?;
                }
                Ok(())
            }
            _ => Err(format!("expected Map, got {val:?}")),
        },
        CoreTy::Set(elem) => match val {
            CanonVal::Set(xs) => {
                for x in xs {
                    check_canon_val_against_ty(x, elem)?;
                }
                Ok(())
            }
            _ => Err(format!("expected Set, got {val:?}")),
        },
        CoreTy::Struct(name, _) => match val {
            CanonVal::Struct(n) if n == name || name == "Tapes" => Ok(()),
            _ => Err(format!("expected Struct({name}), got {val:?}")),
        },
        CoreTy::Tapes(_) => match val {
            CanonVal::Struct(_) => Ok(()),
            _ => Err(format!("expected Tapes struct, got {val:?}")),
        },
        CoreTy::Enum(name, _) => match val {
            CanonVal::Ctor(e) if e == name => Ok(()),
            _ => Err(format!("expected Enum({name}), got {val:?}")),
        },
        CoreTy::MachineState(MachineRef { name: m, .. }) => match val {
            CanonVal::Unit => Ok(()),
            CanonVal::Ctor(e) if e == m || e == &format!("{m}__State") => Ok(()),
            _ => Err(format!("expected MachineState({m}), got {val:?}")),
        },
        CoreTy::Trace(machine_ref @ MachineRef { name: m, .. }) => match val {
            CanonVal::List(steps) => {
                let step_ty = CoreTy::Step(machine_ref.clone());
                for s in steps {
                    check_canon_val_against_ty(s, &step_ty)?;
                }
                Ok(())
            }
            _ => Err(format!("expected Trace<{m}>, got {val:?}")),
        },
        CoreTy::Step(MachineRef { name: m, .. }) => match val {
            CanonVal::Step(machine) if machine == m => Ok(()),
            _ => Err(format!("expected Step<{m}>, got {val:?}")),
        },
    }
}

/// Parse and type-check a canonical `kayo-val/1` leg output string against `ty` (including exact
/// integer bit-width range bounds).
///
/// # Errors
/// Returns a mismatch description if `canon` is malformed or does not inhabit `ty`.
pub fn check_canonical_output_against_ty(canon: &str, ty: &CoreTy) -> Result<(), String> {
    let mut parser = CanonParser::new(canon);
    let parsed = parser.parse_val()?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err(format!(
            "trailing canonical output near `{}`",
            parser.preview()
        ));
    }
    check_canon_val_against_ty(&parsed, ty)
}

pub use super::native_runner::{
    LoweredMutant, MutantSchemata, SchemataBuilder, evaluate_native_coverage,
    evaluate_native_coverage_with_limits, supports_native_request,
};

pub(super) fn validate_leg_outcome(
    leg: CompareLeg,
    outcome: CanonicalOutcome,
    test: Option<&TestDecl>,
) -> CanonicalOutcome {
    if leg == CompareLeg::Tooling {
        return outcome;
    }
    if let (Some(test), CanonicalOutcome::Finished { value }) = (test, &outcome)
        && let Err(why) = check_canonical_output_against_ty(value, test.body.ty())
    {
        return CanonicalOutcome::Error {
            message: format!(
                "output-type-mismatch({}): {why} (got `{value}`)",
                leg.as_str()
            ),
        };
    }
    outcome
}

/// Evaluate a `.kayo` source string on a single [`CompareLeg`].
#[must_use]
pub fn evaluate_leg(leg: CompareLeg, source: &str) -> CanonicalOutcome {
    if let Some(reason) = unavailable_reason(leg) {
        return CanonicalOutcome::NotRun { reason };
    }
    match elaborate_or_refusal(source) {
        Ok(core) => evaluate_core_leg(leg, &core),
        Err(outcome) => outcome,
    }
}

fn elaborate_or_refusal(source: &str) -> Result<CoreProgram, CanonicalOutcome> {
    let program = parse_program(source).map_err(lang_error_to_outcome)?;
    check_and_elaborate(&program).map_err(lang_error_to_outcome)
}

#[doc(hidden)]
#[must_use]
pub fn lang_error_to_outcome(err: LangError) -> CanonicalOutcome {
    match err {
        LangError::Refusal { code, .. } => CanonicalOutcome::Refused {
            code: code.to_owned(),
            phase: RefusalPhase::Static,
        },
        LangError::Parse { .. } => CanonicalOutcome::Refused {
            code: "parse-error".to_owned(),
            phase: RefusalPhase::Static,
        },
        other => CanonicalOutcome::Error {
            message: other.to_string(),
        },
    }
}

/// Evaluate a sealed [`CoreProgram`] directly on a single [`CompareLeg`].
#[must_use]
pub fn evaluate_core_leg(leg: CompareLeg, core: &CoreProgram) -> CanonicalOutcome {
    evaluate_core_leg_with_hooks(leg, core, &BTreeMap::new())
}

/// Evaluate a sealed [`CoreProgram`] on a single [`CompareLeg`] with live WebAssembly Component
/// or Core Module hook runtimes attached (`CoreEval`, `Symbolic`, and `Native` execute them live).
#[must_use]
pub fn evaluate_core_leg_with_hooks(
    leg: CompareLeg,
    core: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> CanonicalOutcome {
    evaluate_core_leg_with_limits(leg, core, wasm_hooks, NormativeLimits::DEFAULT)
}

/// Evaluate a sealed [`CoreProgram`] on a single [`CompareLeg`] under explicit normative
/// `limits`. A leg that cannot enforce `limits` reports [`UNSUPPORTED_LIMITS_REASON`].
#[must_use]
pub fn evaluate_core_leg_with_limits(
    leg: CompareLeg,
    core: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: NormativeLimits,
) -> CanonicalOutcome {
    evaluate_core_leg_with_timeout(leg, core, wasm_hooks, None, limits, false)
}

/// Incomplete reason of a leg that cannot enforce the requested [`NormativeLimits`].
pub const UNSUPPORTED_LIMITS_REASON: &str = "normative-limits-unsupported-on-leg";

/// Whether `leg` can evaluate under `limits`.
///
/// Lean and the KORE legs fix the default call depth and machine steps in their emitted
/// definitions and never report exhausted call fuel. They accept a raised `call_fuel`, which can
/// only admit more finished runs, and reject a lowered one.
#[must_use]
pub const fn leg_supports_limits(leg: CompareLeg, limits: NormativeLimits) -> bool {
    match leg {
        CompareLeg::CoreEval | CompareLeg::Native | CompareLeg::Tooling => true,
        CompareLeg::Lean | CompareLeg::Symbolic | CompareLeg::KoreLean => {
            limits.call_depth == NormativeLimits::DEFAULT_CALL_DEPTH
                && limits.machine_steps == NormativeLimits::DEFAULT_MACHINE_STEPS
                && limits.call_fuel >= NormativeLimits::DEFAULT_CALL_FUEL
        }
    }
}

fn unsupported_limits() -> CanonicalOutcome {
    CanonicalOutcome::Incomplete {
        reason: UNSUPPORTED_LIMITS_REASON.to_owned(),
    }
}

pub(super) fn limits_length_error(tests: usize, limits: usize) -> String {
    format!("normative limits length mismatch: {limits} limits for {tests} tests")
}

fn evaluate_core_leg_with_timeout(
    leg: CompareLeg,
    core: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    kore_timeout: Option<std::time::Duration>,
    limits: NormativeLimits,
    reusable_world: bool,
) -> CanonicalOutcome {
    if let Some(reason) = unavailable_reason(leg) {
        return CanonicalOutcome::NotRun { reason };
    }
    if !leg_supports_limits(leg, limits) {
        return unsupported_limits();
    }
    let executable = if matches!(leg, CompareLeg::CoreEval | CompareLeg::Tooling) {
        None
    } else {
        reduced_program(core)
    };
    let core = executable.as_ref().unwrap_or(core);
    // Canonical values name the declarations of the source program, as its types do.
    let source_test = core.tests.first();
    // The Lean backend closes its own input, and tooling reads only grammars and hooks.
    let core = if matches!(leg, CompareLeg::Lean | CompareLeg::Tooling) {
        core
    } else {
        match core.executable() {
            Ok(closed) => closed,
            Err(e) => return no_closed_program(&e),
        }
    };
    let outcome = match leg {
        CompareLeg::CoreEval => core_outcome(
            core,
            core.tests.first(),
            eval_program_with_limits(core, wasm_hooks, limits),
        ),
        CompareLeg::Symbolic => eval_core_symbolic_with_hooks(core, wasm_hooks),
        CompareLeg::Native => match core.tests.first() {
            Some(test) if limits != NormativeLimits::DEFAULT => {
                eval_core_native_batch_with_hooks(core, &[test], wasm_hooks, &[limits])
                    .pop()
                    .unwrap_or_else(|| CanonicalOutcome::Error {
                        message: "native batch returned no outcome".to_owned(),
                    })
            }
            _ => eval_core_native_with_hooks(core, wasm_hooks),
        },
        CompareLeg::Lean => eval_core_lean(core, reusable_world),
        CompareLeg::Tooling => eval_core_tooling(core),
        CompareLeg::KoreLean => eval_core_kore_lean(
            core,
            kore_timeout.unwrap_or_else(|| kore_lean_timeout(KORE_LEAN_TIMEOUT_SECS)),
            limits.call_fuel,
        ),
    };
    validate_leg_outcome(leg, outcome, source_test)
}

/// Outcome of a program for which [`CoreProgram::executable`] returns `error`.
///
/// A refusal keeps its code, like one of elaboration, except `invalid-core`: that code reports a
/// defect of the compiler, on which two legs must not agree.
fn no_closed_program(error: &LangError) -> CanonicalOutcome {
    match error.refusal_code() {
        Some(code) if code != "invalid-core" => CanonicalOutcome::Refused {
            code: code.to_owned(),
            phase: RefusalPhase::Static,
        },
        _ => CanonicalOutcome::Error {
            message: format!("closed program: {error}"),
        },
    }
}

fn reduced_program(core: &CoreProgram) -> Option<CoreProgram> {
    comparison_program(core, None).unwrap_or_else(|err| {
        eprintln!("comparison reduction failed, using the full program: {err}");
        None
    })
}

/// Smallest and largest number of cold programs that one compiler run of
/// [`evaluate_core_leg_shard`] should receive when more programs are waiting.
pub const LEG_SHARD_CASES: (usize, usize) = (8, 16);

/// Whether [`evaluate_core_leg_shard`] shares compiler runs between programs on `leg`.
#[must_use]
pub const fn leg_is_sharded(leg: CompareLeg) -> bool {
    matches!(leg, CompareLeg::Native | CompareLeg::Lean)
}

/// [`evaluate_core_leg`] for every program of `cores`, in order, sharing one compiler run and one
/// process between the programs on the `Native` and `Lean` legs.
///
/// A program never changes the outcome of another one: a rejected shard is bisected, and a
/// program that a crashed or timed out shard did not complete runs again in its own process.
#[must_use]
pub fn evaluate_core_leg_shard(leg: CompareLeg, cores: &[&CoreProgram]) -> Vec<CanonicalOutcome> {
    if cores.len() < 2 || !leg_is_sharded(leg) || unavailable_reason(leg).is_some() {
        return cores.iter().map(|core| evaluate_core_leg(leg, core)).collect();
    }
    let reduced: Vec<_> = cores.iter().map(|core| reduced_program(core)).collect();
    let cores: Vec<&CoreProgram> = reduced
        .iter()
        .zip(cores)
        .map(|(reduced, &core)| reduced.as_ref().unwrap_or(core))
        .collect();
    let emitted: Vec<_> = cores
        .iter()
        .map(|core| match leg {
            CompareLeg::Native => native_test_source(core),
            _ => lean_test_source(core).map(|(source, _)| source),
        })
        .collect();
    let sources: Vec<&str> = emitted.iter().flatten().map(String::as_str).collect();
    let mut ran = match leg {
        CompareLeg::Native => native_shard(&sources, NATIVE_SHARD_TIMEOUT),
        _ => lean_shard(&sources),
    }
    .into_iter();
    emitted
        .iter()
        .zip(cores)
        .map(|(emitted, core)| {
            let outcome = match emitted {
                Ok(_) => ran.next().unwrap_or_else(|| CanonicalOutcome::Error {
                    message: "shard omitted a program".to_owned(),
                }),
                Err(outcome) => outcome.clone(),
            };
            validate_leg_outcome(leg, outcome, core.tests.first())
        })
        .collect()
}

enum ShardRun {
    /// The compiler rejected the shard.
    Rejected,
    /// Outcomes of the completed programs.
    Ran(Vec<Option<CanonicalOutcome>>),
}

fn isolate_shard(
    sources: &[&str],
    shard: &dyn Fn(&[&str]) -> ShardRun,
    single: &dyn Fn(&str) -> CanonicalOutcome,
) -> Vec<CanonicalOutcome> {
    if sources.len() < 2 {
        return sources.iter().map(|source| single(source)).collect();
    }
    match shard(sources) {
        ShardRun::Rejected => {
            let (left, right) = sources.split_at(sources.len() / 2);
            let mut out = isolate_shard(left, shard, single);
            out.extend(isolate_shard(right, shard, single));
            out
        }
        ShardRun::Ran(rows) => rows
            .into_iter()
            .zip(sources)
            .map(|(row, source)| row.unwrap_or_else(|| single(source)))
            .collect(),
    }
}

/// Completed frames of a shard process. A process that fails after its last frame has no
/// attributable program, so none of its frames count.
fn shard_rows(
    run: Result<kayo_process::ProcessOutput, kayo_process::ProcessError>,
    count: usize,
) -> Vec<Option<CanonicalOutcome>> {
    let (stdout, success) = match run {
        Ok(out) => {
            let success = out.success();
            (out.stdout, success)
        }
        Err(kayo_process::ProcessError::TimedOut { stdout, .. }) => (stdout.into_bytes(), false),
        Err(_) => (Vec::new(), false),
    };
    let rows = parse_batch_frames(&stdout, count);
    if !success && rows.iter().all(Option::is_some) {
        return vec![None; count];
    }
    rows
}

/// Wall-clock bound of one native shard process. Programs that it does not complete run again
/// under the deadline of a single program.
const NATIVE_SHARD_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(30);

fn native_shard(sources: &[&str], timeout: std::time::Duration) -> Vec<CanonicalOutcome> {
    isolate_shard(
        sources,
        &|sources| match tempfile::tempdir() {
            Ok(dir) => run_native_shard(dir.path(), sources, timeout),
            Err(_) => ShardRun::Ran(vec![None; sources.len()]),
        },
        &|source| run_native_crate_and_parse(source, None),
    )
}

fn native_shard_driver(count: usize) -> String {
    let mut out =
        String::from("use std::io::Write;\n\nconst CASES: &[fn() -> String] = &[\n");
    for idx in 0..count {
        let _ = writeln!(out, "    spec::__kayo_case_{idx}::__kayo_test_main,");
    }
    out.push_str(
        r#"];

fn run(case: fn() -> String) -> std::thread::Result<String> {
    std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(case)
        .expect("spawn native worker")
        .join()
}

fn main() {
    if let Some(idx) = std::env::args().nth(1) {
        let idx: usize = idx.parse().expect("case index");
        println!("{}", run(CASES[idx]).expect("native worker panicked"));
        return;
    }
    for (idx, &case) in CASES.iter().enumerate() {
        if let Ok(res) = run(case) {
            let mut out = std::io::stdout().lock();
            write!(out, "@@@KAYO_VEC {idx} {}\n{res}\n", res.len()).unwrap();
            out.flush().unwrap();
        }
    }
}
"#,
    );
    out
}

fn run_native_shard(dir: &Path, sources: &[&str], timeout: std::time::Duration) -> ShardRun {
    let count = sources.len();
    let Some(lib) = emit_shard_lib(sources) else {
        return ShardRun::Rejected;
    };
    let bin = match compile_native_driver(dir, &lib, &native_shard_driver(count)) {
        Ok(bin) => bin,
        Err(CanonicalOutcome::Error { .. }) => return ShardRun::Rejected,
        Err(_) => return ShardRun::Ran(vec![None; count]),
    };
    let rows = shard_rows(kayo_process::ProcessSpec::new(&bin).timeout(timeout).run(), count);
    ShardRun::Ran(
        rows.into_iter()
            .enumerate()
            .map(|(idx, row)| {
                Some(row.unwrap_or_else(|| {
                    exec_native_driver(&kayo_process::ProcessSpec::new(&bin).arg(idx.to_string()))
                }))
            })
            .collect(),
    )
}

/// Full names of the declarations in Lean source `src`, by its `namespace` and `end` commands.
fn lean_declarations(src: &str) -> std::collections::BTreeSet<String> {
    const MODIFIERS: [&str; 5] = ["private", "protected", "partial", "noncomputable", "nonrec"];
    const KINDS: [&str; 8] = [
        "def", "theorem", "abbrev", "structure", "inductive", "class", "opaque", "instance",
    ];
    let mut names = std::collections::BTreeSet::new();
    let mut scopes: Vec<&str> = Vec::new();
    for line in src.lines() {
        let mut line = line.trim_start();
        while let Some((_, rest)) = line.strip_prefix("@[").and_then(|rest| rest.split_once(']')) {
            line = rest.trim_start();
        }
        let mut words = line
            .split(|c: char| c.is_whitespace() || "({[:".contains(c))
            .skip_while(|word| MODIFIERS.contains(word));
        let (Some(kind), Some(name)) = (words.next(), words.next()) else {
            continue;
        };
        if name.is_empty() {
            continue;
        }
        if kind == "namespace" {
            scopes.push(name);
        } else if kind == "end" {
            scopes.pop_if(|scope| *scope == name);
        } else if KINDS.contains(&kind) {
            let mut full = scopes.join(".");
            let _ = write!(full, ".{name}");
            names.insert(full);
        }
    }
    names
}

const LEAN_NAMESPACE_OPEN: &str = "namespace KayoSpec\n";
const LEAN_NAMESPACE_CLOSE: &str = "end KayoSpec\n";

/// Runtime of rule bodies, emitted verbatim into every file that needs it. It adds methods to
/// prelude types, which Lean finds only in the namespace of the type, so a shard declares it once
/// beside the prelude.
const LEAN_RULE_RUNTIME: &str = crate::lang::backend::lean::RULE_MONAD;

/// Body of an emitted test file that can join a shard.
struct LeanCase {
    body: String,
    uses_rules: bool,
}

/// Splits an emitted test file into the parts of a shard.
///
/// `None` when the file cannot join a shard. Inside its own namespace a declaration would shadow
/// a declaration in `shared` of the same name, which Lean rejects in the file of a single program.
fn lean_case(
    source: &str,
    prelude: &str,
    shared: &std::collections::BTreeSet<String>,
) -> Option<LeanCase> {
    let body = source
        .strip_prefix(prelude)?
        .strip_prefix(LEAN_NAMESPACE_OPEN)?
        .strip_suffix(LEAN_NAMESPACE_CLOSE)?;
    let (body, uses_rules) = match body.split_once(LEAN_RULE_RUNTIME) {
        Some((before, after)) => (format!("{before}{after}"), true),
        None => (body.to_owned(), false),
    };
    lean_declarations(&format!("{LEAN_NAMESPACE_OPEN}{body}"))
        .is_disjoint(shared)
        .then_some(LeanCase { body, uses_rules })
}

fn lean_shard_source(cases: &[&LeanCase]) -> String {
    let mut out = format!(
        "import KayoCompare\n{}",
        super::backend::lean::project::options()
    );
    if cases.iter().any(|case| case.uses_rules) {
        let _ = writeln!(
            out,
            "{LEAN_NAMESPACE_OPEN}{LEAN_RULE_RUNTIME}{LEAN_NAMESPACE_CLOSE}"
        );
    }
    for (idx, case) in cases.iter().enumerate() {
        let _ = writeln!(
            out,
            "namespace KayoSpec.KayoCase{idx}\n{}end KayoSpec.KayoCase{idx}",
            case.body
        );
    }
    out.push_str(
        "def KayoSpec.__kayo_print_case (idx : Nat) (res : String) : IO Unit := do\n  let out ← IO.getStdout\n  out.putStrLn s!\"@@@KAYO_VEC {idx} {res.utf8ByteSize}\"\n  out.putStrLn res\n  out.flush\n\ndef main : IO Unit := do\n",
    );
    for idx in 0..cases.len() {
        let _ = writeln!(
            out,
            "  KayoSpec.__kayo_print_case {idx} KayoSpec.KayoCase{idx}.__kayo_test_main"
        );
    }
    out
}

fn lean_shard(sources: &[&str]) -> Vec<CanonicalOutcome> {
    static SHARED: std::sync::OnceLock<std::collections::BTreeSet<String>> =
        std::sync::OnceLock::new();
    let single = |source: &str| run_lean_spec_and_parse(source, None);
    let Some((prelude, module)) = lean_prelude() else {
        return sources.iter().map(|source| single(source)).collect();
    };
    let shared = SHARED.get_or_init(|| {
        let mut names = lean_declarations(prelude);
        names.extend(lean_declarations(&format!(
            "{LEAN_NAMESPACE_OPEN}{LEAN_RULE_RUNTIME}"
        )));
        names
    });
    let cases: BTreeMap<&str, LeanCase> = sources
        .iter()
        .filter_map(|&source| Some((source, lean_case(source, prelude, shared)?)))
        .collect();
    let joined: Vec<&str> = sources
        .iter()
        .copied()
        .filter(|source| cases.contains_key(source))
        .collect();
    let mut ran = isolate_shard(
        &joined,
        &|sources| {
            let cases: Vec<_> = sources.iter().map(|source| &cases[source]).collect();
            run_lean_shard(&module.dir, &cases)
        },
        &single,
    )
    .into_iter();
    sources
        .iter()
        .map(|source| {
            cases
                .get(source)
                .and_then(|_| ran.next())
                .unwrap_or_else(|| single(source))
        })
        .collect()
}

fn run_lean_shard(prelude_dir: &Path, cases: &[&LeanCase]) -> ShardRun {
    let count = cases.len();
    let run = tempfile::tempdir()
        .and_then(|dir| {
            let path = dir.path().join("Shard.lean");
            fs::write(&path, lean_shard_source(cases))?;
            Ok((dir, path))
        })
        .map(|(_dir, path)| {
            lean_spec()
                .env("LEAN_PATH", prelude_dir)
                .arg("--run")
                .arg(path)
                .timeout(std::time::Duration::from_secs(300))
                .run()
        });
    let Ok(run) = run else {
        return ShardRun::Ran(vec![None; count]);
    };
    let exited = run.is_ok();
    let rows = shard_rows(run, count);
    if exited && rows.iter().all(Option::is_none) {
        return ShardRun::Rejected;
    }
    ShardRun::Ran(rows)
}

// Full backend exports must support every grammar. A comparison only needs
// executable declarations. Resealing rejects removal of any referenced grammar.
fn comparison_program(
    core: &CoreProgram,
    batch: Option<&[&TestDecl]>,
) -> Result<Option<CoreProgram>, LangError> {
    let unsupported = |g: &super::core_ir::CoreGrammar| {
        g.scanner_machine().is_some()
            || g.is_data_dependent()
            || g.tokens
                .iter()
                .any(|tok| !g.token_dfas.contains_key(&tok.name))
    };
    if (batch.is_none() && core.tests.is_empty()) || !core.grammars.iter().any(unsupported) {
        return Ok(None);
    }
    core.try_reseal(|draft| {
        if let Some(tests) = batch {
            draft.tests = tests.iter().copied().cloned().collect();
        }
        draft.grammars.retain(|g| !unsupported(g));
    })
    .map(Some)
}

/// Evaluate every `test` block in a sealed [`CoreProgram`] across `legs`, returning
/// `(test_name, per_leg_outcomes)`.
#[must_use]
pub fn compare_core_all_tests(
    core: &CoreProgram,
    legs: &[CompareLeg],
) -> Vec<(String, BTreeMap<CompareLeg, CanonicalOutcome>)> {
    compare_core_all_tests_with_hooks(core, legs, &BTreeMap::new())
}

/// Evaluate a batch of `TestDecl`s on a single [`CompareLeg`], compiling World-1 (`base_core`)
/// **ONCE** per leg (instead of $N$ times per vector) for `CoreEval`, `Native`, and `Lean`.
#[must_use]
pub fn evaluate_core_leg_batch_with_hooks(
    leg: CompareLeg,
    base_core: &CoreProgram,
    tests: &[&TestDecl],
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> Vec<CanonicalOutcome> {
    evaluate_batch_with_timeout(
        leg,
        base_core,
        tests,
        wasm_hooks,
        kore_lean_timeout(KORE_LEAN_TIMEOUT_SECS),
    )
}

/// Run bounded, independent evaluations with large stacks and deterministic ordering.
///
/// # Panics
/// Propagates worker panics and thread creation failures.
#[doc(hidden)]
pub fn ordered_workers<T: Send + Sync>(
    count: usize,
    jobs: usize,
    run: impl Fn(usize) -> T + Sync,
) -> Vec<T> {
    use std::sync::{OnceLock, atomic::AtomicUsize};
    if count <= 1 || jobs <= 1 {
        return (0..count).map(run).collect();
    }
    let next = AtomicUsize::new(0);
    let slots: Vec<_> = (0..count).map(|_| OnceLock::new()).collect();
    std::thread::scope(|scope| {
        for _ in 0..jobs.max(1).min(count) {
            std::thread::Builder::new()
                .stack_size(128 * 1024 * 1024)
                .spawn_scoped(scope, || {
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        let Some(slot) = slots.get(i) else { break };
                        slot.get_or_init(|| run(i));
                    }
                })
                .expect("spawn comparison worker");
        }
    });
    slots
        .into_iter()
        .map(|s| s.into_inner().expect("work assigned"))
        .collect()
}

fn batch_jobs() -> usize {
    std::thread::available_parallelism()
        .map_or(1, usize::from)
        .min(8)
}

fn core_batch(
    core: &CoreProgram,
    tests: &[&TestDecl],
    hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: &[NormativeLimits],
) -> Vec<EvalOutcome> {
    core_batch_with_jobs(core, tests, hooks, limits, batch_jobs())
}

fn core_batch_with_jobs(
    core: &CoreProgram,
    tests: &[&TestDecl],
    hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: &[NormativeLimits],
    jobs: usize,
) -> Vec<EvalOutcome> {
    let run = |tests: &[&TestDecl], limits: &[NormativeLimits]| -> Vec<EvalOutcome> {
        tests
            .iter()
            .zip(limits)
            .map(|(test, &limits)| eval_test_with_limits(core, test, hooks, limits))
            .collect()
    };
    if !hooks.is_empty() || tests.len() < 2 {
        return run(tests, limits);
    }
    let size = tests.len().div_ceil(jobs * 4);
    ordered_workers(tests.len().div_ceil(size), jobs, |i| {
        let start = i * size;
        let end = (start + size).min(tests.len());
        run(&tests[start..end], &limits[start..end])
    })
    .into_iter()
    .flatten()
    .collect()
}

/// Evaluate a batch with the already resolved KORE wall-clock limit.
#[must_use]
pub fn evaluate_batch_with_timeout(
    leg: CompareLeg,
    base_core: &CoreProgram,
    tests: &[&TestDecl],
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    kore_timeout: std::time::Duration,
) -> Vec<CanonicalOutcome> {
    let limits = vec![NormativeLimits::DEFAULT; tests.len()];
    evaluate_batch_with_limits(leg, base_core, tests, wasm_hooks, kore_timeout, &limits)
}

/// Evaluate a batch in which `tests[i]` runs under the normative limits `limits[i]`.
///
/// Tests whose limits `leg` cannot enforce report [`UNSUPPORTED_LIMITS_REASON`]; the others still
/// share one batch. Every row is an error unless `limits` has one entry per test.
#[must_use]
pub fn evaluate_batch_with_limits(
    leg: CompareLeg,
    base_core: &CoreProgram,
    tests: &[&TestDecl],
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    kore_timeout: std::time::Duration,
    limits: &[NormativeLimits],
) -> Vec<CanonicalOutcome> {
    if limits.len() != tests.len() {
        let message = limits_length_error(tests.len(), limits.len());
        return vec![CanonicalOutcome::Error { message }; tests.len()];
    }
    if tests.is_empty() {
        return Vec::new();
    }
    if unavailable_reason(leg).is_none()
        && limits.iter().any(|&l| !leg_supports_limits(leg, l))
    {
        let supported: Vec<usize> = (0..tests.len())
            .filter(|&i| leg_supports_limits(leg, limits[i]))
            .collect();
        let rows = evaluate_batch_with_limits(
            leg,
            base_core,
            &supported.iter().map(|&i| tests[i]).collect::<Vec<_>>(),
            wasm_hooks,
            kore_timeout,
            &supported.iter().map(|&i| limits[i]).collect::<Vec<_>>(),
        );
        let mut out = vec![unsupported_limits(); tests.len()];
        for (i, row) in supported.into_iter().zip(rows) {
            out[i] = row;
        }
        return out;
    }
    if tests.len() == 1 && leg != CompareLeg::KoreLean {
        let single = match base_core.with_tests(vec![tests[0].clone()]) {
            Ok(c) => c,
            Err(e) => {
                return vec![CanonicalOutcome::Error {
                    message: e.to_string(),
                }];
            }
        };
        if leg != CompareLeg::Native || !wasm_hooks.is_empty() {
            return vec![evaluate_core_leg_with_timeout(
                leg, &single, wasm_hooks, None, limits[0], true,
            )];
        }
    }
    if let Some(reason) = unavailable_reason(leg) {
        return vec![CanonicalOutcome::NotRun { reason }; tests.len()];
    }
    let closed = match leg {
        CompareLeg::CoreEval | CompareLeg::KoreLean => {
            match super::backend::native::native_batch(base_core, tests) {
                Ok(closed) => closed,
                Err(e) => return vec![no_closed_program(&e); tests.len()],
            }
        }
        CompareLeg::Native | CompareLeg::Lean | CompareLeg::Symbolic | CompareLeg::Tooling => None,
    };
    let source_tests = tests;
    let closed_tests: Vec<&TestDecl>;
    let (base_core, tests) = match &closed {
        Some(program) => {
            closed_tests = program.tests.iter().collect();
            (program, closed_tests.as_slice())
        }
        None => (base_core, tests),
    };
    let outcomes = match leg {
        CompareLeg::CoreEval => core_batch(base_core, tests, wasm_hooks, limits)
            .into_iter()
            .zip(tests.iter())
            .map(|(out, test)| core_outcome(base_core, Some(test), out))
            .collect(),
        CompareLeg::Native => {
            eval_core_native_batch_with_hooks(base_core, tests, wasm_hooks, limits)
        }
        CompareLeg::Lean => eval_core_lean_batch(base_core, tests),
        CompareLeg::KoreLean => {
            eval_core_kore_lean_batch(base_core, tests, kore_timeout, limits)
        }
        CompareLeg::Symbolic if wasm_hooks.is_empty() => symbolic_batch(base_core, tests),
        CompareLeg::Tooling => {
            // `ToolingBackend::emit` + `verify_tooling_with_purdom` depend solely on
            // `base_core.grammars` and `base_core.hooks`, NOT on individual `TestDecl`s!
            let outcome = eval_core_tooling(base_core);
            vec![outcome; tests.len()]
        }
        CompareLeg::Symbolic => tests
            .iter()
            .zip(limits)
            .map(|(t, &limits)| match base_core.with_tests(vec![(*t).clone()]) {
                Ok(single) => evaluate_core_leg_with_limits(leg, &single, wasm_hooks, limits),
                Err(e) => CanonicalOutcome::Error {
                    message: e.to_string(),
                },
            })
            .collect(),
    };
    outcomes
        .into_iter()
        .zip(source_tests)
        .map(|(out, test)| validate_leg_outcome(leg, out, Some(test)))
        .collect()
}

/// Evaluate every `test` block in a sealed [`CoreProgram`] across `legs` with live WebAssembly
/// Component / Core Module hook runtimes attached.
#[must_use]
pub fn compare_core_all_tests_with_hooks(
    core: &CoreProgram,
    legs: &[CompareLeg],
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> Vec<(String, BTreeMap<CompareLeg, CanonicalOutcome>)> {
    compare_tests_with_timeout(core, legs, wasm_hooks, KORE_LEAN_TIMEOUT_SECS)
}

#[doc(hidden)]
#[must_use]
pub fn compare_tests_with_timeout(
    core: &CoreProgram,
    legs: &[CompareLeg],
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    kore_timeout_secs: u64,
) -> Vec<(String, BTreeMap<CompareLeg, CanonicalOutcome>)> {
    let timeout = kore_lean_timeout(kore_timeout_secs);
    let test_refs: Vec<&TestDecl> = core.tests.iter().collect();
    let jobs = if wasm_hooks.is_empty() {
        batch_jobs()
    } else {
        1
    };
    let per_leg: BTreeMap<_, _> = ordered_workers(legs.len(), jobs, |i| {
        let leg = legs[i];
        let started = std::time::Instant::now();
        let results = evaluate_batch_with_timeout(leg, core, &test_refs, wasm_hooks, timeout);
        if kayo_process::env_config::profile_enabled() {
            eprintln!(
                "profile tests.{} {}",
                leg.as_str(),
                started.elapsed().as_micros()
            );
        }
        (leg, results)
    })
    .into_iter()
    .collect();
    let mut reports = Vec::with_capacity(core.tests.len());
    for (idx, test) in core.tests.iter().enumerate() {
        let mut outcomes = BTreeMap::new();
        for &leg in legs {
            if let Some(res) = per_leg.get(&leg).and_then(|v| v.get(idx)) {
                outcomes.insert(leg, res.clone());
            }
        }
        reports.push((test.name.clone(), outcomes));
    }
    reports
}

/// Verify a replacement test against the entire mutant and evaluate it without
/// cloning the sealed world. Keep both value and canonical type checks.
///
/// # Errors
/// Returns a verification error if the replacement program is invalid.
pub fn evaluate_core_test(
    program: &CoreProgram,
    test: &TestDecl,
    hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> Result<CanonicalOutcome, LangError> {
    evaluate_core_test_with_limits(program, test, hooks, NormativeLimits::DEFAULT)
}

/// Like [`evaluate_core_test`], under explicit normative `limits`.
///
/// # Errors
/// Returns a verification error if the replacement program is invalid.
pub fn evaluate_core_test_with_limits(
    program: &CoreProgram,
    test: &TestDecl,
    hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: NormativeLimits,
) -> Result<CanonicalOutcome, LangError> {
    crate::lang::lower::verify_tests_against_sealed(program, std::slice::from_ref(test))?;
    let closed = super::backend::native::native_batch(program, &[test])?;
    let (program, closed_test) = closed.as_ref().map_or((program, test), |p| (p, &p.tests[0]));
    let result = eval_test_with_limits(program, closed_test, hooks, limits);
    let outcome = core_outcome(program, Some(closed_test), result);
    Ok(validate_leg_outcome(
        CompareLeg::CoreEval,
        outcome,
        Some(test),
    ))
}

fn core_outcome(
    program: &CoreProgram,
    test: Option<&TestDecl>,
    outcome: EvalOutcome,
) -> CanonicalOutcome {
    match outcome {
        EvalOutcome::Finished(val) => {
            if let Some(test) = test
                && let Err(why) = check_val_against_ty(&val, test.body.ty())
            {
                return CanonicalOutcome::Error {
                    message: format!("output-type-mismatch(core-eval): {why}"),
                };
            }
            CanonicalOutcome::Finished {
                value: canonicalize_val_for(&val, Some(program)),
            }
        }
        EvalOutcome::Refused(code) => CanonicalOutcome::Refused {
            code,
            phase: RefusalPhase::Runtime,
        },
        EvalOutcome::Incomplete { reason } => CanonicalOutcome::Incomplete { reason },
        EvalOutcome::SoundnessFault { reason } => CanonicalOutcome::SoundnessFault { reason },
    }
}

fn symbolic_batch(base: &CoreProgram, tests: &[&TestDecl]) -> Vec<CanonicalOutcome> {
    if let Err(e) = base.executable() {
        return vec![no_closed_program(&e); tests.len()];
    }
    let prepare = || -> Result<_, String> {
        let all = base
            .with_tests(tests.iter().copied().cloned().collect())
            .map_err(|e| e.to_string())?;
        let reduced = comparison_program(&all, None).map_err(|e| e.to_string())?;
        let core = reduced.as_ref().unwrap_or(&all);
        let core = core.executable().map_err(|e| e.to_string())?.clone();
        let text = super::backend::symbolic::validated_text(&core, KoreProfile::Default, true)
            .map_err(|e| e.to_string())?;
        let def = parse_definition(&text).map_err(|e| e.to_string())?;
        validate_definition(&def).map_err(|e| e.to_string())?;
        let engine = NativeSymbolicEngine::from_kore_definition(
            &def,
            "KAYO-SPEC",
            RuntimeConfig::new().into_arc(),
        )
        .map_err(|e| e.to_string())?;
        Ok((engine, core))
    };
    let compiled = prepare().inspect_err(|err| {
        eprintln!("symbolic batch preparation failed, falling back to individual tests: {err}");
    });
    ordered_workers(tests.len(), batch_jobs(), |i| {
        let Ok((engine, closed)) = &compiled else {
            return match base.with_tests(vec![tests[i].clone()]) {
                Ok(single) => evaluate_core_leg(CompareLeg::Symbolic, &single),
                Err(e) => CanonicalOutcome::Error {
                    message: e.to_string(),
                },
            };
        };
        let Ok(start) = parse_pattern(&format!("LblTest{i}{{}}()")) else {
            return CanonicalOutcome::Error {
                message: "invalid symbolic batch entry".into(),
            };
        };
        if let Err(e) = validate_pattern(&start) {
            return CanonicalOutcome::Error {
                message: e.to_string(),
            };
        }
        let budget = symbolic_budget(Some(tests[i]));
        let isolated = engine.isolated(RuntimeConfig::new().with_budget(budget).into_arc());
        run_symbolic(&isolated, closed, start, budget)
    })
}

fn eval_core_symbolic_with_hooks(
    core: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> CanonicalOutcome {
    let output = match SymbolicBackend.emit(core) {
        Ok(o) => o,
        Err(e) => {
            return CanonicalOutcome::Error {
                message: format!("SymbolicBackend::emit failed: {e}"),
            };
        }
    };
    let Some(kore_file) = output.files.iter().find(|f| f.path == "definition.kore") else {
        return CanonicalOutcome::Error {
            message: "SymbolicBackend omitted definition.kore".to_owned(),
        };
    };

    // Anti-shortcut Gate 1: definition must parse and validate strictly in `kayo_kore`
    let def = match parse_definition(&kore_file.contents) {
        Ok(d) => d,
        Err(e) => {
            return CanonicalOutcome::Error {
                message: format!("invalid emitted KORE: {e}"),
            };
        }
    };
    if let Err(e) = validate_definition(&def) {
        return CanonicalOutcome::Error {
            message: format!("KORE validation failed: {e}"),
        };
    }

    if !kore_file.contents.contains("LblTestMain{}") {
        return CanonicalOutcome::Incomplete {
            reason: "symbolic-no-test-entry".to_owned(),
        };
    }

    // Execute `LblTestMain{}()` inside Kayo's real symbolic engine (`kayo-symbolic`)
    let Ok(init_pat) = parse_pattern("LblTestMain{}()") else {
        return CanonicalOutcome::Error {
            message: "failed to parse LblTestMain{}() pattern".to_owned(),
        };
    };
    if let Err(e) = validate_pattern(&init_pat) {
        return CanonicalOutcome::Error {
            message: format!("invalid LblTestMain pattern: {e}"),
        };
    }

    let budget = symbolic_budget(core.tests.first());
    let mut rt_cfg = RuntimeConfig::new().with_budget(budget);
    let stop = Arc::new(std::sync::OnceLock::new());
    let ext_registry = if wasm_hooks.is_empty() {
        None
    } else {
        let reg = Arc::new(build_symbolic_external_hooks(core, wasm_hooks, &stop));
        rt_cfg = rt_cfg.with_external_hooks_registry(&reg);
        Some(reg)
    };
    let config = rt_cfg.into_arc();
    let mut engine = match NativeSymbolicEngine::from_kore_definition(&def, "KAYO-SPEC", config) {
        Ok(e) => e,
        Err(e) => {
            return CanonicalOutcome::Error {
                message: format!("kayo-symbolic compile error: {e}"),
            };
        }
    };
    if let Some(reg) = ext_registry {
        engine = engine.with_external_hooks(reg);
    }
    let outcome = run_symbolic(&engine, core, init_pat, budget);
    stop.get().cloned().unwrap_or(outcome)
}

fn symbolic_budget(test: Option<&TestDecl>) -> ExecutionBudget {
    // Source drivers put an entire program in the test argument. Scanning it reads the whole string
    // once per token, and string hooks charge polls by length, so parsing costs about `n * n / 4`
    // polls for `n` bytes, even for a single step.
    let input_bytes = test.map_or(0, |test| {
        serde_json::to_vec(test).map_or(0, |bytes| bytes.len().min(16_384) as u64)
    });
    ExecutionBudget::default()
        .with_max_steps(20_000)
        .with_max_polls(500_000 + 2048 * input_bytes + input_bytes * input_bytes / 2)
        .with_wall_deadline(std::time::Duration::from_secs(30))
}

fn run_symbolic(
    engine: &NativeSymbolicEngine,
    core: &CoreProgram,
    init_pat: Pattern,
    budget: ExecutionBudget,
) -> CanonicalOutcome {
    let req = RunRequest::single_path(init_pat).with_budget(budget);
    let res = match engine.run(&req, &NullTelemetrySink) {
        Ok(r) => r,
        Err(e) => {
            return CanonicalOutcome::Error {
                message: format!("kayo-symbolic run error: {e}"),
            };
        }
    };
    if res.stop_reason != kayo_symbolic::StopReason::Finished {
        let slug = match res.stop_reason {
            kayo_symbolic::StopReason::Finished => "finished",
            kayo_symbolic::StopReason::StepLimit => "step-limit",
            kayo_symbolic::StopReason::PollLimit => "poll-limit",
            kayo_symbolic::StopReason::DeadlineExceeded => "deadline-exceeded",
            kayo_symbolic::StopReason::MemoryLimit => "memory-limit",
            kayo_symbolic::StopReason::OpenReading => "open-reading",
            kayo_symbolic::StopReason::HostRefused => "host-refused",
            kayo_symbolic::StopReason::Incomplete => "incomplete",
        };
        return CanonicalOutcome::Incomplete {
            reason: format!("symbolic-{slug}"),
        };
    }
    let final_pat = match res.states.as_slice() {
        [one] => one,
        [] => {
            return CanonicalOutcome::Incomplete {
                reason: "symbolic-no-final-state".to_owned(),
            };
        }
        many => {
            return CanonicalOutcome::Error {
                message: format!("symbolic-multiple-finals:{}", many.len()),
            };
        }
    };
    decoded_outcome("symbolic", final_pat, core)
}

/// Map a strictly decoded final term to a canonical outcome (`leg` prefixes diagnostics).
fn decoded_outcome(leg: &str, pat: &Pattern, program: &CoreProgram) -> CanonicalOutcome {
    match decode_final(pat) {
        Decoded::Value(v) => CanonicalOutcome::Finished {
            value: canonicalize_val_for(&v, Some(program)),
        },
        Decoded::Refused(code) => CanonicalOutcome::Refused {
            code,
            phase: RefusalPhase::Runtime,
        },
        Decoded::Incomplete(reason) => CanonicalOutcome::Incomplete { reason },
        Decoded::Residual(head) => CanonicalOutcome::Error {
            message: format!("{leg}-unreduced-residual:{head}"),
        },
        Decoded::Malformed(why) => CanonicalOutcome::Error {
            message: format!("{leg}-malformed-final:{why}"),
        },
    }
}

/// Reading choices passed to every `kore-lean` run (the strict profile never needs others).
pub const KORE_LEAN_READINGS: [&str; 3] = [
    "functional-attribute-meaning=functional-axiom",
    "constructor-attribute-meaning=no-confusion",
    "base2string-letter-case=lowercase",
];

/// Reachability budget passed to `kore-lean --budget=` under the default normative limits; a
/// raised `call_fuel` replaces it.
pub const KORE_LEAN_BUDGET: u64 = 100_000;

/// Resolve the `kore-lean` binary: `$KAYO_KORE_LEAN`, else `<repo>/kore-in-lean/.lake/build/bin/kore-lean`.
#[must_use]
pub fn resolve_kore_lean_binary() -> Option<PathBuf> {
    kayo_process::find_repo_resource(
        Some("KAYO_KORE_LEAN"),
        "kore-in-lean/.lake/build/bin/kore-lean",
    )
    .filter(|p| p.is_file())
}

/// Locate the strict KORE interpreter.
#[must_use]
pub fn kore_lean_binary() -> Option<PathBuf> {
    resolve_kore_lean_binary()
}

/// Resolve the environment override before keying or executing a KORE batch.
#[must_use]
pub fn kore_lean_timeout(default_secs: u64) -> std::time::Duration {
    let secs = kayo_process::env_config::kore_lean_timeout_secs().unwrap_or(default_secs);
    std::time::Duration::from_secs(secs)
}

/// Run `kore-lean <def> KAYO-SPEC <start> --eval-mode=cbv --verify --json` and map its answer.
fn run_kore_lean(
    program: &CoreProgram,
    bin: &Path,
    def_path: &Path,
    start: &str,
    dir: &Path,
    timeout: std::time::Duration,
    budget: u64,
) -> CanonicalOutcome {
    let start_path = dir.join(format!("start-{}.kore", TMP_SEQ.fetch_add(1, Ordering::Relaxed)));
    if let Err(e) = fs::write(&start_path, start) {
        return CanonicalOutcome::Error {
            message: format!("kore-lean-io:{e}"),
        };
    }
    let run_res = kayo_process::ProcessSpec::new(bin)
        .arg(def_path)
        .arg("KAYO-SPEC")
        .arg(&start_path)
        .arg("--eval-mode=cbv")
        .arg("--verify")
        .arg("--json")
        .arg(format!("--budget={budget}"))
        .args(KORE_LEAN_READINGS)
        .timeout(timeout)
        .run();
    let _ = fs::remove_file(&start_path);
    let out = match run_res {
        Ok(o) => o,
        Err(err) if err.is_not_found() => {
            return CanonicalOutcome::NotRun {
                reason: missing_tool("kore-lean"),
            };
        }
        Err(err) if err.is_timed_out() => {
            return CanonicalOutcome::Incomplete {
                reason: "kore-lean-timeout".to_owned(),
            };
        }
        Err(err) => {
            return CanonicalOutcome::Error {
                message: format!("kore-lean-spawn:{err}"),
            };
        }
    };
    let stdout = out.stdout_lossy();
    let stderr = out.stderr_lossy();
    let code = out.status.code().unwrap_or(-1);
    let json: Option<serde_json::Value> = serde_json::from_str(stdout.trim()).ok();
    match (code, json) {
        (0, Some(serde_json::Value::Object(obj))) => {
            if let Some(serde_json::Value::Array(finals)) = obj.get("finals") {
                if finals.len() != 1 {
                    return CanonicalOutcome::Error {
                        message: format!("kore-lean-final-count:{}", finals.len()),
                    };
                }
                let Some(one) = finals[0].as_str() else {
                    return CanonicalOutcome::Error {
                        message: "kore-lean-non-string-final".to_owned(),
                    };
                };
                return match parse_pattern(one) {
                    Ok(p) => decoded_outcome("kore-lean", &p, program),
                    Err(e) => CanonicalOutcome::Error {
                        message: format!("kore-lean-unparsable-final:{e}"),
                    },
                };
            }
            let key = obj.keys().next().cloned().unwrap_or_default();
            let detail = obj.get(&key).map(ToString::to_string).unwrap_or_default();
            if matches!(key.as_str(), "refused" | "nomodel" | "undetermined" | "unwritable") {
                return CanonicalOutcome::Error {
                    message: format!("kore-lean-{key}:{detail}"),
                };
            }
            CanonicalOutcome::Incomplete {
                reason: format!("kore-lean-{key}:{detail}"),
            }
        }
        (3, json) => CanonicalOutcome::Incomplete {
            reason: format!(
                "kore-lean-budget:{}",
                json.map(|j| j.to_string()).unwrap_or_default()
            ),
        },
        (4, _) => CanonicalOutcome::Error {
            message: "kore-lean-replay-failed".to_owned(),
        },
        (c, _) => CanonicalOutcome::Error {
            message: format!(
                "kore-lean-exit-{c}:{}",
                stderr.lines().next().unwrap_or_default()
            ),
        },
    }
}

fn kore_lean_session(core: &CoreProgram) -> Result<(PathBuf, PathBuf, PathBuf), CanonicalOutcome> {
    let Some(bin) = resolve_kore_lean_binary() else {
        return Err(CanonicalOutcome::NotRun {
            reason: missing_tool("kore-lean"),
        });
    };
    let kore = emit_validated_kore(core, KoreProfile::StrictExpression).map_err(|e| {
        CanonicalOutcome::Error {
            message: format!("kore-lean-emit:{e}"),
        }
    })?;
    let dir = std::env::temp_dir().join(format!(
        "kayo-kore-lean-{}-{}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir_all(&dir).map_err(|e| CanonicalOutcome::Error {
        message: format!("kore-lean-io:{e}"),
    })?;
    let def = dir.join("definition.kore");
    fs::write(&def, kore).map_err(|e| CanonicalOutcome::Error {
        message: format!("kore-lean-io:{e}"),
    })?;
    Ok((bin, def, dir))
}

/// Run an object with the same resolved limit used for its cache key.
/// Configured object timeouts use the direct runner on the original program.
#[must_use]
pub fn evaluate_object_kore(
    core: &CoreProgram,
    configured: bool,
    timeout: std::time::Duration,
) -> CanonicalOutcome {
    if configured {
        eval_core_kore_lean(core, timeout, KORE_LEAN_BUDGET)
    } else {
        evaluate_core_leg_with_timeout(
            CompareLeg::KoreLean,
            core,
            &BTreeMap::new(),
            Some(timeout),
            NormativeLimits::DEFAULT,
            false,
        )
    }
}

#[doc(hidden)]
#[must_use]
pub fn eval_kore_timeout(core: &CoreProgram, seconds: u64) -> CanonicalOutcome {
    eval_core_kore_lean(core, kore_lean_timeout(seconds), KORE_LEAN_BUDGET)
}

fn eval_core_kore_lean(
    core: &CoreProgram,
    timeout: std::time::Duration,
    budget: u64,
) -> CanonicalOutcome {
    let (bin, def, dir) = match kore_lean_session(core) {
        Ok(s) => s,
        Err(o) => return o,
    };
    let out = run_kore_lean(core, &bin, &def, "LblTestMain{}()", &dir, timeout, budget);
    let _ = fs::remove_dir_all(&dir);
    out
}

fn eval_core_kore_lean_batch(
    base_core: &CoreProgram,
    tests: &[&TestDecl],
    timeout: std::time::Duration,
    limits: &[NormativeLimits],
) -> Vec<CanonicalOutcome> {
    let core = match base_core.with_tests(tests.iter().map(|t| (*t).clone()).collect()) {
        Ok(c) => c,
        Err(e) => {
            return vec![
                CanonicalOutcome::Error {
                    message: e.to_string(),
                };
                tests.len()
            ];
        }
    };
    let (bin, def, dir) = match kore_lean_session(&core) {
        Ok(s) => s,
        Err(o) => return vec![o; tests.len()],
    };
    // Cap default kore-lean concurrency so multi-megabyte emitted definitions (each taking ~1-1.5 GiB
    // in kore-lean) cannot exhaust host RAM. Explicit KAYO_KORE_LEAN_JOBS still overrides up to 8.
    let large_def = fs::metadata(&def).is_ok_and(|m| m.len() >= 1024 * 1024);
    let default_cap = if large_def { 2 } else { 4 };
    let jobs = kayo_process::env_config::kore_lean_jobs().map_or_else(
        || {
            std::thread::available_parallelism()
                .map_or(1, usize::from)
                .clamp(1, default_cap)
        },
        |n| n.clamp(1, 8),
    );
    let run = |i: usize| {
        let start = format!("LblTest{i}{{}}()");
        run_kore_lean(&core, &bin, &def, &start, &dir, timeout, limits[i].call_fuel)
    };
    // Large source literals dominate verified CBV runs. Start those first and
    // restore the original order without changing any entry, budget or replay.
    let mut order: Vec<_> = (0..tests.len()).collect();
    order.sort_by_cached_key(|&i| {
        std::cmp::Reverse(serde_json::to_vec(tests[i]).map_or(0, |bytes| bytes.len()))
    });
    let mut out = ordered_workers(order.len(), jobs, |slot| {
        let i = order[slot];
        let started = std::time::Instant::now();
        let outcome = run(i);
        if kayo_process::env_config::profile_enabled() {
            eprintln!("profile kore.case.{i} {}", started.elapsed().as_micros());
        }
        (i, outcome)
    });
    out.sort_unstable_by_key(|(i, _)| *i);
    let out = out.into_iter().map(|(_, outcome)| outcome).collect();
    let _ = fs::remove_dir_all(&dir);
    out
}

fn native_test_program(
    core: &CoreProgram,
) -> Result<(String, &CoreProgram), CanonicalOutcome> {
    let program = core.executable().map_err(|e| no_closed_program(&e))?;
    let output = match NativeBackend.emit(core) {
        Ok(output) => output,
        Err(e) => {
            return Err(CanonicalOutcome::Error {
                message: format!("NativeBackend::emit failed: {e}"),
            });
        }
    };
    let Some(lib_rs) = output.files.into_iter().find(|f| f.path == "src/lib.rs") else {
        return Err(CanonicalOutcome::Error {
            message: "NativeBackend omitted src/lib.rs".to_owned(),
        });
    };

    validate_native_lib(program, &lib_rs.contents)?;

    // Anti-shortcut Gate 4: must emit executable `__kayo_test_main`
    if !lib_rs.contents.contains("pub fn __kayo_test_main()") {
        return Err(CanonicalOutcome::Incomplete {
            reason: "native-no-test-entry".to_owned(),
        });
    }
    Ok((lib_rs.contents, program))
}

fn native_test_source(core: &CoreProgram) -> Result<String, CanonicalOutcome> {
    native_test_program(core).map(|(source, _)| source)
}

fn eval_core_native_with_hooks(
    core: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> CanonicalOutcome {
    match native_test_program(core) {
        Ok((source, program)) => run_native_crate_and_parse(
            &source,
            (!wasm_hooks.is_empty()).then_some((program, wasm_hooks)),
        ),
        Err(outcome) => outcome,
    }
}

/// Program and runtimes that answer the hook calls of a native driver.
type LiveHooks<'a> = (&'a CoreProgram, &'a BTreeMap<String, Arc<WasmHookRuntime>>);

fn run_native_crate_and_parse(
    lib_src: &str,
    hooks: Option<LiveHooks<'_>>,
) -> CanonicalOutcome {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("kayo-cmp-native-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    if let Err(e) = fs::create_dir_all(&dir) {
        return CanonicalOutcome::Error {
            message: format!("temp dir failed: {e}"),
        };
    }
    let outcome = compile_and_exec_native(&dir, lib_src, hooks);
    let _ = fs::remove_dir_all(&dir);
    outcome
}

/// Configure rustc for an emitted spec or its driver. Compile the host runtime
/// once per process and keep the rlib in the caller's temporary build directory.
///
/// # Errors
/// Returns the compiler diagnostic or IO error if the runtime cannot be built.
pub fn native_rustc(dir: &Path) -> Result<kayo_process::ProcessSpec, String> {
    static RUNTIME: std::sync::OnceLock<Result<Vec<u8>, String>> = std::sync::OnceLock::new();
    let rustc = &kayo_process::tools::resolved_rustc()
        .ok_or_else(|| "rustc not found".to_owned())?
        .path;
    let bytes = RUNTIME
        .get_or_init(|| {
            let build = tempfile::tempdir().map_err(|e| e.to_string())?;
            let input = build.path().join("lib.rs");
            let output = build.path().join("libkayo_native_rt.rlib");
            fs::write(&input, super::native_runner::RUNTIME).map_err(|e| e.to_string())?;
            fs::write(build.path().join("float.rs"), super::native_runner::FLOAT)
                .map_err(|e| e.to_string())?;
            fs::write(build.path().join("u256.rs"), super::native_runner::U256)
                .map_err(|e| e.to_string())?;
            let result = kayo_process::ProcessSpec::new(rustc)
                .args(super::native_runner::RUNTIME_FLAGS)
                .arg(&output)
                .arg(&input)
                .run()
                .map_err(|e| e.to_string())?;
            if !result.success() {
                return Err(result.stderr_lossy());
            }
            fs::read(output).map_err(|e| e.to_string())
        })
        .as_ref()
        .map_err(Clone::clone)?;
    let lib = dir.join("libkayo_native_rt.rlib");
    if !lib.exists() {
        fs::write(&lib, bytes).map_err(|e| e.to_string())?;
    }
    Ok(
        kayo_process::ProcessSpec::new(rustc).args(super::native_runner::resolve_flags(
            super::native_runner::LINK_FLAGS,
            dir,
        )),
    )
}

fn compile_and_exec_native(
    dir: &Path,
    lib_src: &str,
    hooks: Option<LiveHooks<'_>>,
) -> CanonicalOutcome {
    let lib_path = dir.join("spec.rs");
    let rlib_path = dir.join("libspec.rlib");
    let driver_path = dir.join("driver.rs");
    let bin_path = dir.join("driver");
    if let Err(e) = fs::write(&lib_path, lib_src) {
        return CanonicalOutcome::Error {
            message: format!("write spec.rs: {e}"),
        };
    }
    let command = match native_rustc(dir) {
        Ok(command) => command.timeout(COMPILER_TIMEOUT),
        Err(message) => return CanonicalOutcome::Error { message },
    };
    let build_lib = command
        .args([
            "--edition=2024",
            "--crate-type=lib",
            "--crate-name=spec",
            "-C",
            "opt-level=0",
            "-C",
            "overflow-checks=off",
            "-C",
            "debug-assertions=off",
            "-D",
            "warnings",
            "-o",
        ])
        .arg(&rlib_path)
        .arg(&lib_path)
        .run();
    let lib_out = match build_lib {
        Ok(out) => out,
        Err(err) => return tool_failure("rustc", &err),
    };
    if !lib_out.success() {
        return CanonicalOutcome::Error {
            message: format!("rustc lib failed: {}", lib_out.stderr_lossy().trim()),
        };
    }
    let driver_src = if hooks.is_none() {
        "fn main() {\n    let out = std::thread::Builder::new()\n        .stack_size(256 * 1024 * 1024)\n        .spawn(|| spec::__kayo_test_main())\n        .expect(\"spawn native worker\")\n        .join()\n        .expect(\"native worker panicked\");\n    println!(\"{out}\");\n}\n".to_owned()
    } else {
        NATIVE_HOOK_DRIVER_SRC.to_owned()
    };
    if let Err(e) = fs::write(&driver_path, driver_src) {
        return CanonicalOutcome::Error {
            message: format!("write driver.rs: {e}"),
        };
    }
    let command = match native_rustc(dir) {
        Ok(command) => command.timeout(COMPILER_TIMEOUT),
        Err(message) => return CanonicalOutcome::Error { message },
    };
    let build_bin = command
        .args([
            "--edition=2024",
            "-C",
            "opt-level=0",
            "-C",
            "overflow-checks=off",
            "-C",
            "debug-assertions=off",
            "-o",
        ])
        .arg(&bin_path)
        .arg("--extern")
        .arg(format!("spec={}", rlib_path.display()))
        .arg(&driver_path)
        .run();
    let bin_out = match build_bin {
        Ok(out) => out,
        Err(err) => return tool_failure("rustc", &err),
    };
    if !bin_out.success() {
        return CanonicalOutcome::Error {
            message: format!("rustc driver failed: {}", bin_out.stderr_lossy().trim()),
        };
    }
    if let Some((core, wasm_hooks)) = hooks {
        return run_native_driver_with_hooks(&bin_path, core, wasm_hooks);
    }
    exec_native_driver(&kayo_process::ProcessSpec::new(&bin_path))
}

fn exec_native_driver(command: &kayo_process::ProcessSpec) -> CanonicalOutcome {
    let Ok(run_out) = command.run() else {
        return CanonicalOutcome::Error {
            message: "failed to execute compiled native driver".to_owned(),
        };
    };
    if !run_out.success() {
        return CanonicalOutcome::Error {
            message: format!("native driver panicked: {}", run_out.stderr_lossy().trim()),
        };
    }
    let stdout = run_out.stdout_lossy().trim().to_owned();
    parse_canonical_line(&stdout)
}

const NATIVE_BATCH_DRIVER_SRC: &str = r#"use std::io::Write;

fn main() {
    std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(|| {
            let mut out = std::io::stdout().lock();
            for idx in 0..spec::__kayo_batch_len() {
                let res = spec::__kayo_batch_run(idx, None);
                writeln!(out, "@@@KAYO_VEC {idx} {}", res.len()).unwrap();
                out.write_all(res.as_bytes()).unwrap();
                writeln!(out).unwrap();
            }
            out.flush().unwrap();
        })
        .expect("spawn native batch worker")
        .join()
        .expect("native batch worker panicked");
}
"#;

/// Driver half of the native hook IPC. Requests are
/// `@@@KAYO_HOOK <len>\n<netstring(hook) netstring(op) netstring(arg)*>\n` on stdout and replies
/// are `@@@KAYO_HOOK_OK <len>\n<bytes>\n` or `@@@KAYO_HOOK_ERR 0\n\n` on stdin, where
/// `netstring(s)` is `{byte_len}:{s},`. Every field is length-delimited, so `|`, `,`, `:` and
/// newlines in hook arguments or results never corrupt the stream.
macro_rules! native_hook_stdio_src {
    () => {
        r#"use std::io::{BufRead, Read, Write};

fn kayo_netstring(out: &mut String, field: &str) {
    out.push_str(&field.len().to_string());
    out.push(':');
    out.push_str(field);
    out.push(',');
}

fn dispatch_via_stdio(hook: &str, op: &str, args: &[String]) -> Option<String> {
    let mut payload = String::new();
    kayo_netstring(&mut payload, hook);
    kayo_netstring(&mut payload, op);
    for a in args {
        kayo_netstring(&mut payload, a);
    }
    let mut out = std::io::stdout().lock();
    write!(out, "@@@KAYO_HOOK {}\n{payload}\n", payload.len()).ok()?;
    out.flush().ok()?;
    drop(out);
    let mut input = std::io::stdin().lock();
    let mut header = String::new();
    input.read_line(&mut header).ok()?;
    let (ok, len) = match header.trim_end_matches(['\r', '\n']).split_once(' ') {
        Some(("@@@KAYO_HOOK_OK", len)) => (true, len.parse::<usize>().ok()?),
        Some(("@@@KAYO_HOOK_ERR", len)) => (false, len.parse::<usize>().ok()?),
        _ => return None,
    };
    let mut body = vec![0u8; len.checked_add(1)?];
    input.read_exact(&mut body).ok()?;
    if body.pop() != Some(b'\n') || !ok {
        return None;
    }
    String::from_utf8(body).ok()
}

"#
    };
}

#[cfg(test)]
const NATIVE_HOOK_STDIO_SRC: &str = native_hook_stdio_src!();

const HOOK_REQUEST_PREFIX: &str = "@@@KAYO_HOOK ";
const MAX_HOOK_FRAME_BYTES: usize = 64 << 20;

fn parse_frame_len(digits: &str) -> Option<usize> {
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    digits.parse().ok()
}

fn parse_netstrings(mut rest: &str) -> Option<Vec<String>> {
    let mut fields = Vec::new();
    while !rest.is_empty() {
        let (len, tail) = rest.split_once(':')?;
        let len = parse_frame_len(len)?;
        let field = tail.get(..len)?;
        rest = tail.get(len..)?.strip_prefix(',')?;
        fields.push(field.to_owned());
    }
    Some(fields)
}

/// Reads the body of a hook request whose header `@@@KAYO_HOOK <len>` has already been consumed.
/// Returns `None` on any framing violation, which callers treat as a fatal protocol error.
fn read_hook_request(reader: &mut impl std::io::BufRead, len: &str) -> Option<Vec<String>> {
    let len = parse_frame_len(len).filter(|&n| n <= MAX_HOOK_FRAME_BYTES)?;
    let mut body = vec![0u8; len.checked_add(1)?];
    reader.read_exact(&mut body).ok()?;
    if body.pop() != Some(b'\n') {
        return None;
    }
    parse_netstrings(&String::from_utf8(body).ok()?)
}

fn hook_reply_frame(reply: Option<&str>) -> String {
    reply.map_or_else(
        || "@@@KAYO_HOOK_ERR 0\n\n".to_owned(),
        |v| format!("@@@KAYO_HOOK_OK {}\n{v}\n", v.len()),
    )
}

/// Answers one framed hook request on `child_stdin`, recording a [`hook_stop`] in
/// `stop`. Returns `false` when the stream must be abandoned (malformed frame or closed
/// pipe).
fn answer_hook_request(
    reader: &mut impl std::io::BufRead,
    len: &str,
    child_stdin: &mut impl std::io::Write,
    core: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    stop: &mut Option<CanonicalOutcome>,
) -> bool {
    let Some(fields) = read_hook_request(reader, len) else {
        return false;
    };
    let reply = match fields.as_slice() {
        [hook, op, args @ ..] => {
            let args: Vec<&str> = args.iter().map(String::as_str).collect();
            wire_hook_reply(core, wasm_hooks, hook, op, &args, stop)
        }
        _ => None,
    };
    let msg = hook_reply_frame(reply.as_deref());
    child_stdin.write_all(msg.as_bytes()).is_ok() && child_stdin.flush().is_ok()
}

const NATIVE_BATCH_HOOK_DRIVER_SRC: &str = concat!(
    native_hook_stdio_src!(),
    r#"fn main() {
    std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(|| {
            for idx in 0..spec::__kayo_batch_len() {
                let res = spec::__kayo_batch_run(idx, Some(dispatch_via_stdio));
                let mut out = std::io::stdout().lock();
                writeln!(out, "@@@KAYO_VEC {idx} {}", res.len()).unwrap();
                out.write_all(res.as_bytes()).unwrap();
                writeln!(out).unwrap();
                out.flush().unwrap();
            }
        })
        .expect("spawn native batch hook worker")
        .join()
        .expect("native batch hook worker panicked");
}
"#
);

/// Checks the `NativeLayer` contract from the emitter's own [`NativeEmitReport`] instead of
/// scanning source text, so string literals and identifiers can never trip it. rustc enforces
/// the report's `forbid_unsafe` and stub-free guarantees when compiling the library, and the
/// compile commands link only `kayo_native_rt`, so no interpreter can be imported.
pub(super) fn validate_native_lib(core: &CoreProgram, src: &str) -> Result<(), CanonicalOutcome> {
    let report = NativeEmitReport::of_emitted(src);
    if !report.no_std || !report.forbid_unsafe {
        return Err(CanonicalOutcome::Error {
            message: "NativeLayer violated #![no_std] / zero-unsafe contract".to_owned(),
        });
    }
    if report.uses_todo || report.uses_unimplemented {
        return Err(CanonicalOutcome::Incomplete {
            reason: "native-contains-unimplemented".to_owned(),
        });
    }
    if let Err(message) = check_native_idents(core) {
        return Err(CanonicalOutcome::Error { message });
    }
    for machine in &core.machines {
        let step = format!("pub fn __kayo_step_{}(", machine.name);
        if !src.lines().any(|line| line.starts_with(&step)) {
            return Err(CanonicalOutcome::Incomplete {
                reason: "native-stubbed-machine".to_owned(),
            });
        }
    }
    Ok(())
}

fn eval_core_native_batch_with_hooks(
    base_core: &CoreProgram,
    tests: &[&TestDecl],
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: &[NormativeLimits],
) -> Vec<CanonicalOutcome> {
    let executable = match comparison_program(base_core, Some(tests)) {
        Ok(core) => core,
        Err(error) => {
            let message = format!("native batch requires unsupported grammar: {error}");
            return vec![CanonicalOutcome::Error { message }; tests.len()];
        }
    };
    let base_core = executable.as_ref().unwrap_or(base_core);
    let mono = match super::backend::native::native_batch(base_core, tests) {
        Ok(mono) => mono,
        Err(error) => return vec![no_closed_program(&error); tests.len()],
    };
    let mono_tests: Vec<&TestDecl>;
    let (base_core, tests) = match &mono {
        Some(program) => {
            mono_tests = program.tests.iter().collect();
            (program, mono_tests.as_slice())
        }
        None => (base_core, tests),
    };
    if wasm_hooks.is_empty()
        && let Some(results) = super::native_runner::evaluate(base_core, tests, limits)
    {
        return results;
    }
    let count = tests.len();
    let cases: Vec<_> = tests.iter().copied().zip(limits.iter().copied()).collect();
    let lib_src = emit_batch_native_lib_with_limits(base_core, &cases);
    if let Err(outcome) = validate_native_lib(base_core, &lib_src) {
        return vec![outcome; count];
    }

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "kayo-cmp-native-batch-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    if let Err(e) = fs::create_dir_all(&dir) {
        return vec![
            CanonicalOutcome::Error {
                message: format!("temp dir failed: {e}"),
            };
            count
        ];
    }
    let out = compile_and_exec_native_batch(&dir, &lib_src, base_core, count, wasm_hooks);
    let _ = fs::remove_dir_all(&dir);
    out
}

fn compile_native_driver(
    dir: &Path,
    lib_src: &str,
    driver_src: &str,
) -> Result<PathBuf, CanonicalOutcome> {
    let lib_path = dir.join("spec.rs");
    let rlib_path = dir.join("libspec.rlib");
    let driver_path = dir.join("driver.rs");
    let bin_path = dir.join("driver");
    fs::write(&lib_path, lib_src).map_err(|e| CanonicalOutcome::Error {
        message: format!("write spec.rs: {e}"),
    })?;
    let lib_out = native_rustc(dir)
        .map_err(|message| CanonicalOutcome::Error { message })?
        .timeout(COMPILER_TIMEOUT)
        .args([
            "--edition=2024",
            "--crate-type=lib",
            "--crate-name=spec",
            "-C",
            "opt-level=0",
            "-C",
            "overflow-checks=off",
            "-C",
            "debug-assertions=off",
            "-D",
            "warnings",
            "-o",
        ])
        .arg(&rlib_path)
        .arg(&lib_path)
        .run()
        .map_err(|err| tool_failure("rustc", &err))?;
    if !lib_out.success() {
        return Err(CanonicalOutcome::Error {
            message: format!("rustc batch lib failed: {}", lib_out.stderr_lossy().trim()),
        });
    }
    fs::write(&driver_path, driver_src).map_err(|e| CanonicalOutcome::Error {
        message: format!("write driver.rs: {e}"),
    })?;
    let bin_out = native_rustc(dir)
        .map_err(|message| CanonicalOutcome::Error { message })?
        .timeout(COMPILER_TIMEOUT)
        .args([
            "--edition=2024",
            "-C",
            "opt-level=0",
            "-C",
            "overflow-checks=off",
            "-C",
            "debug-assertions=off",
            "-o",
        ])
        .arg(&bin_path)
        .arg("--extern")
        .arg(format!("spec={}", rlib_path.display()))
        .arg(&driver_path)
        .run()
        .map_err(|err| tool_failure("rustc", &err))?;
    if !bin_out.success() {
        return Err(CanonicalOutcome::Error {
            message: format!(
                "rustc batch driver failed: {}",
                bin_out.stderr_lossy().trim()
            ),
        });
    }
    Ok(bin_path)
}

fn compile_and_exec_native_batch(
    dir: &Path,
    lib_src: &str,
    core: &CoreProgram,
    count: usize,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> Vec<CanonicalOutcome> {
    let driver_src = if wasm_hooks.is_empty() {
        NATIVE_BATCH_DRIVER_SRC
    } else {
        NATIVE_BATCH_HOOK_DRIVER_SRC
    };
    let bin_path = match compile_native_driver(dir, lib_src, driver_src) {
        Ok(p) => p,
        Err(outcome) => return vec![outcome; count],
    };
    if !wasm_hooks.is_empty() {
        return run_native_batch_driver_with_hooks(&bin_path, core, count, wasm_hooks);
    }
    let Ok(run_out) = kayo_process::ProcessSpec::new(&bin_path)
        .timeout(std::time::Duration::from_secs(300))
        .run()
    else {
        return vec![
            CanonicalOutcome::Error {
                message: "failed to execute compiled native batch driver".to_owned(),
            };
            count
        ];
    };
    if !run_out.success() {
        return vec![
            CanonicalOutcome::Error {
                message: format!(
                    "native batch driver panicked: {}",
                    run_out.stderr_lossy().trim()
                ),
            };
            count
        ];
    }
    parse_batch_framed_outputs(&run_out.stdout, count)
}

fn run_native_batch_driver_with_hooks(
    bin_path: &Path,
    core: &CoreProgram,
    count: usize,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> Vec<CanonicalOutcome> {
    use std::io::Read as _;

    let Ok(mut child) =
        kayo_process::StreamingChild::spawn(&kayo_process::ProcessSpec::new(bin_path))
    else {
        return vec![
            CanonicalOutcome::Error {
                message: "failed to spawn compiled native batch driver".to_owned(),
            };
            count
        ];
    };
    let Some(mut child_stdin) = child.take_stdin() else {
        return vec![
            CanonicalOutcome::Error {
                message: "native batch driver missing stdin pipe".to_owned(),
            };
            count
        ];
    };
    let Some(child_stdout) = child.take_stdout() else {
        return vec![
            CanonicalOutcome::Error {
                message: "native batch driver missing stdout pipe".to_owned(),
            };
            count
        ];
    };

    let mut results = vec![
        CanonicalOutcome::Error {
            message: "native batch driver did not emit result for vector".to_owned(),
        };
        count
    ];
    let mut stop = None;
    let mut reader = BufReader::new(child_stdout);
    let mut line = String::new();
    loop {
        line.clear();
        let Ok(n) = reader.read_line(&mut line) else {
            break;
        };
        if n == 0 {
            break;
        }
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if let Some(len) = trimmed.strip_prefix(HOOK_REQUEST_PREFIX) {
            if !answer_hook_request(
                &mut reader,
                len,
                &mut child_stdin,
                core,
                wasm_hooks,
                &mut stop,
            ) {
                break;
            }
        } else if let Some(rest) = trimmed.strip_prefix("@@@KAYO_VEC ") {
            let mut parts = rest.split_whitespace();
            let idx = parts.next().and_then(|s| s.parse::<usize>().ok());
            let byte_len = parts.next().and_then(|s| s.parse::<usize>().ok());
            if let (Some(i), Some(len)) = (idx, byte_len) {
                let mut buf = vec![0u8; len];
                if reader.read_exact(&mut buf).is_err() {
                    break;
                }
                let mut nl = String::new();
                let _ = reader.read_line(&mut nl);
                if i < count {
                    let payload = String::from_utf8_lossy(&buf);
                    results[i] = stop
                        .take()
                        .unwrap_or_else(|| parse_canonical_line(payload.trim()));
                }
            }
        }
    }
    drop(child_stdin);
    let _ = child.wait();
    results
}

fn parse_batch_framed_outputs(bytes: &[u8], count: usize) -> Vec<CanonicalOutcome> {
    parse_batch_frames(bytes, count)
        .into_iter()
        .map(|row| {
            row.unwrap_or_else(|| CanonicalOutcome::Error {
                message: "batch runner omitted vector output".to_owned(),
            })
        })
        .collect()
}

fn parse_batch_frames(bytes: &[u8], count: usize) -> Vec<Option<CanonicalOutcome>> {
    use std::io::Read as _;

    let mut results = vec![None; count];
    let mut reader = BufReader::new(bytes);
    let mut line = String::new();
    loop {
        line.clear();
        let Ok(n) = reader.read_line(&mut line) else {
            break;
        };
        if n == 0 {
            break;
        }
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if let Some(rest) = trimmed.strip_prefix("@@@KAYO_VEC ") {
            let mut parts = rest.split_whitespace();
            let idx = parts.next().and_then(|s| s.parse::<usize>().ok());
            let byte_len = parts.next().and_then(|s| s.parse::<usize>().ok());
            if let (Some(i), Some(len)) = (idx, byte_len) {
                let mut buf = vec![0u8; len];
                if reader.read_exact(&mut buf).is_err() {
                    break;
                }
                let mut nl = String::new();
                let _ = reader.read_line(&mut nl);
                if i < count {
                    let payload = String::from_utf8_lossy(&buf);
                    results[i] = Some(parse_canonical_line(payload.trim()));
                }
            }
        }
    }
    results
}

// Only comparison code is imported. Live proof audits still build, export
// and replay the package independently. Never cache test results here.
fn lean_module(source: &str) -> std::io::Result<LeanModule> {
    static VERSION: std::sync::OnceLock<Result<Vec<u8>, String>> = std::sync::OnceLock::new();
    let version = VERSION
        .get_or_init(|| {
            let result = lean_spec()
                .arg("--version")
                .run()
                .map_err(|err| err.to_string())?;
            if !result.success() {
                return Err(result.stderr_lossy());
            }
            Ok(result.stdout)
        })
        .as_ref()
        .map_err(|e| std::io::Error::other(e.clone()))?;
    let mut hash = blake3::Hasher::new();
    for field in [version.as_slice(), source.as_bytes()] {
        kayo_cas_core::update_len_prefixed(&mut hash, field);
    }
    let root = std::env::home_dir()
        .ok_or_else(|| std::io::Error::other("no Lean comparison cache directory"))?
        .join(".cache/kayo/lean-compare")
        .join(LEAN_CACHE_LAYOUT);
    fs::create_dir_all(&root)?;
    let mut published = false;
    let module = locked_lean_module(&root, hash.finalize().to_hex().as_str(), |dir| {
        published = true;
        let src = dir.join("KayoCompare.lean");
        fs::write(&src, source)?;
        let built = lean_spec()
            .arg(format!("--root={}", dir.display()))
            .arg("-o")
            .arg(dir.join(LEAN_MODULE))
            .arg(src)
            .timeout(std::time::Duration::from_secs(300))
            .run()
            .map_err(std::io::Error::other)?;
        if built.success() {
            Ok(())
        } else {
            Err(std::io::Error::other(format!(
                "Lean module build failed: {}{}",
                built.stdout_lossy(),
                built.stderr_lossy()
            )))
        }
    })?;
    if published
        && let Err(err) = evict_lean_modules(&root, LEAN_CACHE_MAX_BYTES, LEAN_CACHE_GRACE)
    {
        eprintln!("Lean comparison cache eviction failed: {err}");
    }
    Ok(module)
}

const LEAN_MODULE: &str = "KayoCompare.olean";
/// Subdirectory of the Lean comparison cache whose users all hold entry locks. Releases that use
/// the parent directory without locks never see an entry removed.
const LEAN_CACHE_LAYOUT: &str = "lru-1";
/// Size the cache is reduced to after each publication.
const LEAN_CACHE_MAX_BYTES: u64 = 4 << 30;
/// Entries used more recently than this are never evicted: the 300 s run timeout and a margin.
const LEAN_CACHE_GRACE: std::time::Duration = std::time::Duration::from_secs(600);

/// Compiled Lean module that no process evicts while this value is alive.
struct LeanModule {
    dir: PathBuf,
    _shared: fs::File,
}

fn open_lean_lock(root: &Path, key: &str) -> std::io::Result<fs::File> {
    fs::File::options()
        .create(true)
        .append(true)
        .open(root.join(format!("{key}.lock")))
}

/// Returns entry `key` of `root` under a shared lock, first running `build` on a private
/// directory if the entry is absent.
///
/// `{key}.build.lock` serializes builders and is only acquired while `{key}.lock` is not held, so
/// the lock order is always `{key}.build.lock`, then `{key}.lock`. Builders that wait for another
/// build then take `{key}.lock` shared, so they never wait for the users of the built entry.
/// `{key}.lock` is exclusive only to publish an absent entry or to evict one.
///
/// The modification time of `{key}.lock` is the last use of the entry. Lock files are never
/// removed, so every process locks the same file.
fn locked_lean_module(
    root: &Path,
    key: &str,
    mut build: impl FnMut(&Path) -> std::io::Result<()>,
) -> std::io::Result<LeanModule> {
    let dir = root.join(key);
    let lock = open_lean_lock(root, key)?;
    let lock_present = || -> std::io::Result<bool> {
        lock.lock_shared()?;
        if dir.join(LEAN_MODULE).is_file() {
            lock.set_modified(std::time::SystemTime::now())?;
            return Ok(true);
        }
        lock.unlock()?;
        Ok(false)
    };
    if lock_present()? {
        return Ok(LeanModule { dir, _shared: lock });
    }
    let build_lock = open_lean_lock(root, &format!("{key}.build"))?;
    build_lock.lock()?;
    // Converting a held lock is unspecified and may deadlock, so publication releases the
    // exclusive lock. The entry can be evicted before the shared lock is acquired.
    while !lock_present()? {
        let temp = tempfile::tempdir_in(root)?;
        build(temp.path())?;
        if !temp.path().join(LEAN_MODULE).is_file() {
            return Err(std::io::Error::other("Lean module build produced no .olean"));
        }
        lock.lock()?;
        if !dir.join(LEAN_MODULE).is_file() {
            if dir.try_exists()? {
                fs::remove_dir_all(&dir)?;
            }
            fs::rename(temp.path(), &dir)?;
        }
        lock.set_modified(std::time::SystemTime::now())?;
        lock.unlock()?;
    }
    drop(build_lock);
    Ok(LeanModule { dir, _shared: lock })
}

/// Removes the least recently used entries of `root` until the rest fit in `max_bytes`, keeping
/// entries that are locked or were used within `grace`.
fn evict_lean_modules(
    root: &Path,
    max_bytes: u64,
    grace: std::time::Duration,
) -> std::io::Result<()> {
    let mut entries = Vec::new();
    let mut total = 0;
    for entry in fs::read_dir(root)?.flatten() {
        let Ok(key) = entry.file_name().into_string() else {
            continue;
        };
        if blake3::Hash::from_hex(&key).is_err() {
            continue;
        }
        let Ok(files) = fs::read_dir(entry.path()) else {
            continue;
        };
        let bytes: u64 = files.flatten().filter_map(|f| f.metadata().ok()).map(|m| m.len()).sum();
        total += bytes;
        let Ok(used) = fs::metadata(root.join(format!("{key}.lock")))
            .or_else(|_| entry.metadata())
            .and_then(|m| m.modified())
        else {
            continue;
        };
        entries.push((used, key, bytes));
    }
    entries.sort();
    let now = std::time::SystemTime::now();
    for (used, key, bytes) in entries {
        if total <= max_bytes || now.duration_since(used).map_or(true, |age| age < grace) {
            break;
        }
        let lock = open_lean_lock(root, &key)?;
        if lock.try_lock().is_err() || lock.metadata()?.modified()? != used {
            continue;
        }
        match fs::remove_dir_all(root.join(&key)) {
            Err(err) if err.kind() != std::io::ErrorKind::NotFound => return Err(err),
            _ => total -= bytes,
        }
    }
    Ok(())
}

/// Emitted prelude shared by every test file, and its compiled module.
fn lean_prelude() -> Option<(&'static str, LeanModule)> {
    use super::backend::lean::{prelude, project};
    static PREFIX: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    static PREFIX_FAILED: std::sync::atomic::AtomicBool =
        std::sync::atomic::AtomicBool::new(false);
    let prefix = PREFIX.get_or_init(|| {
        let mut common = String::new();
        prelude::common(&mut common);
        common.replace_range(..prelude::OPTIONS.len(), project::options());
        common
    });
    if PREFIX_FAILED.load(Ordering::Relaxed) {
        return None;
    }
    lean_module(prefix)
        .inspect_err(|err| {
            PREFIX_FAILED.store(true, Ordering::Relaxed);
            eprintln!("Lean prelude cache failed, falling back to full source: {err}");
        })
        .ok()
        .map(|module| (prefix.as_str(), module))
}

/// Command and file contents that run `source`. The returned module must outlive the run.
fn lean_driver_source(
    source: &str,
    boundary: Option<usize>,
) -> (
    kayo_process::ProcessSpec,
    std::borrow::Cow<'_, str>,
    Option<LeanModule>,
) {
    let opts = super::backend::lean::project::options();
    if let Some(boundary) = boundary {
        let (world, tests) = source.split_at(boundary);
        if let Ok(module) = lean_module(&format!("{world}end KayoSpec\n")).inspect_err(|err| {
            eprintln!("Lean comparison cache failed, falling back to the shared prelude: {err}");
        }) {
            let body = format!("import KayoCompare\n{opts}namespace KayoSpec\n{tests}");
            let command = lean_spec().env("LEAN_PATH", &module.dir);
            return (command, body.into(), Some(module));
        }
    }
    let Some((prefix, module)) = lean_prelude() else {
        return (lean_spec(), source.into(), None);
    };
    let Some(rest) = source.strip_prefix(prefix) else {
        eprintln!("Lean comparison prelude mismatch, falling back to full source");
        return (lean_spec(), source.into(), None);
    };
    let body = format!("import KayoCompare\n{opts}{rest}");
    let command = lean_spec().env("LEAN_PATH", &module.dir);
    (command, body.into(), Some(module))
}

fn eval_core_lean_batch(base_core: &CoreProgram, tests: &[&TestDecl]) -> Vec<CanonicalOutcome> {
    let count = tests.len();
    let (lean_src, boundary) = match batch_source(base_core, tests) {
        Ok(s) => s,
        Err(e) => {
            let outcome = match super::backend::native::native_batch(base_core, tests) {
                Err(closing) => no_closed_program(&closing),
                Ok(_) => CanonicalOutcome::Error {
                    message: format!("LeanBackend batch emit failed: {e}"),
                },
            };
            return vec![outcome; count];
        }
    };
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("kayo-cmp-lean-batch-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    if let Err(e) = fs::create_dir_all(&dir) {
        return vec![
            CanonicalOutcome::Error {
                message: format!("temp dir failed: {e}"),
            };
            count
        ];
    }
    let file_path = dir.join("Spec.lean");
    let (command, lean_src, module) = lean_driver_source(&lean_src, Some(boundary));
    if let Err(e) = fs::write(&file_path, lean_src.as_bytes()) {
        let _ = fs::remove_dir_all(&dir);
        return vec![
            CanonicalOutcome::Error {
                message: format!("write Spec.lean: {e}"),
            };
            count
        ];
    }
    let run = command
        .arg("--run")
        .arg(&file_path)
        .timeout(std::time::Duration::from_secs(300))
        .run();
    drop(module);
    let _ = fs::remove_dir_all(&dir);
    let out = match run {
        Ok(out) => out,
        Err(err) => return vec![tool_failure("lean", &err); count],
    };
    if !out.success() {
        return vec![
            CanonicalOutcome::Error {
                message: format!("lean --run batch failed: {}", failure_detail(&out)),
            };
            count
        ];
    }
    parse_batch_framed_outputs(&out.stdout, count)
}

const NATIVE_HOOK_DRIVER_SRC: &str = concat!(
    native_hook_stdio_src!(),
    r#"fn main() {
    let out = std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(|| spec::__kayo_test_main_with_ext(Some(dispatch_via_stdio)))
        .expect("spawn native hook worker")
        .join()
        .expect("native hook worker panicked");
    println!("{out}");
}
"#
);

fn run_native_driver_with_hooks(
    bin_path: &Path,
    core: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> CanonicalOutcome {
    let Ok(mut child) =
        kayo_process::StreamingChild::spawn(&kayo_process::ProcessSpec::new(bin_path))
    else {
        return CanonicalOutcome::Error {
            message: "failed to spawn compiled native driver".to_owned(),
        };
    };
    let Some(mut child_stdin) = child.take_stdin() else {
        return CanonicalOutcome::Error {
            message: "native driver missing stdin pipe".to_owned(),
        };
    };
    let Some(child_stdout) = child.take_stdout() else {
        return CanonicalOutcome::Error {
            message: "native driver missing stdout pipe".to_owned(),
        };
    };

    let mut stop = None;
    let mut reader = BufReader::new(child_stdout);
    let mut final_line = String::new();
    let mut line = String::new();
    loop {
        line.clear();
        let Ok(n) = reader.read_line(&mut line) else {
            break;
        };
        if n == 0 {
            break;
        }
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if let Some(len) = trimmed.strip_prefix(HOOK_REQUEST_PREFIX) {
            if !answer_hook_request(
                &mut reader,
                len,
                &mut child_stdin,
                core,
                wasm_hooks,
                &mut stop,
            ) {
                break;
            }
        } else if !trimmed.is_empty() {
            trimmed.clone_into(&mut final_line);
        }
    }
    drop(child_stdin);
    let Ok(status) = child.wait() else {
        return CanonicalOutcome::Error {
            message: "failed waiting for native driver".to_owned(),
        };
    };
    if !status.success() {
        return CanonicalOutcome::Error {
            message: format!("native driver exited with {status}"),
        };
    }
    stop.unwrap_or_else(|| parse_canonical_line(&final_line))
}

/// Outcome of the whole run when a hook ends without a result: the driver only sees a refused hook,
/// so its own outcome does not describe the run.
fn hook_stop(flow: &EvalFlow) -> Option<CanonicalOutcome> {
    match flow {
        EvalFlow::Incomplete(reason) => Some(CanonicalOutcome::Incomplete {
            reason: reason.clone(),
        }),
        EvalFlow::SoundnessFault(reason) => Some(CanonicalOutcome::SoundnessFault {
            reason: reason.clone(),
        }),
        EvalFlow::Ok(_) | EvalFlow::PropNone | EvalFlow::PropErr(_) | EvalFlow::Refused(_) => None,
    }
}

/// Dispatches one decoded hook call, returning the wire reply value or `None` for a refusal.
/// Records the first [`hook_stop`] in `stop`.
fn wire_hook_reply(
    core: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    hook: &str,
    op: &str,
    args: &[&str],
    stop: &mut Option<CanonicalOutcome>,
) -> Option<String> {
    let flow = dispatch_wire_hook_call(core, wasm_hooks, hook, op, args)?;
    if stop.is_none() {
        *stop = hook_stop(&flow);
    }
    match flow {
        EvalFlow::Ok(value) => Some(format_wire_val(&value)),
        _ => None,
    }
}

fn dispatch_wire_hook_call(
    core: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    hook_name: &str,
    op_name: &str,
    raw_args: &[&str],
) -> Option<EvalFlow> {
    let runtime = wasm_hooks.get(hook_name)?;
    let hook_decl = core.hooks.iter().find(|h| h.name == hook_name)?;
    let (entry_idx, fn_sig) = hook_decl
        .fns
        .iter()
        .enumerate()
        .find(|(_, f)| f.name == op_name)?;
    if raw_args.len() != fn_sig.params.len() {
        return None;
    }
    let mut vals = Vec::with_capacity(raw_args.len());
    for (raw, p) in raw_args.iter().zip(&fn_sig.params) {
        vals.push(parse_wire_val(raw, &p.ty)?);
    }
    Some(eval_wasm_hook_runtime(
        runtime,
        hook_name,
        op_name,
        u32::try_from(entry_idx).ok()?,
        &fn_sig.params.iter().map(|p| p.ty.clone()).collect::<Vec<_>>(),
        &fn_sig.ret_ty,
        &vals,
    ))
}

fn parse_wire_val(raw: &str, ty: &TypeExpr) -> Option<Val> {
    match ty {
        TypeExpr::Unit => Some(Val::Unit),
        TypeExpr::Bool => match raw {
            "true" => Some(Val::Bool(true)),
            "false" => Some(Val::Bool(false)),
            _ => None,
        },
        TypeExpr::Int => raw.parse().ok().map(Val::Z),
        TypeExpr::U256 => KayoU256::from_str_radix(raw, 10).map(Val::U256),
        TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 | TypeExpr::I64 => {
            let n = raw.parse::<i128>().ok()?;
            Some(Val::Int(IntWidth::from_type(ty), n))
        }
        TypeExpr::Str => Some(Val::str(raw)),
        TypeExpr::Bytes => decode_hex_bytes(raw).map(|bs| Val::Bytes(Arc::new(bs))),
        TypeExpr::Named(enum_name, args) if args.is_empty() => {
            Some(Val::ctor(enum_name.clone(), raw, Vec::new()))
        }
        _ => None,
    }
}

fn format_wire_val(v: &Val) -> String {
    match v {
        Val::Bool(b) => b.to_string(),
        Val::Z(n) => n.to_string(),
        Val::Int(_, n) => n.to_string(),
        Val::U256(u) => u.to_dec_string(),
        Val::Str(s) => String::clone(s),
        Val::Bytes(bs) => encode_hex_bytes(bs),
        _ => String::new(),
    }
}

fn encode_hex_bytes(bs: &[u8]) -> String {
    let mut out = String::with_capacity(bs.len() * 2);
    for &b in bs {
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn decode_hex_bytes(hex: &str) -> Option<Vec<u8>> {
    let bs = hex.as_bytes();
    if !bs.len().is_multiple_of(2) {
        return None;
    }
    let mut out = Vec::with_capacity(bs.len() / 2);
    let nib = |c: u8| -> Option<u8> {
        match c {
            b'0'..=b'9' => Some(c - b'0'),
            b'a'..=b'f' => Some(c - b'a' + 10),
            b'A'..=b'F' => Some(c - b'A' + 10),
            _ => None,
        }
    };
    let mut i = 0;
    while i < bs.len() {
        out.push((nib(bs[i])? << 4) | nib(bs[i + 1])?);
        i += 2;
    }
    Some(out)
}

fn symbolic_hook_result(res: Val) -> Result<Option<ExternalHookValue>, String> {
    let ext_res = match res {
        Val::Bool(b) => ExternalHookValue::Bool(b),
        Val::Str(s) => ExternalHookValue::String(Arc::unwrap_or_clone(s)),
        Val::U256(u) => {
            let dec = u.to_dec_string();
            let si = SmallInt::parse_radix(&dec, 10)
                .map_err(|e| format!("u256 to SmallInt failed: {e}"))?;
            ExternalHookValue::Int(si)
        }
        Val::Z(n) => ExternalHookValue::Int(
            SmallInt::parse_radix(&n.to_string(), 10)
                .map_err(|e| format!("int to SmallInt failed: {e}"))?,
        ),
        Val::Int(_, n) => {
            let si = SmallInt::parse_radix(&n.to_string(), 10)
                .map_err(|e| format!("int to SmallInt failed: {e}"))?;
            ExternalHookValue::Int(si)
        }
        _ => return Ok(None),
    };
    Ok(Some(ext_res))
}

fn build_symbolic_external_hooks(
    core: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    stop: &Arc<std::sync::OnceLock<CanonicalOutcome>>,
) -> ExternalHookRegistry {
    let mut enabled_pairs = std::collections::BTreeSet::new();
    let mut reg = ExternalHookRegistry::new();

    for h in &core.hooks {
        let Some(runtime) = wasm_hooks.get(&h.name) else {
            continue;
        };
        for (idx, f) in h.fns.iter().enumerate() {
            enabled_pairs.insert((h.name.clone(), f.name.clone()));
            let hook_key = format!("KAYO.{}.{}", h.name, f.name);
            let runtime_c = Arc::clone(runtime);
            let hname = h.name.clone();
            let opname = f.name.clone();
            let param_tys: Vec<TypeExpr> = f.params.iter().map(|p| p.ty.clone()).collect();
            let ret_ty = f.ret_ty.clone();
            let entry_idx = u32::try_from(idx).unwrap_or(0);

            let stop = Arc::clone(stop);
            reg = reg.with_hook(hook_key, move |ext_args| {
                if ext_args.len() != param_tys.len() {
                    return Ok(None);
                }
                let mut vals = Vec::with_capacity(ext_args.len());
                for (ea, pty) in ext_args.iter().zip(&param_tys) {
                    let v = match (ea, pty) {
                        (ExternalHookValue::Bool(b), TypeExpr::Bool) => Val::Bool(*b),
                        (ExternalHookValue::String(s), TypeExpr::Str) => Val::str(s.clone()),
                        (ExternalHookValue::String(variant), TypeExpr::Named(ename, args))
                            if args.is_empty() =>
                        {
                            Val::ctor(ename.clone(), variant.clone(), Vec::new())
                        }
                        (ExternalHookValue::String(hex), TypeExpr::Bytes) => {
                            let Some(bs) = decode_hex_bytes(hex) else {
                                return Err("invalid hex bytes argument".to_owned());
                            };
                            Val::Bytes(Arc::new(bs))
                        }
                        (ExternalHookValue::Int(si), TypeExpr::U256) => {
                            let Some(u) = KayoU256::from_str_radix(&si.to_string(), 10) else {
                                return Err("invalid U256 argument".to_owned());
                            };
                            Val::U256(u)
                        }
                        (ExternalHookValue::Int(si), TypeExpr::Int) => Val::Z(
                            si.to_string()
                                .parse()
                                .map_err(|()| "invalid integer".to_owned())?,
                        ),
                        (ExternalHookValue::Int(si), ty) => {
                            let Ok(n) = si.to_string().parse::<i128>() else {
                                return Err("invalid int argument".to_owned());
                            };
                            Val::Int(IntWidth::from_type(ty), n)
                        }
                        _ => return Ok(None),
                    };
                    vals.push(v);
                }
                let flow = eval_wasm_hook_runtime(
                    &runtime_c,
                    &hname,
                    &opname,
                    entry_idx,
                    &param_tys,
                    &ret_ty,
                    &vals,
                );
                if let Some(outcome) = hook_stop(&flow) {
                    let reason = format!("{outcome:?}");
                    let _ = stop.set(outcome);
                    return Err(reason);
                }
                match flow {
                    EvalFlow::Ok(value) => symbolic_hook_result(value),
                    _ => Ok(None),
                }
            });
        }
    }

    reg.with_hook("KAYO.hookEnabled", move |args| {
        let [ExternalHookValue::String(h), ExternalHookValue::String(o)] = args else {
            return Ok(Some(ExternalHookValue::Bool(false)));
        };
        Ok(Some(ExternalHookValue::Bool(
            enabled_pairs.contains(&(h.clone(), o.clone())),
        )))
    })
}

/// Extract the code and any explicit phase from a projected refusal.
#[must_use]
pub fn parse_refusal(line: &str) -> Option<(&str, Option<RefusalPhase>)> {
    let body = line.strip_prefix("refused:")?.trim();
    Some(match body.split_once(':') {
        Some(("static", code)) => (code, Some(RefusalPhase::Static)),
        Some(("runtime", code)) => (code, Some(RefusalPhase::Runtime)),
        _ => (body, None),
    })
}

/// Parse a `finished:<val>` or `refused:<code>` line emitted by an external leg.
#[must_use]
pub fn parse_canonical_line(line: &str) -> CanonicalOutcome {
    if let Some(val) = line.strip_prefix("finished:") {
        CanonicalOutcome::Finished {
            value: val.trim().to_owned(),
        }
    } else if let Some((code, phase)) = parse_refusal(line) {
        CanonicalOutcome::Refused {
            code: code.to_owned(),
            phase: phase.unwrap_or(RefusalPhase::Runtime),
        }
    } else if let Some(reason) = line.strip_prefix("incomplete:") {
        CanonicalOutcome::Incomplete {
            reason: reason.trim().to_owned(),
        }
    } else if line == "timeout" {
        CanonicalOutcome::Incomplete {
            reason: "timeout".to_owned(),
        }
    } else {
        CanonicalOutcome::Error {
            message: format!("malformed canonical outcome line: `{line}`"),
        }
    }
}

fn lean_spec() -> kayo_process::ProcessSpec {
    let mut spec = kayo_process::ProcessSpec::new("lean");
    if let Some(dir) =
        kayo_process::find_repo_resource(Some("KAYO_PRELUDE_DIR"), "lean/kayo-prelude")
    {
        spec = spec.current_dir(dir);
    }
    spec
}

const EMBEDDED_LEAN_TOOLCHAIN: &str = include_str!("../../../../lean/kayo-prelude/lean-toolchain");

/// Repository Lean toolchain identifier.
#[must_use]
pub fn pinned_lean_toolchain() -> String {
    ["kore-in-lean/lean-toolchain", "lean/kayo-prelude/lean-toolchain"]
        .into_iter()
        .filter_map(|rel| kayo_process::find_repo_resource(None, rel))
        .filter_map(|p| fs::read_to_string(p).ok())
        .map(|s| s.trim().to_owned())
        .find(|s| !s.is_empty())
        .unwrap_or_else(|| EMBEDDED_LEAN_TOOLCHAIN.trim().to_owned())
}

#[doc(hidden)]
#[must_use]
pub fn pinned_lean_version() -> String {
    pinned_lean_toolchain()
        .rsplit(':')
        .next()
        .unwrap_or_default()
        .to_owned()
}

/// Version of the same Lean executable used to run the emitted specification.
#[must_use]
pub fn lean_toolchain_version() -> Option<String> {
    static VERSION: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    VERSION
        .get_or_init(|| {
            let out = lean_spec()
                .arg("--version")
                .timeout(std::time::Duration::from_secs(15))
                .without_concurrency_limit()
                .run()
                .ok()?;
            if !out.success() {
                return None;
            }
            let text = out.stdout_lossy();
            let version = text
                .split_once("version ")?
                .1
                .split([',', ' ', ')'])
                .next()?;
            Some(format!("v{}", version.trim_start_matches('v')))
        })
        .clone()
}

fn missing_tool(tool: &str) -> NotRunReason {
    NotRunReason::ToolchainMissing {
        tool: tool.to_owned(),
    }
}

/// Wall-clock bound of one rustc run of the Native leg.
const COMPILER_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(300);

/// Outcome of a case whose `tool` process did not finish. Only an absent executable means that the
/// case did not run.
fn tool_failure(tool: &str, err: &kayo_process::ProcessError) -> CanonicalOutcome {
    if err.is_not_found() {
        CanonicalOutcome::NotRun {
            reason: missing_tool(tool),
        }
    } else if err.is_timed_out() {
        CanonicalOutcome::Incomplete {
            reason: format!("{tool}-timeout"),
        }
    } else {
        CanonicalOutcome::Error {
            message: format!("{tool}: {err}"),
        }
    }
}

/// Non-empty output streams of a failed process. Lean reports elaboration errors on stdout.
fn failure_detail(out: &kayo_process::ProcessOutput) -> String {
    let streams = [out.stdout_lossy(), out.stderr_lossy()];
    let parts: Vec<&str> = streams.iter().map(|s| s.trim()).filter(|s| !s.is_empty()).collect();
    parts.join("\n")
}

#[doc(hidden)]
#[must_use]
pub fn unavailable_reason(leg: CompareLeg) -> Option<NotRunReason> {
    if leg == CompareLeg::Native {
        return super::native_runner::rustc_version()
            .is_none()
            .then(|| missing_tool("rustc"));
    }
    if leg == CompareLeg::KoreLean && kore_lean_binary().is_none() {
        return Some(missing_tool("kore-lean"));
    }
    if !matches!(leg, CompareLeg::Lean | CompareLeg::KoreLean) {
        return None;
    }
    let Some(got) = lean_toolchain_version() else {
        return Some(missing_tool("lean"));
    };
    let want = pinned_lean_version();
    (want != got).then_some(NotRunReason::ToolchainMismatch { want, got })
}

/// Whether the detected Lean version matches the repository pin.
#[must_use]
pub fn lean_toolchain_available() -> bool {
    unavailable_reason(CompareLeg::Lean).is_none()
}

/// Gated `Spec.lean` for the first test of `core`, and the length of its World-1 prefix.
fn lean_test_source(core: &CoreProgram) -> Result<(String, usize), CanonicalOutcome> {
    let core = LeanClosingPolicy::Executable.close(core).map_err(|e| no_closed_program(&e))?;
    let (spec_lean, boundary) = single_source(&core).map_err(|e| CanonicalOutcome::Error {
        message: format!("LeanBackend::emit failed: {e}"),
    })?;

    // Anti-shortcut Gate 1: zero `sorry`, zero `axiom`, zero `unsafe`/`implemented_by`, `autoImplicit false`
    if !spec_lean.contains("set_option autoImplicit false")
        || spec_lean.contains("sorry")
        || spec_lean.contains("\naxiom ")
        || spec_lean.contains("\nunsafe ")
        || spec_lean.contains("implemented_by")
    {
        return Err(CanonicalOutcome::Error {
            message: "LeanLayer violated zero-sorry / zero-axiom / zero-unsafe / autoImplicit contract"
                .to_owned(),
        });
    }

    // Anti-shortcut Gate 2: reject stubbed `Step? := none` or `def law_... : Prop := True`
    if !core.machines.is_empty()
        && spec_lean.contains("Step? (c :")
        && spec_lean.contains("  none\n")
    {
        return Err(CanonicalOutcome::Incomplete {
            reason: "lean-stubbed-machine-step".to_owned(),
        });
    }
    if !core.laws.is_empty() && spec_lean.contains(": Prop := True") {
        return Err(CanonicalOutcome::Incomplete {
            reason: "lean-stubbed-laws".to_owned(),
        });
    }
    if !spec_lean.contains("def __kayo_test_main") {
        return Err(CanonicalOutcome::Incomplete {
            reason: "lean-no-eval-entry".to_owned(),
        });
    }

    Ok((spec_lean, boundary))
}

/// Runs the first test of `core`. `reusable_world` compiles World-1 into the shared cache, which
/// pays off only when more tests run against the same declarations.
fn eval_core_lean(core: &CoreProgram, reusable_world: bool) -> CanonicalOutcome {
    match lean_test_source(core) {
        Ok((source, boundary)) => {
            run_lean_spec_and_parse(&source, reusable_world.then_some(boundary))
        }
        Err(outcome) => outcome,
    }
}

fn run_lean_spec_and_parse(spec_src: &str, boundary: Option<usize>) -> CanonicalOutcome {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("kayo-cmp-lean-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    if let Err(e) = fs::create_dir_all(&dir) {
        return CanonicalOutcome::Error {
            message: format!("temp dir failed: {e}"),
        };
    }
    let outcome = exec_lean_driver(&dir, spec_src, boundary);
    let _ = fs::remove_dir_all(&dir);
    outcome
}

fn exec_lean_driver(dir: &Path, spec_src: &str, boundary: Option<usize>) -> CanonicalOutcome {
    let lean_path = dir.join("Driver.lean");
    let mut driver = String::with_capacity(spec_src.len() + 96);
    driver.push_str(spec_src);
    driver.push_str("\ndef main : IO Unit := IO.println KayoSpec.__kayo_test_main\n");
    let (command, driver, module) = lean_driver_source(&driver, boundary);
    if let Err(e) = fs::write(&lean_path, driver.as_bytes()) {
        return CanonicalOutcome::Error {
            message: format!("write Driver.lean: {e}"),
        };
    }
    let run = command
        .arg("--run")
        .arg(&lean_path)
        .timeout(std::time::Duration::from_secs(300))
        .run();
    drop(module);
    let out = match run {
        Ok(out) => out,
        Err(err) => return tool_failure("lean", &err),
    };
    if !out.success() {
        return CanonicalOutcome::Error {
            message: format!("lean --run failed: {}", failure_detail(&out)),
        };
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    let last_line = stdout
        .lines()
        .rev()
        .map(str::trim)
        .find(|l| !l.is_empty())
        .unwrap_or("");
    parse_canonical_line(last_line)
}

fn eval_core_tooling(core: &CoreProgram) -> CanonicalOutcome {
    let plain_hooks = core
        .hooks
        .iter()
        .filter(|h| h.generic_params.is_empty())
        .count();
    if core.grammars.is_empty() && plain_hooks == 0 {
        return CanonicalOutcome::NotApplicable;
    }
    let output = match ToolingBackend.emit(core) {
        Ok(o) => o,
        Err(e) => {
            return CanonicalOutcome::Error {
                message: format!("ToolingBackend::emit failed: {e}"),
            };
        }
    };
    if plain_hooks > 0 {
        let Some(wit_file) = output.files.iter().find(|f| f.path == "wit/hooks.wit") else {
            return CanonicalOutcome::Error {
                message: "missing wit/hooks.wit for spec with extern hooks".to_owned(),
            };
        };
        if let Err(e) = kayo_hooks::validate_wit_document(&wit_file.contents) {
            return CanonicalOutcome::Error {
                message: format!("generated wit/hooks.wit invalid: {e}"),
            };
        }
        if core.grammars.is_empty() {
            return CanonicalOutcome::Finished {
                value: format!("tooling(wit=ok,hooks={plain_hooks})"),
            };
        }
    }
    for g in &core.grammars {
        let slug = g.name.to_ascii_lowercase();
        let Some(tm) = output
            .files
            .iter()
            .find(|f| f.path == format!("{slug}.tmLanguage.json"))
        else {
            return CanonicalOutcome::Error {
                message: format!("missing {slug}.tmLanguage.json"),
            };
        };
        if serde_json::from_str::<serde_json::Value>(&tm.contents).is_err() {
            return CanonicalOutcome::Error {
                message: format!("invalid JSON in {slug}.tmLanguage.json"),
            };
        }
        let has_ts = output
            .files
            .iter()
            .any(|f| f.path == format!("{slug}/grammar.js"));
        let has_hl = output
            .files
            .iter()
            .any(|f| f.path == format!("{slug}/queries/highlights.scm"));
        let has_unp = output
            .files
            .iter()
            .any(|f| f.path == format!("{slug}.unparse.txt"));
        if !has_ts || !has_hl || !has_unp {
            return CanonicalOutcome::Error {
                message: format!("incomplete ToolingLayer artifact set for `{}`", g.name),
            };
        }
        if let Err(err) = crate::lang::backend::tooling::verify_tooling_with_purdom(g, &output) {
            return CanonicalOutcome::Error {
                message: format!("ToolingLayer Purdom verification failed for `{}`: {err}", g.name),
            };
        }
    }
    CanonicalOutcome::Finished {
        value: format!("tooling-ok({}-grammars)", core.grammars.len()),
    }
}

fn is_anchored_tier_a_grammar_detail(detail: &str, backend_label: &str) -> bool {
    let Some(rest) = detail.strip_prefix("grammar `") else {
        return false;
    };
    let Some((grammar, after_name)) = rest.split_once('`') else {
        return false;
    };
    if grammar.is_empty() {
        return false;
    }
    let tier_bc = format!(" requires Tier B/C runtime support unsupported by {backend_label}");
    if after_name == tier_bc {
        return true;
    }
    let Some(after_tok_prefix) = after_name.strip_prefix(" token `") else {
        return false;
    };
    let Some((tok, after_tok)) = after_tok_prefix.split_once('`') else {
        return false;
    };
    if tok.is_empty() {
        return false;
    }
    let Some(after_limit) = after_tok.strip_prefix(" exceeds explicit DFA state limit (") else {
        return false;
    };
    let dfa_suffix = format!(") unsupported by {backend_label}");
    after_limit
        .strip_suffix(&dfa_suffix)
        .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

fn is_anchored_grammar_op_detail(detail: &str, backend_suffix: &str) -> bool {
    let Some(rest) = detail.strip_prefix("grammar operation `") else {
        return false;
    };
    let Some((callee, tail)) = rest.split_once('`') else {
        return false;
    };
    !callee.is_empty() && tail == format!(" is unsupported by {backend_suffix}")
}

fn is_anchored_intrinsic_detail(detail: &str, backend_suffix: &str) -> bool {
    let Some(rest) = detail.strip_prefix("unqualified intrinsic `") else {
        return false;
    };
    let Some((callee, tail)) = rest.split_once("` (") else {
        return false;
    };
    let Some((op_dbg, after_op)) = tail.split_once(')') else {
        return false;
    };
    !callee.is_empty()
        && !op_dbg.is_empty()
        && after_op == format!(" is unsupported by {backend_suffix}")
}

fn strip_emit_backend_detail(leg: CompareLeg, message: &str) -> Option<&str> {
    match leg {
        CompareLeg::Symbolic => {
            message.strip_prefix("SymbolicBackend::emit failed: symbolic backend error: ")
        }
        CompareLeg::KoreLean => message.strip_prefix("kore-lean-emit:symbolic backend error: "),
        CompareLeg::Lean => message
            .strip_prefix("LeanBackend::emit failed: lean backend error: ")
            .or_else(|| message.strip_prefix("LeanBackend batch emit failed: lean backend error: ")),
        CompareLeg::Native => message
            .strip_prefix("NativeBackend::emit failed: native backend error: ")
            .or_else(|| {
                message.strip_prefix(
                    "native batch requires unsupported grammar: native backend error: ",
                )
            }),
        CompareLeg::CoreEval | CompareLeg::Tooling => None,
    }
}

fn is_declared_symbolic_capability_detail(detail: &str, allow_intrinsics: bool) -> bool {
    if is_anchored_tier_a_grammar_detail(detail, "SymbolicBackend") {
        return true;
    }
    let Some(lower_detail) = detail.strip_prefix("symbolic lowering failed: ") else {
        return false;
    };
    is_anchored_grammar_op_detail(lower_detail, "SymbolicBackend")
        || (allow_intrinsics && is_anchored_intrinsic_detail(lower_detail, "SymbolicBackend"))
}

fn is_declared_unsupported_grammar_error(leg: CompareLeg, message: &str) -> bool {
    let Some(detail) = strip_emit_backend_detail(leg, message) else {
        return false;
    };
    match leg {
        CompareLeg::Symbolic | CompareLeg::KoreLean => {
            is_declared_symbolic_capability_detail(detail, false)
        }
        CompareLeg::Lean => {
            is_anchored_tier_a_grammar_detail(detail, "LeanBackend")
                || is_anchored_grammar_op_detail(detail, "`lean` backend")
        }
        CompareLeg::Native => is_anchored_tier_a_grammar_detail(detail, "NativeBackend"),
        CompareLeg::CoreEval | CompareLeg::Tooling => false,
    }
}

/// Whether a backend emit error refused a program because it references a grammar feature outside
/// the backend's supported fragment.
#[must_use]
pub fn is_unsupported_grammar_error(message: &str) -> bool {
    [
        CompareLeg::Native,
        CompareLeg::Lean,
        CompareLeg::Symbolic,
        CompareLeg::KoreLean,
    ]
    .into_iter()
    .any(|leg| is_declared_unsupported_grammar_error(leg, message))
}

/// Reason a non-reference backend explicitly reported a program outside its supported capability
/// domain (declared unsupported grammar tier/DFA/op, declared unsupported unqualified intrinsic,
/// or declared unsupported custom normative limits). Never matches post-emit errors, wrong-leg
/// prefixes, real disagreements, crashes, or general backend errors.
#[must_use]
pub fn unsupported_capability_reason(
    leg: CompareLeg,
    actual: &CanonicalOutcome,
) -> Option<&str> {
    if matches!(leg, CompareLeg::CoreEval | CompareLeg::Tooling) {
        return None;
    }
    match (leg, actual) {
        (
            CompareLeg::Lean | CompareLeg::Symbolic | CompareLeg::KoreLean,
            CanonicalOutcome::Incomplete { reason },
        ) if reason == UNSUPPORTED_LIMITS_REASON => Some(reason.as_str()),
        (CompareLeg::Symbolic | CompareLeg::KoreLean, CanonicalOutcome::Error { message })
            if strip_emit_backend_detail(leg, message)
                .is_some_and(|d| is_declared_symbolic_capability_detail(d, true)) =>
        {
            Some(message.as_str())
        }
        (CompareLeg::Lean, CanonicalOutcome::Error { message })
            if strip_emit_backend_detail(leg, message).is_some_and(|d| {
                is_anchored_tier_a_grammar_detail(d, "LeanBackend")
                    || is_anchored_grammar_op_detail(d, "`lean` backend")
                    || is_anchored_intrinsic_detail(d, "`lean` backend")
            }) =>
        {
            Some(message.as_str())
        }
        (CompareLeg::Native, CanonicalOutcome::Error { message })
            if strip_emit_backend_detail(leg, message).is_some_and(|d| {
                is_anchored_tier_a_grammar_detail(d, "NativeBackend")
                    || is_anchored_intrinsic_detail(d, "`native` backend")
            }) =>
        {
            Some(message.as_str())
        }
        _ => None,
    }
}

/// [`judge_leg`] for the corpus scoreboard, where a leg that refuses an explicitly unsupported
/// capability does not apply to the case. Gates that require a leg use [`judge_leg`], which
/// reports an error or incomplete outcome.
#[must_use]
pub fn judge_scoreboard_leg(
    leg: CompareLeg,
    reference: &CanonicalOutcome,
    actual: &CanonicalOutcome,
) -> LegVerdict {
    if reference.soundness_fault().is_none() && unsupported_capability_reason(leg, actual).is_some()
    {
        LegVerdict::NotApplicable
    } else {
        judge_leg(leg, reference, actual)
    }
}

/// Judge a single leg's outcome against the `core-eval` reference outcome.
///
/// A leg that stopped before a result is [`LegVerdict::Incomplete`], also when the reference stopped
/// for the same reason. A soundness fault of the leg or of the reference is
/// [`LegVerdict::SoundnessFault`], whatever the other outcome is.
#[must_use]
pub fn judge_leg(
    leg: CompareLeg,
    reference: &CanonicalOutcome,
    actual: &CanonicalOutcome,
) -> LegVerdict {
    if let Some(reason) = actual.soundness_fault().or_else(|| reference.soundness_fault()) {
        return LegVerdict::SoundnessFault {
            reason: reason.to_owned(),
        };
    }
    if let CanonicalOutcome::NotRun { reason } = actual {
        return LegVerdict::NotRun {
            reason: reason.clone(),
        };
    }
    if matches!(actual, CanonicalOutcome::NotApplicable) {
        return LegVerdict::NotApplicable;
    }
    if let CanonicalOutcome::Error { message } = actual {
        return LegVerdict::Error {
            message: message.clone(),
        };
    }
    if leg == CompareLeg::Lean
        && let CanonicalOutcome::Incomplete { reason } = reference
        && reason.starts_with(kayo_budget::CALL_DEPTH_LIMIT_REASON_PREFIX)
        && matches!(actual, CanonicalOutcome::Finished { .. })
    {
        return LegVerdict::NotApplicable;
    }
    if let CanonicalOutcome::Incomplete { reason } = actual {
        return LegVerdict::Incomplete {
            reason: reason.clone(),
        };
    }
    // Tooling validates grammar and WIT artifacts rather than running test bodies.
    if leg == CompareLeg::Tooling
        && matches!(
            reference,
            CanonicalOutcome::Finished { .. }
                | CanonicalOutcome::Refused {
                    phase: RefusalPhase::Runtime,
                    ..
                }
        )
        && matches!(actual, CanonicalOutcome::Finished { .. })
    {
        return LegVerdict::Agree;
    }
    match (reference, actual) {
        (
            CanonicalOutcome::Refused {
                code: c1,
                phase: RefusalPhase::Static,
            },
            CanonicalOutcome::Refused {
                code: c2,
                phase: RefusalPhase::Static,
            },
        ) if c1 == c2 => LegVerdict::StaticRefusalAgree,
        (a, b) if a == b => LegVerdict::Agree,
        _ => LegVerdict::Disagree {
            expected: reference.clone(),
            actual: actual.clone(),
        },
    }
}

/// Run a differential comparison across a slice of `(id, path, source)` cases and requested legs,
/// evaluating **every** `test` block in each case (never silently ignoring `tests[1..]`).
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "handles single-test, multi-test, and static-refusal differential comparison"
)]
pub fn compare_cases(cases: &[(String, PathBuf, String)], legs: &[CompareLeg]) -> CompareReport {
    let mut results = Vec::with_capacity(cases.len());
    let mut summaries: BTreeMap<String, LegSummary> = legs
        .iter()
        .map(|l| (l.as_str().to_owned(), LegSummary::default()))
        .collect();
    let mut eval_legs: Vec<CompareLeg> = legs.to_vec();
    if !eval_legs.contains(&CompareLeg::CoreEval) {
        eval_legs.push(CompareLeg::CoreEval);
    }

    for (id, path, src) in cases {
        match elaborate_or_refusal(src) {
            Ok(core) if core.tests.len() > 1 => {
                let per_test = compare_core_all_tests(&core, &eval_legs);
                for (test_name, row) in per_test {
                    let reference = row
                        .get(&CompareLeg::CoreEval)
                        .cloned()
                        .unwrap_or(CanonicalOutcome::Error {
                            message: "missing core-eval reference outcome".to_owned(),
                        });
                    let is_runtime_case = !matches!(
                        reference,
                        CanonicalOutcome::Refused {
                            phase: RefusalPhase::Static,
                            ..
                        }
                    );
                    let mut leg_verdicts = BTreeMap::new();
                    for &leg in legs {
                        let actual = row.get(&leg).cloned().unwrap_or(CanonicalOutcome::Error {
                            message: format!("missing {} outcome", leg.as_str()),
                        });
                        let verdict = judge_scoreboard_leg(leg, &reference, &actual);
                        if let Some(sum) = summaries.get_mut(leg.as_str()) {
                            record_verdict(sum, &verdict, is_runtime_case);
                        }
                        leg_verdicts.insert(leg.as_str().to_owned(), verdict);
                    }
                    results.push(CaseCompareResult {
                        id: format!("{id}::{test_name}"),
                        path: path.clone(),
                        reference,
                        legs: leg_verdicts,
                    });
                }
            }
            Ok(core) => {
                let reference = evaluate_core_leg(CompareLeg::CoreEval, &core);
                let is_runtime_case = !matches!(
                    reference,
                    CanonicalOutcome::Refused {
                        phase: RefusalPhase::Static,
                        ..
                    }
                );
                let mut leg_verdicts = BTreeMap::new();
                for &leg in legs {
                    let actual = if leg == CompareLeg::CoreEval {
                        reference.clone()
                    } else {
                        evaluate_core_leg(leg, &core)
                    };
                    let verdict = judge_scoreboard_leg(leg, &reference, &actual);
                    if let Some(sum) = summaries.get_mut(leg.as_str()) {
                        record_verdict(sum, &verdict, is_runtime_case);
                    }
                    leg_verdicts.insert(leg.as_str().to_owned(), verdict);
                }
                results.push(CaseCompareResult {
                    id: id.clone(),
                    path: path.clone(),
                    reference,
                    legs: leg_verdicts,
                });
            }
            Err(reference) => {
                let is_runtime_case = !matches!(
                    reference,
                    CanonicalOutcome::Refused {
                        phase: RefusalPhase::Static,
                        ..
                    }
                );
                let mut leg_verdicts = BTreeMap::new();
                for &leg in legs {
                    let actual = unavailable_reason(leg).map_or_else(
                        || reference.clone(),
                        |reason| CanonicalOutcome::NotRun { reason },
                    );
                    let verdict = judge_scoreboard_leg(leg, &reference, &actual);
                    if let Some(sum) = summaries.get_mut(leg.as_str()) {
                        record_verdict(sum, &verdict, is_runtime_case);
                    }
                    leg_verdicts.insert(leg.as_str().to_owned(), verdict);
                }
                results.push(CaseCompareResult {
                    id: id.clone(),
                    path: path.clone(),
                    reference,
                    legs: leg_verdicts,
                });
            }
        }
    }

    CompareReport {
        cases: results,
        summaries,
    }
}

fn record_verdict(sum: &mut LegSummary, verdict: &LegVerdict, is_runtime_case: bool) {
    match verdict {
        LegVerdict::Agree => {
            sum.runtime_agree += 1;
            sum.runtime_total += 1;
        }
        LegVerdict::StaticRefusalAgree => {
            sum.static_refusal_agree += 1;
        }
        LegVerdict::GapAgree => {
            if is_runtime_case {
                sum.runtime_total += 1;
            }
            sum.incomplete += 1;
            *sum.blockers.entry("declared-gap".to_owned()).or_insert(0) += 1;
        }
        LegVerdict::Incomplete { reason } => {
            if is_runtime_case {
                sum.runtime_total += 1;
            }
            sum.incomplete += 1;
            *sum.blockers.entry(reason.clone()).or_insert(0) += 1;
        }
        LegVerdict::Disagree { .. } | LegVerdict::SoundnessFault { .. } => {
            if is_runtime_case {
                sum.runtime_total += 1;
            }
            sum.disagree += 1;
        }
        LegVerdict::Error { .. } => {
            if is_runtime_case {
                sum.runtime_total += 1;
            }
            sum.error += 1;
        }
        LegVerdict::NotRun { .. } => sum.not_run += 1,
        LegVerdict::NotApplicable => {
            sum.not_applicable += 1;
        }
    }
}

/// Discover `.kayo` cases from a single `.kayo` file, a directory of `.kayo` files, or a
/// `hillclimb.toml` manifest (`[[case]]` and `[[corpus]]`), sorted deterministically.
///
/// # Errors
///
/// Returns [`LangError::Io`] if reading the path or directory fails.
pub fn load_kayo_cases(target: &Path) -> Result<Vec<(String, PathBuf, String)>, LangError> {
    if target.is_file() {
        if target.extension().is_some_and(|ext| ext == "toml") {
            return load_manifest_cases(target);
        }
        let id = target
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("spec")
            .to_owned();
        let src = fs::read_to_string(target).map_err(|e| LangError::Io {
            context: target.display().to_string(),
            detail: e.to_string(),
        })?;
        return Ok(vec![(id, target.to_path_buf(), src)]);
    }
    let mut paths: Vec<PathBuf> = fs::read_dir(target)
        .map_err(|e| LangError::Io {
            context: target.display().to_string(),
            detail: e.to_string(),
        })?
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|ext| ext == "kayo"))
        .collect();
    paths.sort();
    let mut out = Vec::with_capacity(paths.len());
    for p in paths {
        let id = p
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("spec")
            .to_owned();
        let src = fs::read_to_string(&p).map_err(|e| LangError::Io {
            context: p.display().to_string(),
            detail: e.to_string(),
        })?;
        out.push((id, p, src));
    }
    Ok(out)
}

#[derive(Deserialize)]
struct ManifestCases {
    #[serde(default)]
    case: Vec<ManifestCase>,
    #[serde(default)]
    corpus: Vec<CorpusSource>,
    #[serde(default)]
    program: Option<toml::Value>,
}

#[derive(Deserialize)]
struct ManifestCase {
    id: String,
    /// Absent on module graphs, which this single-file loader skips.
    #[serde(default)]
    file: Option<PathBuf>,
}

/// `(id, path, source)` of every single-file case: explicit `[[case]]` entries in manifest order,
/// then `[[corpus]]` files sorted by path.
fn load_manifest_cases(manifest: &Path) -> Result<Vec<(String, PathBuf, String)>, LangError> {
    let base_dir = manifest.parent().unwrap_or_else(|| Path::new("."));
    let io = |path: &Path, detail: String| LangError::Io {
        context: path.display().to_string(),
        detail,
    };
    let raw = fs::read_to_string(manifest).map_err(|e| io(manifest, e.to_string()))?;
    let parsed: ManifestCases =
        toml::from_str(&raw).map_err(|e| io(manifest, format!("manifest parse error: {e}")))?;
    if parsed.program.is_some() {
        return Err(io(
            manifest,
            "`program` was removed in manifest v2; use `[[case]]` or `[[corpus]]`".to_owned(),
        ));
    }
    let mut members: Vec<(String, PathBuf)> = parsed
        .case
        .into_iter()
        .filter_map(|case| Some((case.id, case.file?)))
        .collect();
    let mut discovered = BTreeMap::new();
    for corpus in &parsed.corpus {
        let found = corpus
            .discover(base_dir)
            .map_err(|e| io(manifest, format!("[[corpus]]: {e}")))?;
        discovered.extend(found);
    }
    members.extend(discovered.into_iter().map(|(path, id)| (id, PathBuf::from(path))));
    if members.is_empty() {
        return Err(io(
            manifest,
            "manifest declares no single-file `[[case]]` and no `[[corpus]]`".to_owned(),
        ));
    }
    members
        .into_iter()
        .map(|(id, rel)| {
            let full = base_dir.join(rel);
            let src = fs::read_to_string(&full).map_err(|e| io(&full, e.to_string()))?;
            Ok((id, full, src))
        })
        .collect()
}

#[cfg(test)]
#[test]
fn core_batch_fuel_is_independent_of_chunk_boundaries() {
    let core = crate::lang::elaborate_spec(
        "
        fn init() -> Int { 1 }
        const SHARED: Int = init();
        partial fn count(n: Int) -> Int { if n == 0 { SHARED } else { count(n - 1) } }
        test warm { SHARED }
        test limit { count(99999) }
    ",
    )
    .expect("fuel boundary");
    let mut tests = vec![&core.tests[0]; 8];
    tests[1] = &core.tests[1];
    let limits = vec![NormativeLimits::DEFAULT; tests.len()];
    let run = |jobs| core_batch_with_jobs(&core, &tests, &BTreeMap::new(), &limits, jobs);
    let one = run(1);
    assert_eq!(one, run(4));
    assert_eq!(
        one[1],
        EvalOutcome::Incomplete {
            reason: "call-fuel-exhausted".into(),
        }
    );
    assert_eq!(
        crate::lang::core_eval::eval_program_all_tests(&core)[1].1,
        one[1]
    );
}

#[cfg(test)]
fn native_outcome_or_skip(src: &str) -> Option<CanonicalOutcome> {
    let core = crate::lang::elaborate_spec(src).expect("spec elaborates");
    match eval_core_native_with_hooks(&core, &BTreeMap::new()) {
        CanonicalOutcome::NotRun { .. } => None,
        outcome => Some(outcome),
    }
}

#[cfg(test)]
#[test]
fn native_keyword_idents_compile() {
    let Some(outcome) = native_outcome_or_skip(
        "
        fn loop(n: Int) -> Int { n + 1 }
        fn try(type: Int) -> Int { loop(type) }
        fn gen(self: Int) -> Int { try(self) }
        test t { gen(40) }
    ",
    ) else {
        return;
    };
    assert_eq!(
        outcome,
        CanonicalOutcome::Finished {
            value: "int(41)".to_owned()
        }
    );
}

#[cfg(test)]
#[test]
fn native_str_literal_never_trips_contract_gates() {
    let src = "
        fn loop() -> Str { \"unsafe | todo!\\n unimplemented! core_eval\" }
        test t { loop() }
    ";
    let core = crate::lang::elaborate_spec(src).expect("spec elaborates");
    let output = NativeBackend.emit(&core).expect("native emit");
    let lib = output
        .files
        .iter()
        .find(|f| f.path == "src/lib.rs")
        .expect("lib.rs");
    assert!(validate_native_lib(&core, &lib.contents).is_ok());
    assert!(!lib.contents.contains("__kayo_fn_r#"));
    let Some(outcome) = native_outcome_or_skip(src) else {
        return;
    };
    assert!(
        matches!(outcome, CanonicalOutcome::Finished { .. }),
        "unexpected outcome {outcome:?}"
    );
}

#[cfg(test)]
#[test]
fn native_forbid_unsafe_emitted() {
    let core = crate::lang::elaborate_spec("fn one() -> Int { 1 }\ntest t { one() }")
        .expect("spec elaborates");
    let output = NativeBackend.emit(&core).expect("native emit");
    let lib = output
        .files
        .iter()
        .find(|f| f.path == "src/lib.rs")
        .expect("lib.rs");
    assert!(lib.contents.starts_with(crate::lang::backend::native::NATIVE_LIB_HEADER));
    assert!(lib.contents.contains("#![forbid(unsafe_code)]"));
    let report = NativeEmitReport::of_emitted(&lib.contents);
    assert!(report.no_std && report.forbid_unsafe);
    assert!(!report.uses_todo && !report.uses_unimplemented);
    let foreign = NativeEmitReport::of_emitted("#![no_std]\npub fn f() {}\n");
    assert!(!foreign.forbid_unsafe);
    assert!(validate_native_lib(&core, "#![no_std]\npub fn f() {}\n").is_err());
}

#[cfg(test)]
#[test]
fn only_an_absent_tool_is_not_run() {
    use kayo_process::ProcessSpec;
    let run = |spec: ProcessSpec| tool_failure("rustc", &spec.run().expect_err("failure"));
    assert_eq!(
        run(ProcessSpec::new("/nonexistent/rustc")),
        CanonicalOutcome::NotRun {
            reason: missing_tool("rustc")
        }
    );
    let slow = ProcessSpec::new("sleep")
        .arg("60")
        .timeout(std::time::Duration::from_millis(50));
    assert_eq!(
        run(slow),
        CanonicalOutcome::Incomplete {
            reason: "rustc-timeout".to_owned()
        }
    );
    let loud = ProcessSpec::new("sh").args(["-c", "echo output"]).max_capture_bytes(1);
    let outcome = run(loud);
    assert!(
        matches!(&outcome, CanonicalOutcome::Error { message } if message.contains("capture limit")),
        "{outcome:?}"
    );
}

#[cfg(test)]
#[test]
fn failure_detail_keeps_both_streams() {
    let run = |script: &str| {
        let spec = kayo_process::ProcessSpec::new("sh").args(["-c", script]);
        failure_detail(&spec.run().expect("sh"))
    };
    assert_eq!(run("echo elab; echo warn >&2; exit 1"), "elab\nwarn");
    assert_eq!(run("echo elab; exit 1"), "elab");
    assert_eq!(run("echo warn >&2; exit 1"), "warn");
}

#[cfg(test)]
#[test]
fn native_ident_collision_is_refused() {
    let core = crate::lang::elaborate_spec(
        "
        fn self(x: Int) -> Int { x }
        fn self_(x: Int) -> Int { x }
        test t { self(1) }
    ",
    )
    .expect("spec elaborates");
    let err = check_native_idents(&core).expect_err("self and self_ collide");
    assert!(err.starts_with("native-ident-collision"), "{err}");
    let err = NativeBackend.emit(&core).expect_err("emit refuses collisions");
    assert!(err.to_string().contains("native-ident-collision"), "{err}");
}

#[cfg(test)]
#[test]
fn hook_ipc_escaping() {
    let tricky = "a|b\nc,1:";
    let mut payload = String::new();
    for field in ["Hook", "op", tricky] {
        let _ = write!(payload, "{}:{field},", field.len());
    }
    let frame = format!("{payload}\n");
    let fields = read_hook_request(
        &mut BufReader::new(frame.as_bytes()),
        &payload.len().to_string(),
    )
    .expect("frame parses");
    assert_eq!(fields, ["Hook", "op", tricky]);
    assert!(read_hook_request(&mut BufReader::new(frame.as_bytes()), "+3").is_none());
    assert!(parse_netstrings("5:ab,").is_none());
    assert_eq!(
        hook_reply_frame(Some(tricky)),
        format!("@@@KAYO_HOOK_OK {}\n{tricky}\n", tricky.len())
    );
    assert_eq!(hook_reply_frame(None), "@@@KAYO_HOOK_ERR 0\n\n");

    let Ok(dir) = tempfile::tempdir() else {
        return;
    };
    let src_path = dir.path().join("hook_ipc.rs");
    let bin_path = dir.path().join("hook_ipc");
    let driver = format!(
        "{NATIVE_HOOK_STDIO_SRC}fn main() {{\n    let r = dispatch_via_stdio(\"Hook\", \"op\", &[String::from({tricky:?})]);\n    println!(\"{{r:?}}\");\n}}\n"
    );
    fs::write(&src_path, driver).expect("write driver");
    let built = match kayo_process::ProcessSpec::new("rustc")
        .args(["--edition=2024", "-o"])
        .arg(&bin_path)
        .arg(&src_path)
        .run()
    {
        Err(err) if err.is_not_found() => return,
        other => other.expect("rustc runs"),
    };
    assert!(built.success(), "driver compiles: {}", built.stderr_lossy());
    let mut child = kayo_process::StreamingChild::spawn(
        &kayo_process::ProcessSpec::new(&bin_path).timeout(std::time::Duration::from_secs(30)),
    )
    .expect("spawn driver");
    let mut stdin = child.take_stdin().expect("stdin");
    let mut reader = BufReader::new(child.take_stdout().expect("stdout"));
    let mut header = String::new();
    reader.read_line(&mut header).expect("request header");
    let len = header
        .trim_end()
        .strip_prefix(HOOK_REQUEST_PREFIX)
        .expect("framed request");
    let fields = read_hook_request(&mut reader, len).expect("request body");
    assert_eq!(fields, ["Hook", "op", tricky]);
    std::io::Write::write_all(&mut stdin, hook_reply_frame(Some(fields[2].as_str())).as_bytes())
        .expect("reply");
    std::io::Write::flush(&mut stdin).expect("flush");
    let mut answer = String::new();
    reader.read_line(&mut answer).expect("driver answer");
    assert_eq!(answer.trim_end(), format!("{:?}", Some(tricky)));
    assert!(child.wait().expect("wait").success());
}

#[cfg(test)]
#[test]
fn rule_ret_expr_refusal_and_stuck_agree_across_legs() {
    let core = crate::lang::elaborate_spec(
        "
        machine M { tapes { x: U8, d: U8, } rule get() -> U8 { x: n, d: k, } where { n + k } }
        machine P { tapes { x: U8, } rule peek() -> U8 { x: n => n + 1, } where { List::get([n], 1)? } }
        fn nothing() -> Option<U8> { Option::None }
        machine Q { tapes { x: U8, } rule miss() -> U8 { x: n => n + 1, } where { nothing()? } }
        test call_ok { M::init({ x: 1, d: 2 }).get().last.tapes.x }
        test call_overflow { M::init({ x: 200, d: 100 }).get() }
        test call_stuck { P::init({ x: 1 }).peek() }
        test call_none { Q::init({ x: 1 }).miss() }
    ",
    )
    .expect("ret_expr fixture");
    let legs = [
        CompareLeg::CoreEval,
        CompareLeg::Native,
        CompareLeg::Symbolic,
        CompareLeg::Lean,
    ];
    let refused = |code: &str| CanonicalOutcome::Refused {
        code: code.to_owned(),
        phase: RefusalPhase::Runtime,
    };
    let expected = [
        CanonicalOutcome::Finished {
            value: "int(1)".to_owned(),
        },
        refused("int-overflow"),
        refused("input-rule-not-enabled"),
        refused("input-rule-not-enabled"),
    ];
    let rows = compare_core_all_tests(&core, &legs);
    assert_eq!(rows.len(), expected.len());
    for ((name, per_leg), want) in rows.iter().zip(&expected) {
        for leg in legs {
            match &per_leg[&leg] {
                CanonicalOutcome::NotRun { .. }
                    if matches!(leg, CompareLeg::Native | CompareLeg::Lean) => {}
                got => assert_eq!(got, want, "{name} on {}", leg.as_str()),
            }
        }
    }
}

#[cfg(test)]
#[test]
fn generic_self_tail_calls_agree_across_legs() {
    let core = crate::lang::elaborate_spec(
        "
        #[decreases(n)]
        fn closed<T>(n: U8, x: T) -> U8 { if (n == 0) { 0 } else { closed(n - 1, true) } }
        #[decreases(n)]
        fn same_tail<T>(n: U8, x: T) -> U8 { if (n == 0) { 0 } else { same_tail(n - 1, x) } }
        #[decreases(n)]
        fn k_list<T>(n: U8, x: T, xs: List<T>) -> U8 {
            if (n == 0) { 0 } else { k_list(n - 1, true, []) }
        }
        #[decreases(n)]
        fn k_opt<T>(n: U8, x: T, o: Option<T>) -> U8 {
            if (n == 0) { 0 } else { k_opt(n - 1, true, Option::None) }
        }
        #[decreases(n)]
        fn k_non_tail<T>(n: U8, x: T, xs: List<T>) -> U8 {
            if (n == 0) { 0 } else { 1 + k_non_tail(n - 1, true, []) }
        }
        fn forward<T>(n: U8, x: T) -> U8 { k_list(n, x, []) }
        pub fn top() -> U8 { closed(3, 7) }
        test closed_type_arg { top() }
        test same_type_arg { same_tail(3, 7) }
        test tail_empty_list { k_list(3, 7, []) }
        test tail_none { k_opt(3, 7, Option::None) }
        test non_tail_empty_list { k_non_tail(3, 7, []) }
        test generic_caller_empty_list { forward(3, 7) }
    ",
    )
    .expect("generic tail-call fixture");
    let lib = crate::lang::backend::native::emit_runner_lib(&core);
    let body = |name: &str| {
        let start = lib
            .find(&format!("fn __kayo_fn_{name}<"))
            .unwrap_or_else(|| panic!("{name} in {lib}"));
        let rest = &lib[start..];
        &rest[..rest.find("\n}\n").unwrap_or(rest.len())]
    };
    assert!(body("same_tail").contains("continue '__kayo_tail"));
    assert!(!body("closed").contains("continue '__kayo_tail"));
    for name in ["k_list", "k_opt", "k_non_tail"] {
        assert!(!body(name).contains("::<T>"), "{name} leaks its type parameter: {lib}");
    }
    let legs = [
        CompareLeg::CoreEval,
        CompareLeg::Native,
        CompareLeg::Symbolic,
        CompareLeg::Lean,
    ];
    let rows = compare_core_all_tests(&core, &legs);
    assert_eq!(rows.len(), 6);
    for (name, per_leg) in &rows {
        let want = CanonicalOutcome::Finished {
            value: if name.as_str() == "non_tail_empty_list" { "int(3)" } else { "int(0)" }
                .to_owned(),
        };
        for leg in legs {
            match &per_leg[&leg] {
                CanonicalOutcome::NotRun { .. }
                    if matches!(leg, CompareLeg::Native | CompareLeg::Lean) => {}
                got => assert_eq!(got, &want, "{name} on {}", leg.as_str()),
            }
        }
    }
}

#[cfg(test)]
pub(crate) mod soundness_fault_tests {
    use super::*;
    use crate::lang::core_eval::eval_program;

    /// A machine, and a function that reads a constant that [`with_fault`] can corrupt.
    pub(crate) const FAULTY: &str = "machine Conn { tapes { n: U8 } states { Closed, Open }
    rule open(): Closed -> Open { n: x => x } }
const LIMIT: U8 = 7;
pub fn touch(x: U64) -> U64 { let limit = LIMIT; x }
";

    /// `core` with a constant outside its state set, so that `touch` has a soundness fault.
    pub(crate) fn with_fault(core: &crate::lang::core_ir::CoreProgram) -> crate::lang::core_ir::CoreProgram {
        use crate::lang::core_ir::{CoreTy, CtorOwner, Expr, IntWidth, TypeExpr};
        core.try_reseal(|d| {
            let c = d.consts.iter_mut().find(|c| c.name == "LIMIT").expect("`LIMIT`");
            let state = Expr::CtorStruct {
                enum_name: "Conn__State".to_owned(),
                owner: CtorOwner::Enum,
                variant: "Closed".to_owned(),
                fields: Vec::new(),
                result_ty: CoreTy::Unit,
            };
            c.value = Expr::StructLit {
                name: "Conn__Inst".to_owned(),
                base: None,
                fields: vec![
                    ("n".to_owned(), Expr::Int(1, CoreTy::Int(IntWidth::U8))),
                    ("__state".to_owned(), state),
                ],
                result_ty: CoreTy::Unit,
            };
            let conn = TypeExpr::Named("Conn".to_owned(), Vec::new());
            c.ty = TypeExpr::MachineStates(Box::new(conn), std::iter::once("Open".to_owned()).collect());
        })
        .expect("a state set is not checked again when a program is sealed")
    }

    fn fault(reason: &str) -> CanonicalOutcome {
        CanonicalOutcome::SoundnessFault {
            reason: reason.to_owned(),
        }
    }

    #[test]
    fn a_fault_on_any_leg_fails() {
        let unsupported = [
            CanonicalOutcome::Error {
                message: "NativeBackend::emit failed: native backend error: grammar `G` requires Tier B/C runtime support unsupported by NativeBackend".to_owned(),
            },
            CanonicalOutcome::Incomplete { reason: UNSUPPORTED_LIMITS_REASON.to_owned() },
        ];
        for (leg, actual) in [CompareLeg::Native, CompareLeg::Lean].into_iter().zip(&unsupported) {
            assert!(unsupported_capability_reason(leg, actual).is_some());
        }
        let others = [
            CanonicalOutcome::Finished { value: "int(1)".to_owned() },
            CanonicalOutcome::Refused { code: "timeout".to_owned(), phase: RefusalPhase::Runtime },
            CanonicalOutcome::Incomplete { reason: "timeout".to_owned() },
            CanonicalOutcome::Error { message: "timeout".to_owned() },
            unsupported[0].clone(),
            unsupported[1].clone(),
            CanonicalOutcome::NotApplicable,
            CanonicalOutcome::NotRun {
                reason: NotRunReason::ToolchainMissing { tool: "timeout".to_owned() },
            },
            fault("timeout"),
        ];
        let fault = fault("timeout");
        for other in &others {
            for (reference, actual) in [(&fault, other), (other, &fault)] {
                assert_eq!(compare_outcomes(reference, actual), Determination::DoesNotHold);
                for leg in CompareLeg::CANONICAL {
                    for judge in [judge_leg, judge_scoreboard_leg] {
                        let verdict = judge(leg, reference, actual);
                        assert_eq!(
                            verdict,
                            LegVerdict::SoundnessFault { reason: "timeout".to_owned() },
                            "{leg:?}: {reference:?}, {actual:?}"
                        );
                        assert_eq!(verdict.determination(), Determination::DoesNotHold);
                    }
                }
            }
        }
    }

    #[test]
    fn the_reference_leg_reports_a_fault() {
        let core = crate::lang::elaborate_spec(&format!("{FAULTY}test t {{ touch(1) }}")).expect("spec");
        let bad = with_fault(&core);
        let EvalOutcome::SoundnessFault { reason } = eval_program(&bad) else {
            panic!("{:?}", eval_program(&bad));
        };
        let row = evaluate_core_leg_batch_with_hooks(
            CompareLeg::CoreEval,
            &bad,
            &[&bad.tests[0]],
            &BTreeMap::new(),
        );
        assert_eq!(row, [CanonicalOutcome::SoundnessFault { reason }]);
    }

    #[test]
    fn a_hook_that_faults_ends_the_run_of_a_generated_leg() {
        let fault = EvalFlow::SoundnessFault("r".to_owned());
        assert_eq!(hook_stop(&fault), Some(self::fault("r")));
        assert_eq!(hook_stop(&EvalFlow::Refused("r".to_owned())), None);
    }
}

#[cfg(test)]
mod compare_verdict_tests {
    use super::*;

    fn finished(value: &str) -> CanonicalOutcome {
        CanonicalOutcome::Finished {
            value: value.to_owned(),
        }
    }

    fn refused(phase: RefusalPhase) -> CanonicalOutcome {
        CanonicalOutcome::Refused {
            code: "type-mismatch".to_owned(),
            phase,
        }
    }

    fn incomplete(reason: &str) -> CanonicalOutcome {
        CanonicalOutcome::Incomplete {
            reason: reason.to_owned(),
        }
    }

    #[test]
    fn static_and_runtime_refusals_with_one_code_do_not_hold() {
        let stat = refused(RefusalPhase::Static);
        let run = refused(RefusalPhase::Runtime);
        for (a, b) in [(&stat, &run), (&run, &stat)] {
            assert_eq!(compare_outcomes(a, b), Determination::DoesNotHold);
            let verdict = judge_leg(CompareLeg::Native, a, b);
            assert!(matches!(verdict, LegVerdict::Disagree { .. }), "{verdict:?}");
            assert_eq!(verdict.determination(), Determination::DoesNotHold);
        }
        assert_eq!(compare_outcomes(&stat, &stat), Determination::Holds);
        assert_eq!(compare_outcomes(&run, &run), Determination::Holds);
    }

    #[test]
    fn two_incomplete_legs_are_inconclusive() {
        for reason in ["timeout", "call-fuel-exhausted", "fuel-exhausted:9", "call-depth-limit:512"] {
            let out = incomplete(reason);
            assert_eq!(compare_outcomes(&out, &out), Determination::Inconclusive);
            for leg in CompareLeg::CANONICAL {
                let verdict = judge_leg(leg, &out, &out);
                assert!(matches!(verdict, LegVerdict::Incomplete { .. }), "{verdict:?}");
                assert_eq!(Determination::from(&verdict), Determination::Inconclusive);
            }
        }
    }

    #[test]
    fn undecided_outcomes_never_hold_or_refute() {
        let undecided = [
            incomplete("timeout"),
            CanonicalOutcome::Error {
                message: "crash".to_owned(),
            },
            CanonicalOutcome::NotApplicable,
            CanonicalOutcome::NotRun {
                reason: NotRunReason::NoCases,
            },
        ];
        for a in &undecided {
            for b in undecided.iter().chain([&finished("int(1)")]) {
                assert_eq!(compare_outcomes(a, b), Determination::Inconclusive);
                assert_eq!(compare_outcomes(b, a), Determination::Inconclusive);
            }
        }
    }

    #[test]
    fn nondeterminism_probe_catches_a_leg_that_changes_its_answer() {
        let mut calls = 0;
        let probe = NondeterminismProbe::run(|| {
            calls += 1;
            finished(&format!("int({calls})"))
        });
        assert_eq!(probe.first, finished("int(1)"));
        assert_eq!(probe.second, finished("int(2)"));
        assert_eq!(probe.determination(), Determination::DoesNotHold);

        let stable = NondeterminismProbe::run(|| finished("int(1)"));
        assert_eq!(stable.determination(), Determination::Holds);
        let stuck = NondeterminismProbe::run(|| incomplete("timeout"));
        assert_eq!(stuck.determination(), Determination::Inconclusive);
    }

    #[test]
    fn nondeterminism_probe_runs_a_real_leg() {
        let core = crate::lang::elaborate_spec("test t { 1 + 1 }").expect("elaborate");
        let probe = NondeterminismProbe::run_core_leg(
            CompareLeg::CoreEval,
            &core,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        assert_eq!(probe.determination(), Determination::Holds, "{probe:?}");
    }
}

#[cfg(test)]
mod shard_tests {
    use super::*;
    use crate::lang::elaborate_spec;
    use std::cell::RefCell;
    use std::time::Duration;

    const PROGRAMS: [&str; 8] = [
        "fn add(x: Int) -> Int { x + 1 } test t { add(41) }",
        "const K: U8 = 7; fn add(x: U8) -> U8 { x + K } test t { add(1) }",
        "fn half(a: U8, b: U8) -> U8 { a / b } test t { half(4, 0) }",
        "struct P { a: Int, b: Str } test t { new P { a: 1, b: \"x}y\\n\" } }",
        "enum E { A, B(Int) } fn f(e: E) -> Int { match e { E::A => 0, E::B(n) => n } } test t { f(E::B(3)) }",
        "partial fn spin(n: Int) -> Int { spin(n + 1) } test t { spin(0) }",
        "partial fn deep(n: Int) -> Int { 1 + deep(n + 1) } test t { deep(0) }",
        "machine C { tapes { x: Int, } rule go(v: Int) { x: _ => v, } } test t { C::init({ x: 0 }).go(7).last.tapes.x }",
    ];

    fn programs() -> Vec<CoreProgram> {
        PROGRAMS
            .iter()
            .map(|src| elaborate_spec(src).expect("valid program"))
            .collect()
    }

    fn assert_shard_matches_single(leg: CompareLeg, cores: &[CoreProgram]) {
        let cores: Vec<_> = cores.iter().collect();
        let single: Vec<_> = cores.iter().map(|core| evaluate_core_leg(leg, core)).collect();
        assert_eq!(evaluate_core_leg_shard(leg, &cores), single);
        for (outcome, src) in single.iter().zip(PROGRAMS) {
            assert!(!matches!(outcome, CanonicalOutcome::Error { .. }), "{src}: {outcome:?}");
        }
    }

    fn native_program_source(body: &str) -> String {
        let header = crate::lang::backend::native::NATIVE_LIB_HEADER;
        format!(
            "{header}extern crate alloc;\nuse alloc::string::String;\npub fn __kayo_test_main() -> String {{ {body} }}\n"
        )
    }

    fn finished(value: &str) -> CanonicalOutcome {
        CanonicalOutcome::Finished {
            value: value.to_owned(),
        }
    }

    #[test]
    fn native_shard_matches_single_runs() {
        let cores = programs();
        assert_shard_matches_single(CompareLeg::Native, &cores);
        let outcomes = evaluate_core_leg_shard(CompareLeg::Native, &cores.iter().collect::<Vec<_>>());
        assert!(matches!(outcomes[0], CanonicalOutcome::Finished { .. }));
        assert!(matches!(outcomes[2], CanonicalOutcome::Refused { .. }));
        assert!(matches!(outcomes[6], CanonicalOutcome::Incomplete { .. }), "{outcomes:?}");
    }

    #[test]
    fn native_compile_error_stays_in_its_program() {
        let mut sources: Vec<_> = (0..5)
            .map(|n| native_program_source(&format!("String::from(\"finished:int({n})\")")))
            .collect();
        sources[3] = native_program_source("todo!()");
        let sources: Vec<&str> = sources.iter().map(String::as_str).collect();
        let outcomes = native_shard(&sources, NATIVE_SHARD_TIMEOUT);
        for (n, outcome) in outcomes.iter().enumerate() {
            if n == 3 {
                assert!(
                    matches!(outcome, CanonicalOutcome::Error { message } if message.contains("todo! is forbidden")),
                    "{outcome:?}"
                );
            } else {
                assert_eq!(*outcome, finished(&format!("int({n})")));
            }
        }
    }

    #[test]
    fn native_crash_and_hang_stay_in_their_program() {
        let ok = |n: u8| native_program_source(&format!("String::from(\"finished:int({n})\")"));
        let panics = native_program_source("panic!(\"case panic\")");
        let overflows = native_program_source(
            "fn deep(n: u64) -> u64 { let pad = core::hint::black_box([n; 512]); if pad[7] == u64::MAX { 0 } else { deep(n + 1) + pad[7] } } alloc::format!(\"finished:{}\", deep(0))",
        );
        let sources = [ok(0), panics, ok(2), overflows, ok(4)];
        let sources = sources.each_ref().map(String::as_str);
        let outcomes = native_shard(&sources, NATIVE_SHARD_TIMEOUT);
        for n in [0, 2, 4] {
            assert_eq!(outcomes[n], finished(&format!("int({n})")));
        }
        for n in [1, 3] {
            assert!(
                matches!(&outcomes[n], CanonicalOutcome::Error { message } if message.starts_with("native driver panicked")),
                "{outcomes:?}"
            );
        }

        let slow = native_program_source(
            "let mut n = 0u64; while core::hint::black_box(n) < 400_000_000 { n += 1; } String::from(\"finished:slow\")",
        );
        let sources = [ok(0), slow, ok(2)];
        let sources = sources.each_ref().map(String::as_str);
        assert_eq!(
            native_shard(&sources, Duration::from_millis(200)),
            [finished("int(0)"), finished("slow"), finished("int(2)")]
        );
    }

    #[test]
    fn rejected_shards_are_bisected_and_incomplete_rows_run_alone() {
        let sources: Vec<String> = (0..16).map(|n| n.to_string()).collect();
        let sources: Vec<&str> = sources.iter().map(String::as_str).collect();
        let shards = RefCell::new(0);
        let singles = RefCell::new(Vec::new());
        let single = |source: &str| {
            singles.borrow_mut().push(source.to_owned());
            finished(source)
        };
        let outcomes = isolate_shard(
            &sources,
            &|sources| {
                *shards.borrow_mut() += 1;
                if sources.contains(&"5") {
                    return ShardRun::Rejected;
                }
                ShardRun::Ran(
                    sources
                        .iter()
                        .map(|&source| (source != "12").then(|| finished(source)))
                        .collect(),
                )
            },
            &single,
        );
        assert_eq!(outcomes, sources.iter().map(|s| finished(s)).collect::<Vec<_>>());
        assert_eq!(*shards.borrow(), 7);
        assert_eq!(*singles.borrow(), ["4", "5", "12"]);
    }

    #[test]
    fn a_failed_process_with_every_frame_attributes_none() {
        let run = |script: &str| {
            shard_rows(
                kayo_process::ProcessSpec::new("sh").args(["-c", script]).run(),
                2,
            )
        };
        let frames = "printf '@@@KAYO_VEC 0 10\\nfinished:a\\n@@@KAYO_VEC 1 10\\nfinished:b\\n'";
        assert_eq!(run(frames), [Some(finished("a")), Some(finished("b"))]);
        assert_eq!(run(&format!("{frames}; exit 1")), [None, None]);
        assert_eq!(
            run("printf '@@@KAYO_VEC 0 10\\nfinished:a\\n@@@KAYO_VEC 1 10\\nfin'; exit 1"),
            [Some(finished("a")), None]
        );
    }

    #[test]
    fn lean_declarations_follow_namespaces() {
        let names = lean_declarations(
            "namespace A\n@[simp] theorem t (x : Nat) : x = x := rfl\nnamespace B\nprivate partial def f{n} := 1\nend B\nstructure S where\nend A\ninstance : Monad M where\ndef g: Nat := 0\n",
        );
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        assert_eq!(names, [".g", "A.B.f", "A.S", "A.t"]);
    }

    #[test]
    fn lean_shard_matches_single_runs_and_isolates_failures() {
        if !lean_toolchain_available() {
            return;
        }
        let cores = programs();
        assert_shard_matches_single(CompareLeg::Lean, &cores);

        let mut sources: Vec<String> = cores
            .iter()
            .map(|core| lean_test_source(core).expect("emitted").0)
            .collect();
        let (prelude, module) = lean_prelude().expect("compiled prelude");
        let cases: Vec<_> = sources
            .iter()
            .map(|source| lean_case(source, prelude, &lean_declarations(prelude)).expect("case"))
            .collect();
        assert!(cases[7].uses_rules && !cases[0].uses_rules);
        let ShardRun::Ran(rows) = run_lean_shard(&module.dir, &cases.iter().collect::<Vec<_>>())
        else {
            panic!("Lean rejected a shard of valid programs");
        };
        assert!(rows.iter().all(Option::is_some), "{rows:?}");
        sources.truncate(4);
        let expected: Vec<_> = lean_shard(&sources.iter().map(String::as_str).collect::<Vec<_>>());
        let insert = |source: &str, text: &str| {
            let end = source.rfind(LEAN_NAMESPACE_CLOSE).expect("namespace end");
            format!("{}{text}\n{}", &source[..end], &source[end..])
        };
        sources[1] = insert(&sources[1], "def broken : Nat := \"text\"");
        let shadows = insert(&sources[2], "def defaultOutcome : Nat := 0\ninductive Outcome where | x");
        sources[2] = shadows;
        let outcomes = lean_shard(&sources.iter().map(String::as_str).collect::<Vec<_>>());
        for n in [0, 3] {
            assert_eq!(outcomes[n], expected[n]);
        }
        for n in [1, 2] {
            assert!(matches!(outcomes[n], CanonicalOutcome::Error { .. }), "{:?}", outcomes[n]);
        }
    }
}

#[cfg(test)]
mod lean_cache_tests {
    use super::*;
    use std::time::{Duration, SystemTime};

    fn key(n: u8) -> String {
        blake3::hash(&[n]).to_hex().to_string()
    }

    fn publish(root: &Path, key: &str) -> LeanModule {
        locked_lean_module(root, key, |dir| fs::write(dir.join(LEAN_MODULE), [0u8; 100]))
            .expect("publish")
    }

    fn set_age(root: &Path, key: &str, age: Duration) {
        open_lean_lock(root, key)
            .and_then(|lock| lock.set_modified(SystemTime::now() - age))
            .expect("age");
    }

    fn present(root: &Path, key: &str) -> bool {
        root.join(key).join(LEAN_MODULE).is_file()
    }

    #[test]
    fn a_hit_is_locked_touched_and_not_rebuilt() {
        let root = tempfile::tempdir().expect("tempdir");
        let key = key(0);
        drop(publish(root.path(), &key));
        set_age(root.path(), &key, Duration::from_secs(7200));
        let hit = locked_lean_module(root.path(), &key, |_| panic!("rebuilt a present entry"))
            .expect("hit");
        let other = open_lean_lock(root.path(), &key).expect("lock");
        let used = other.metadata().and_then(|m| m.modified()).expect("mtime");
        assert!(used.elapsed().unwrap_or_default() < Duration::from_secs(600));
        assert!(other.try_lock().is_err(), "a used module is locked");
        other.try_lock_shared().expect("concurrent users share the entry");
        other.unlock().expect("unlock");
        drop(hit);
        other.try_lock().expect("dropping the module unlocks the entry");
    }

    #[test]
    fn concurrent_misses_share_one_build_without_waiting_for_its_users() {
        const WORKERS: usize = 8;
        let root = tempfile::tempdir().expect("tempdir");
        let root = root.path();
        let key = key(0);
        let builds = std::sync::atomic::AtomicUsize::new(0);
        let start = std::sync::Barrier::new(WORKERS);
        let holders = std::sync::Mutex::new(0);
        let acquired = std::sync::Condvar::new();
        let all_held: Vec<bool> = std::thread::scope(|scope| {
            let workers: Vec<_> = (0..WORKERS)
                .map(|_| {
                    scope.spawn(|| {
                        start.wait();
                        let module = locked_lean_module(root, &key, |dir| {
                            builds.fetch_add(1, Ordering::Relaxed);
                            std::thread::sleep(Duration::from_millis(150));
                            fs::write(dir.join(LEAN_MODULE), [0u8; 100])
                        })
                        .expect("module");
                        *holders.lock().expect("holders") += 1;
                        acquired.notify_all();
                        // Every worker keeps its module until all workers hold one.
                        let timed_out = acquired
                            .wait_timeout_while(
                                holders.lock().expect("holders"),
                                Duration::from_secs(20),
                                |held| *held < WORKERS,
                            )
                            .expect("holders")
                            .1
                            .timed_out();
                        drop(module);
                        !timed_out
                    })
                })
                .collect();
            workers.into_iter().map(|worker| worker.join().expect("worker")).collect()
        });
        assert_eq!(all_held, [true; WORKERS], "a worker waited for another worker's module");
        assert_eq!(builds.load(Ordering::Relaxed), 1);
    }

    #[test]
    fn failed_and_partial_builds_are_not_published() {
        let root = tempfile::tempdir().expect("tempdir");
        let key = key(0);
        assert!(
            locked_lean_module(root.path(), &key, |_| Err(std::io::Error::other("no"))).is_err()
        );
        assert!(locked_lean_module(root.path(), &key, |_| Ok(())).is_err());
        assert!(!root.path().join(&key).exists());
        fs::create_dir(root.path().join(&key)).expect("partial entry");
        fs::write(root.path().join(&key).join("KayoCompare.lean"), "").expect("partial entry");
        drop(publish(root.path(), &key));
        assert!(present(root.path(), &key));
    }

    #[test]
    fn eviction_is_lru_and_spares_locked_and_recent_entries() {
        let root = tempfile::tempdir().expect("tempdir");
        let root = root.path();
        let keys: Vec<String> = (0..5).map(key).collect();
        for key in &keys {
            drop(publish(root, key));
        }
        for (key, age) in keys.iter().zip([5000, 4000, 3000, 2000, 60]) {
            set_age(root, key, Duration::from_secs(age));
        }
        let in_use = open_lean_lock(root, &keys[0]).expect("lock");
        in_use.lock_shared().expect("shared");
        fs::create_dir(root.join(".tmpbuild")).expect("foreign directory");

        evict_lean_modules(root, 500, LEAN_CACHE_GRACE).expect("within budget");
        assert!(keys.iter().all(|key| present(root, key)));

        evict_lean_modules(root, 300, LEAN_CACHE_GRACE).expect("evict");
        let left: Vec<bool> = keys.iter().map(|key| present(root, key)).collect();
        assert_eq!(left, [true, false, false, true, true]);

        evict_lean_modules(root, 0, LEAN_CACHE_GRACE).expect("evict");
        let left: Vec<bool> = keys.iter().map(|key| present(root, key)).collect();
        assert_eq!(left, [true, false, false, false, true]);
        assert!(root.join(".tmpbuild").is_dir());
        for key in &keys {
            assert!(root.join(format!("{key}.lock")).is_file(), "lock files are kept");
        }
        drop(publish(root, &keys[1]));
        assert!(present(root, &keys[1]), "an evicted entry is rebuilt");
    }

    #[test]
    fn concurrent_users_never_observe_an_evicted_module() {
        let root = tempfile::tempdir().expect("tempdir");
        let root = root.path();
        std::thread::scope(|scope| {
            for worker in 0..6u8 {
                scope.spawn(move || {
                    for round in 0..40u8 {
                        let module = publish(root, &key((worker + round) % 3));
                        for _ in 0..5 {
                            assert!(module.dir.join(LEAN_MODULE).is_file());
                            std::thread::yield_now();
                        }
                    }
                });
            }
            for _ in 0..2 {
                scope.spawn(|| {
                    for _ in 0..200 {
                        evict_lean_modules(root, 0, Duration::ZERO).expect("evict");
                    }
                });
            }
        });
    }

    #[test]
    fn declared_capability_limits_classify_as_not_applicable_without_masking_errors() {
        let ok = CanonicalOutcome::Finished {
            value: "int(1)".to_owned(),
        };
        let err = |s: &str| CanonicalOutcome::Error {
            message: s.to_owned(),
        };
        let inc = |s: &str| CanonicalOutcome::Incomplete {
            reason: s.to_owned(),
        };

        let positive = [
            (
                CompareLeg::Symbolic,
                err("SymbolicBackend::emit failed: symbolic backend error: grammar `G` requires Tier B/C runtime support unsupported by SymbolicBackend"),
            ),
            (
                CompareLeg::Symbolic,
                err("SymbolicBackend::emit failed: symbolic backend error: grammar `G` token `Tok` exceeds explicit DFA state limit (128) unsupported by SymbolicBackend"),
            ),
            (
                CompareLeg::Symbolic,
                err("SymbolicBackend::emit failed: symbolic backend error: symbolic lowering failed: grammar operation `G_parse_cst` is unsupported by SymbolicBackend"),
            ),
            (
                CompareLeg::Symbolic,
                err("SymbolicBackend::emit failed: symbolic backend error: symbolic lowering failed: unqualified intrinsic `foo` (Foo) is unsupported by SymbolicBackend"),
            ),
            (CompareLeg::Symbolic, inc(UNSUPPORTED_LIMITS_REASON)),
            (
                CompareLeg::KoreLean,
                err("kore-lean-emit:symbolic backend error: grammar `G` requires Tier B/C runtime support unsupported by SymbolicBackend"),
            ),
            (
                CompareLeg::KoreLean,
                err("kore-lean-emit:symbolic backend error: grammar `G` token `Tok` exceeds explicit DFA state limit (128) unsupported by SymbolicBackend"),
            ),
            (
                CompareLeg::KoreLean,
                err("kore-lean-emit:symbolic backend error: symbolic lowering failed: grammar operation `G_unparse` is unsupported by SymbolicBackend"),
            ),
            (
                CompareLeg::KoreLean,
                err("kore-lean-emit:symbolic backend error: symbolic lowering failed: unqualified intrinsic `foo` (Foo) is unsupported by SymbolicBackend"),
            ),
            (CompareLeg::KoreLean, inc(UNSUPPORTED_LIMITS_REASON)),
            (
                CompareLeg::Lean,
                err("LeanBackend::emit failed: lean backend error: grammar `G` requires Tier B/C runtime support unsupported by LeanBackend"),
            ),
            (
                CompareLeg::Lean,
                err("LeanBackend batch emit failed: lean backend error: grammar `G` token `Tok` exceeds explicit DFA state limit (128) unsupported by LeanBackend"),
            ),
            (
                CompareLeg::Lean,
                err("LeanBackend::emit failed: lean backend error: grammar operation `G_unparse` is unsupported by `lean` backend"),
            ),
            (
                CompareLeg::Lean,
                err("LeanBackend batch emit failed: lean backend error: unqualified intrinsic `foo` (Foo) is unsupported by `lean` backend"),
            ),
            (CompareLeg::Lean, inc(UNSUPPORTED_LIMITS_REASON)),
            (
                CompareLeg::Native,
                err("NativeBackend::emit failed: native backend error: grammar `G` requires Tier B/C runtime support unsupported by NativeBackend"),
            ),
            (
                CompareLeg::Native,
                err("native batch requires unsupported grammar: native backend error: grammar `G` token `Tok` exceeds explicit DFA state limit (128) unsupported by NativeBackend"),
            ),
            (
                CompareLeg::Native,
                err("NativeBackend::emit failed: native backend error: unqualified intrinsic `foo` (Foo) is unsupported by `native` backend"),
            ),
        ];
        for (leg, actual) in &positive {
            assert!(
                unsupported_capability_reason(*leg, actual).is_some(),
                "expected NotApplicable for {leg:?}: {actual:?}"
            );
            assert_eq!(
                judge_scoreboard_leg(*leg, &ok, actual),
                LegVerdict::NotApplicable
            );
            assert!(
                unsupported_capability_reason(CompareLeg::CoreEval, actual).is_none(),
                "CoreEval must never classify capability limits as NotApplicable"
            );
            assert!(
                unsupported_capability_reason(CompareLeg::Tooling, actual).is_none(),
                "Tooling must never classify capability limits as NotApplicable"
            );
        }
    }

    #[test]
    fn declared_capability_limits_fail_closed_on_wrong_prefix_or_leg() {
        let ok = CanonicalOutcome::Finished {
            value: "int(1)".to_owned(),
        };
        let err = |s: &str| CanonicalOutcome::Error {
            message: s.to_owned(),
        };
        let inc = |s: &str| CanonicalOutcome::Incomplete {
            reason: s.to_owned(),
        };
        let negative = [
            // Cross-leg wrong prefixes or backend labels must fail closed.
            (
                CompareLeg::Symbolic,
                err("LeanBackend::emit failed: lean backend error: grammar `G` requires Tier B/C runtime support unsupported by LeanBackend"),
            ),
            (
                CompareLeg::KoreLean,
                err("SymbolicBackend::emit failed: symbolic backend error: grammar `G` requires Tier B/C runtime support unsupported by SymbolicBackend"),
            ),
            (
                CompareLeg::Symbolic,
                err("SymbolicBackend::emit failed: symbolic backend error: grammar `G` requires Tier B/C runtime support unsupported by LeanBackend"),
            ),
            // Unanchored / post-emit errors quoting capability text must fail closed.
            (
                CompareLeg::Native,
                err("rustc lib failed: error: grammar `G` requires Tier B/C runtime support unsupported by NativeBackend"),
            ),
            (
                CompareLeg::Lean,
                err("lean --run failed: grammar operation `G_unparse` is unsupported by `lean` backend"),
            ),
            (
                CompareLeg::Symbolic,
                err("invalid emitted KORE: grammar `G` requires Tier B/C runtime support unsupported by SymbolicBackend"),
            ),
            (
                CompareLeg::Symbolic,
                err("grammar `G` requires Tier B/C runtime support unsupported by SymbolicBackend"),
            ),
            // Native must never mark grammar ops or normative limits as NotApplicable.
            (
                CompareLeg::Native,
                err("NativeBackend::emit failed: native backend error: grammar operation `G_parse_cst` is unsupported by `native` backend"),
            ),
            (CompareLeg::Native, inc(UNSUPPORTED_LIMITS_REASON)),
            // Tooling must never mark any error or limits refusal as NotApplicable.
            (
                CompareLeg::Tooling,
                err("ToolingBackend::emit failed: tooling backend error: grammar `G` requires Tier B/C runtime support unsupported by ToolingBackend"),
            ),
            (CompareLeg::Tooling, inc(UNSUPPORTED_LIMITS_REASON)),
            // General backend errors, real incompletes, and value disagreements must never be masked.
            (
                CompareLeg::Symbolic,
                err("SymbolicBackend::emit failed: symbolic backend error: unexpected lowering bug"),
            ),
            (CompareLeg::Symbolic, inc("symbolic-step-limit")),
            (
                CompareLeg::Symbolic,
                CanonicalOutcome::Finished {
                    value: "int(2)".to_owned(),
                },
            ),
        ];
        for (leg, actual) in &negative {
            assert!(
                unsupported_capability_reason(*leg, actual).is_none(),
                "must fail closed for {leg:?}: {actual:?}"
            );
            assert_ne!(
                judge_scoreboard_leg(*leg, &ok, actual),
                LegVerdict::NotApplicable,
                "scoreboard must not mask {leg:?}: {actual:?}"
            );
        }
    }

    #[test]
    fn reusable_and_single_use_worlds_give_the_same_outcome() {
        if !lean_toolchain_available() {
            return;
        }
        let core = crate::lang::elaborate_spec(
            "const K: U8 = 250;
             fn add(x: U8) -> U8 { x + K }
             test ok { add(1) }
             test overflow { add(9) }",
        )
        .expect("elaborate");
        for test in &core.tests {
            let single = core.with_tests(vec![test.clone()]).expect("single");
            let (source, boundary) = single_source(&single).expect("emit");
            assert!(source[..boundary].contains("add"));
            assert!(!source[..boundary].contains("__kayo_test_main"));
            assert!(source[boundary..].starts_with("def __kayo_test_main"));
            let expected = evaluate_core_leg(CompareLeg::CoreEval, &single);
            assert!(expected.is_completed(), "{expected:?}");
            assert_eq!(eval_core_lean(&single, false), expected);
            assert_eq!(eval_core_lean(&single, true), expected);
        }
    }
}
