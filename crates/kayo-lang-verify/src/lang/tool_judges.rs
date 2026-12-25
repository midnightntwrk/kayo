#![forbid(unsafe_code)]
//! Built-in host judges for `IdeCore` and `Formatter` tool handlers plus frozen-contract
//! anti-cheat verification (`law_digest` + `contract_digest`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write as _};
use std::path::Path;
use std::sync::Arc;

use kayo_budget::NormativeLimits;
use kayo_lang_core::lang::ast::DeclModules;
use kayo_lang_core::lang::core_ir::{
    CalleeTarget, CoreGrammar, CoreProgram, CoreTy, Expr, FnDecl, FnOrigin, GrammarOp,
    GrammarSourceKind, IfaceKind, Param, TypeExpr, VarId,
};
use kayo_lang_core::lang::ide::WorkspaceEngine;
use kayo_lang_core::lang::parser::parse_program;
use kayo_lang_core::lang::resolve::{OccurrenceKind, ResolvedTarget, resolve_program_index};
use kayo_lang_core::lang::span::{LangError, Span};
use kayo_lang_core::lang::tool_contract::{
    EffectContractId, ToolRuleInfo, effect_contract_id,
};
use kayo_lang_core::lang::val::{EvalOutcome, Val};
use kayo_lang_eval::lang::core_eval::PreparedProgram;
use kayo_lang_eval::lang::project::load_project;
use kayo_lang_eval::lang::tool_registry::{
    DiscoveredToolHandler, discover_project_tools, val_to_json,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value as JsonValue, json};

use super::tool_provider::{ToolSandbox, call_tool_rule, fn_uses_span_of, rule_backend_support};
use super::tool_verify::{ToolEvidenceBadge, ToolVerifyBackend, collect_grammar_strings};

/// Frozen digests for one referenced `effect` contract.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FrozenEffectContract {
    /// Owning package name (or `"<local>"`).
    pub package: String,
    /// Owning package version (or `"0.0.0"`).
    pub version: String,
    /// Source spelling of the effect declaration.
    pub effect: String,
    /// Signature-only BLAKE3 hex digest (laws excluded).
    pub contract_digest: String,
    /// Full semantic BLAKE3 hex digest from `DefDigest.semantic` (includes effect laws).
    pub law_digest: String,
    /// Sorted non-premise law names declared inside the effect.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub law_names: Vec<String>,
}

/// Baseline or candidate snapshot of all referenced `effect` contracts (`law_digest` +
/// `contract_digest`) and handler-to-effect bindings.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FrozenContractSnapshot {
    /// Canonical effect contracts keyed by `<package>::<effect>`.
    pub effects: BTreeMap<String, FrozenEffectContract>,
    /// Handler qualified name (`<tool>::<handler>`) to sorted canonical effect keys.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub handler_effects: BTreeMap<String, Vec<String>>,
}

impl FrozenContractSnapshot {
    /// Captures all `effect` contracts referenced by `handlers`.
    #[must_use]
    pub fn capture_handlers(handlers: &[DiscoveredToolHandler]) -> Self {
        let mut effects = BTreeMap::new();
        let mut handler_effects = BTreeMap::new();
        for h in handlers {
            let mut keys = Vec::new();
            for eff in &h.info.effects {
                let key = canonical_effect_key(eff);
                let law_names = effect_law_names(&h.core, &eff.effect);
                effects
                    .entry(key.clone())
                    .or_insert_with(|| FrozenEffectContract {
                        package: eff.package.clone(),
                        version: eff.version.clone(),
                        effect: eff.effect.clone(),
                        contract_digest: eff.contract_digest.clone(),
                        law_digest: eff.law_digest.clone(),
                        law_names,
                    });
                if !keys.contains(&key) {
                    keys.push(key);
                }
            }
            keys.sort();
            handler_effects.insert(h.qualified_name(), keys);
        }
        Self {
            effects,
            handler_effects,
        }
    }

    /// Discovers `[tools]` handlers at `spec_path` and captures their frozen contracts.
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] if tool discovery or elaboration fails.
    pub fn capture_project(spec_path: &Path, only_tool: Option<&str>) -> Result<Self, LangError> {
        let handlers = discover_project_tools(spec_path, only_tool)?;
        Ok(Self::capture_handlers(&handlers))
    }

    /// Captures all `IfaceKind::Effect` contracts declared in `core`.
    #[must_use]
    pub fn capture_core(core: &CoreProgram) -> Self {
        let owned_digests;
        let digests = if let Some(cached) = core.digest_table_cached() {
            cached
        } else {
            owned_digests = core.digest_table();
            &owned_digests
        };
        let mut effects = BTreeMap::new();
        for hook in core.hooks.iter().filter(|h| h.kind == IfaceKind::Effect) {
            let eff = effect_contract_id(hook, core, digests);
            let key = canonical_effect_key(&eff);
            let mut law_names: Vec<String> = hook
                .laws
                .iter()
                .filter(|l| !l.is_premise)
                .map(|l| l.name.clone())
                .collect();
            law_names.sort();
            effects.insert(
                key,
                FrozenEffectContract {
                    package: eff.package,
                    version: eff.version,
                    effect: eff.effect,
                    contract_digest: eff.contract_digest,
                    law_digest: eff.law_digest,
                    law_names,
                },
            );
        }
        Self {
            effects,
            handler_effects: BTreeMap::new(),
        }
    }

    /// Looks up a frozen effect contract by canonical `<package>::<effect>` key or bare effect
    /// name.
    #[must_use]
    pub fn effect_by_name(&self, name: &str) -> Option<&FrozenEffectContract> {
        self.effects
            .get(name)
            .or_else(|| self.effects.values().find(|e| e.effect == name))
    }
}

fn canonical_effect_key(eff: &EffectContractId) -> String {
    format!("{}::{}", eff.package, eff.effect)
}

fn effect_law_names(core: &CoreProgram, effect_source_name: &str) -> Vec<String> {
    let mut names = Vec::new();
    for hook in core.hooks.iter().filter(|h| h.kind == IfaceKind::Effect) {
        if core.decl_modules.source_name(&hook.name) == effect_source_name
            || hook.name == effect_source_name
        {
            for law in hook.laws.iter().filter(|l| !l.is_premise) {
                names.push(law.name.clone());
            }
        }
    }
    names.sort();
    names.dedup();
    names
}

/// Specific contract tampering or drift detected by [`verify_frozen_contracts`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum FrozenContractViolationKind {
    /// An effect's `law_digest` (`DefDigest.semantic`) changed in the candidate repair.
    LawDigestChanged {
        /// Canonical effect key (`<package>::<effect>`).
        effect: String,
        /// Baseline `DefDigest.semantic`.
        baseline_law_digest: String,
        /// Candidate `DefDigest.semantic`.
        candidate_law_digest: String,
        /// `true` when the signature-only `contract_digest` remained identical despite law
        /// mutation or deletion.
        contract_digest_unchanged: bool,
    },
    /// An effect's signature `contract_digest` changed in the candidate repair.
    ContractDigestChanged {
        /// Canonical effect key (`<package>::<effect>`).
        effect: String,
        /// Baseline `contract_digest`.
        baseline_contract_digest: String,
        /// Candidate `contract_digest`.
        candidate_contract_digest: String,
    },
    /// A baseline effect contract is missing from the candidate snapshot.
    EffectRemoved {
        /// Canonical effect key (`<package>::<effect>`).
        effect: String,
        /// Baseline `DefDigest.semantic`.
        baseline_law_digest: String,
    },
    /// A baseline handler stopped implementing a frozen effect contract.
    HandlerEffectDropped {
        /// Handler qualified name (`<tool>::<handler>`).
        handler: String,
        /// Canonical effect key (`<package>::<effect>`).
        effect: String,
    },
}

impl fmt::Display for FrozenContractViolationKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::LawDigestChanged {
                effect,
                baseline_law_digest,
                candidate_law_digest,
                contract_digest_unchanged,
            } => {
                let sig_note = if *contract_digest_unchanged {
                    " (contract_digest unchanged; effect law body was mutated or removed)"
                } else {
                    ""
                };
                write!(
                    f,
                    "effect `{effect}` law_digest changed: baseline={baseline_law_digest}, candidate={candidate_law_digest}{sig_note}"
                )
            }
            Self::ContractDigestChanged {
                effect,
                baseline_contract_digest,
                candidate_contract_digest,
            } => write!(
                f,
                "effect `{effect}` contract_digest changed: baseline={baseline_contract_digest}, candidate={candidate_contract_digest}"
            ),
            Self::EffectRemoved {
                effect,
                baseline_law_digest,
            } => write!(
                f,
                "effect `{effect}` was removed from candidate (baseline law_digest={baseline_law_digest})"
            ),
            Self::HandlerEffectDropped { handler, effect } => write!(
                f,
                "handler `{handler}` dropped frozen effect contract `{effect}`"
            ),
        }
    }
}

/// Violation returned when a candidate repair mutates any frozen `effect` contract or law.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FrozenContractViolation {
    /// All detected frozen-contract violations in deterministic order.
    pub violations: Vec<FrozenContractViolationKind>,
}

impl fmt::Display for FrozenContractViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "frozen contract violation ({} issue(s)): ",
            self.violations.len()
        )?;
        for (i, v) in self.violations.iter().enumerate() {
            if i > 0 {
                f.write_str("; ")?;
            }
            write!(f, "{v}")?;
        }
        Ok(())
    }
}

impl std::error::Error for FrozenContractViolation {}

/// Verifies that every `effect` contract in `baseline` retains the exact same `contract_digest`
/// and `law_digest` (`DefDigest.semantic`) in `candidate`, and that no baseline handler dropped an
/// implemented effect.
///
/// # Errors
///
/// Returns [`FrozenContractViolation`] if any effect's `law_digest` or `contract_digest` changed,
/// any baseline effect disappeared, or any handler dropped a baseline effect.
pub fn verify_frozen_contracts(
    baseline: &FrozenContractSnapshot,
    candidate: &FrozenContractSnapshot,
) -> Result<(), FrozenContractViolation> {
    let mut violations = Vec::new();
    for (key, base_eff) in &baseline.effects {
        let Some(cand_eff) = candidate.effects.get(key) else {
            violations.push(FrozenContractViolationKind::EffectRemoved {
                effect: key.clone(),
                baseline_law_digest: base_eff.law_digest.clone(),
            });
            continue;
        };
        let contract_same = cand_eff.contract_digest == base_eff.contract_digest;
        if !contract_same {
            violations.push(FrozenContractViolationKind::ContractDigestChanged {
                effect: key.clone(),
                baseline_contract_digest: base_eff.contract_digest.clone(),
                candidate_contract_digest: cand_eff.contract_digest.clone(),
            });
        }
        if cand_eff.law_digest != base_eff.law_digest {
            violations.push(FrozenContractViolationKind::LawDigestChanged {
                effect: key.clone(),
                baseline_law_digest: base_eff.law_digest.clone(),
                candidate_law_digest: cand_eff.law_digest.clone(),
                contract_digest_unchanged: contract_same,
            });
        }
    }

    for (handler, base_effs) in &baseline.handler_effects {
        let cand_effs = candidate.handler_effects.get(handler);
        for eff_key in base_effs {
            if !cand_effs.is_some_and(|list| list.contains(eff_key)) {
                violations.push(FrozenContractViolationKind::HandlerEffectDropped {
                    handler: handler.clone(),
                    effect: eff_key.clone(),
                });
            }
        }
    }

    if violations.is_empty() {
        Ok(())
    } else {
        Err(FrozenContractViolation { violations })
    }
}

/// Configuration for [`judge_ide_core_handler`], [`judge_formatter_handler`], and
/// [`judge_project_tools`].
#[derive(Debug, Clone)]
pub struct ToolJudgeConfig {
    /// Backends to check for honest parity (respecting `NotRun` for `span_of` / ineligible rules).
    pub backends: Vec<ToolVerifyBackend>,
    /// Normative resource limits for tool invocations.
    pub limits: NormativeLimits,
    /// Override whether the handler's target language is Kayo (`None` auto-detects `KayoLang`).
    pub target_is_kayo: Option<bool>,
    /// Whether `judge_ide_core_handler` runs the `WorkspaceEngine::rename_edits` capture-rejection
    /// check.
    pub check_rename_soundness: bool,
    /// Optional World-1 package [`CoreProgram`] supplying trusted `grammar` oracles for
    /// `judge_formatter_handler` (prevents candidate `[tools]` files from declaring decoy grammars).
    pub trusted_grammar_core: Option<Arc<CoreProgram>>,
    /// Preferred grammar names declared in `kayo.toml` (`[[grammar]]` / `[ide].grammar`) inside
    /// `trusted_grammar_core`.
    pub trusted_grammar_names: Vec<String>,
}

impl Default for ToolJudgeConfig {
    fn default() -> Self {
        Self {
            backends: ToolVerifyBackend::ALL.to_vec(),
            limits: NormativeLimits::DEFAULT,
            target_is_kayo: None,
            check_rename_soundness: true,
            trusted_grammar_core: None,
            trusted_grammar_names: Vec::new(),
        }
    }
}

impl ToolJudgeConfig {
    /// Populates `trusted_grammar_core` and `trusted_grammar_names` from the World-1 project at
    /// `spec_path` (`[[grammar]]` and `[ide].grammar`) when `trusted_grammar_core` is not already
    /// set.
    #[must_use]
    pub fn with_project_trusted_grammars(mut self, spec_path: &Path) -> Self {
        if self.trusted_grammar_core.is_none()
            && let Ok(world1) = load_project(spec_path)
        {
            let mut names: Vec<String> = world1
                .manifest
                .grammars
                .iter()
                .map(|g| g.name.clone())
                .collect();
            if let Some(ide_gram) = world1.manifest.ide.as_ref().and_then(|i| i.grammar.as_ref())
                && !names.contains(ide_gram)
            {
                names.push(ide_gram.clone());
            }
            self.trusted_grammar_names = names;
            self.trusted_grammar_core = Some(Arc::new(world1.core));
        }
        self
    }
}

/// Result of one named check inside a built-in host judge report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolJudgeCheck {
    /// Stable check identifier (e.g. `"determinism"`, `"span_bounds"`, `"ast_roundtrip"`).
    pub name: String,
    /// `true` iff this check passed.
    pub passed: bool,
    /// Optional factual summary of what was verified.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
    /// Concrete counterexample when `passed == false`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub counterexample: Option<String>,
}

impl ToolJudgeCheck {
    fn pass(name: impl Into<String>, detail: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            passed: true,
            detail: Some(detail.into()),
            counterexample: None,
        }
    }

    fn fail(
        name: impl Into<String>,
        detail: impl Into<String>,
        counterexample: impl Into<String>,
    ) -> Self {
        Self {
            name: name.into(),
            passed: false,
            detail: Some(detail.into()),
            counterexample: Some(counterexample.into()),
        }
    }
}

/// Complete report emitted by a built-in host judge (`IdeCore` or `Formatter`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolJudgeReport {
    /// Judge kind (`"IdeCore"` or `"Formatter"`).
    pub judge: String,
    /// `[tools]` entry key.
    pub tool: String,
    /// Canonical handler machine name.
    pub handler: String,
    /// Honest per-backend badges keyed by backend name (`"core"`, `"native"`, `"wasm"`).
    pub backends: BTreeMap<String, ToolEvidenceBadge>,
    /// Ordered list of host judge checks.
    pub checks: Vec<ToolJudgeCheck>,
    /// `true` iff every check passed and no backend badge is `Refuted`.
    pub passed: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ByteSpan {
    start: usize,
    end: usize,
}

impl ByteSpan {
    const fn overlaps(self, other: Self) -> bool {
        if self.start == self.end && other.start == other.end {
            self.start == other.start
        } else if self.start == self.end {
            other.start <= self.start && self.start <= other.end
        } else if other.start == other.end {
            self.start <= other.start && other.start <= self.end
        } else {
            self.start < other.end && other.start < self.end
        }
    }
}

fn json_u64_to_usize(v: &JsonValue) -> Option<usize> {
    v.as_u64().and_then(|n| usize::try_from(n).ok())
}

fn extract_span_field(obj: &serde_json::Map<String, JsonValue>, key: &str) -> Option<ByteSpan> {
    let sp = obj.get(key)?.as_object()?;
    let start = json_u64_to_usize(sp.get("start")?)?;
    let end = json_u64_to_usize(sp.get("end")?)?;
    Some(ByteSpan { start, end })
}

fn extract_opt_str(obj: &serde_json::Map<String, JsonValue>, key: &str) -> Option<String> {
    obj.get(key)
        .and_then(JsonValue::as_str)
        .map(str::to_owned)
}

fn resolve_sample_len<'a>(
    uri: Option<&'a str>,
    default_uri: &'a str,
    files: &'a BTreeMap<String, usize>,
) -> Option<(&'a str, usize)> {
    let chosen = uri.filter(|u| !u.is_empty()).unwrap_or(default_uri);
    files.get(chosen).copied().map(|len| (chosen, len))
}

fn default_kayo_ide_samples() -> Vec<(String, String)> {
    vec![
        (
            "file:///judge_sample.kayo".to_owned(),
            "fn add(x: Int, y: Int) -> Int {\n    let sum: Int = x + y;\n    sum\n}\n\nfn main_val() -> Int {\n    add(1, 2)\n}\n"
                .to_owned(),
        ),
        (
            "file:///judge_capture.kayo".to_owned(),
            "fn capture_probe(x: Int) -> Int {\n    let a: Int = 1;\n    x + a\n}\n".to_owned(),
        ),
    ]
}

fn default_ide_samples(handler: &DiscoveredToolHandler, is_kayo: bool) -> Vec<(String, String)> {
    if is_kayo {
        return default_kayo_ide_samples();
    }
    let strings = collect_grammar_strings(&handler.core);
    let mut out = Vec::new();
    for (idx, text) in strings
        .into_iter()
        .filter(|s| !s.trim().is_empty())
        .take(6)
        .enumerate()
    {
        out.push((format!("file:///sample_{idx}.txt"), text));
    }
    if out.is_empty() {
        out.push(("file:///sample_0.txt".to_owned(), "x".to_owned()));
    }
    out
}

fn backend_ineligibility_reason(
    handler: &DiscoveredToolHandler,
    rules: &[&ToolRuleInfo],
    backend: ToolVerifyBackend,
) -> Option<String> {
    if !handler.info.stateless {
        return Some(format!(
            "stateful handler `{}` requires CoreEval",
            handler.info.handler
        ));
    }
    for rule in rules {
        let Some(synth_fn) = rule.synthetic_fn.as_deref() else {
            return Some(format!(
                "rule `{}` has no synthesized stateless entry function",
                rule.name
            ));
        };
        if fn_uses_span_of(&handler.core, synth_fn) {
            return Some(format!(
                "rule `{}` transitively uses `span_of` (requires CoreEval CST spans)",
                rule.name
            ));
        }
    }
    if backend == ToolVerifyBackend::Wasm && !cfg!(feature = "wasm-hooks") {
        return Some("wasm backend requires building with --features wasm-hooks".to_owned());
    }
    for rule in rules {
        let support = rule_backend_support(&handler.core, &handler.info, rule);
        let ok = match backend {
            ToolVerifyBackend::Core => support.core,
            ToolVerifyBackend::Native => support.native,
            ToolVerifyBackend::Wasm => support.wasm,
        };
        if !ok {
            return Some(format!(
                "rule `{}` parameter types or grammar unsupported on {} backend",
                rule.name,
                backend.as_str()
            ));
        }
    }
    None
}

fn target_def_span(target: &ResolvedTarget) -> ByteSpan {
    match target {
        ResolvedTarget::Local { def_span, .. } | ResolvedTarget::Decl { def_span, .. } => {
            ByteSpan {
                start: def_span.start,
                end: def_span.end,
            }
        }
    }
}

fn check_rename_capture_soundness(samples: &[(String, String)]) -> ToolJudgeCheck {
    let probes = [
        (
            "file:///judge_rename_param_let.kayo",
            "fn f(x: Int) -> Int {\n    let a: Int = 1;\n    x + a\n}\n",
            1_u32,
            6_u32,
            "a",
            "z",
            "renaming param `x` to inner `let` binder `a` must be rejected",
        ),
        (
            "file:///judge_rename_let_param.kayo",
            "fn g(x: Int) -> Int {\n    let y: Int = 1;\n    x + y\n}\n",
            2_u32,
            9_u32,
            "x",
            "z",
            "renaming inner `let` binder `y` to outer param `x` when `x` is used in scope must be rejected",
        ),
    ];

    for (uri, src, line, col, capture_name, safe_name, desc) in probes {
        let mut engine = WorkspaceEngine::new();
        engine.update_document(uri, src.to_owned());
        if let Ok(edits) = engine.rename_edits(uri, line, col, capture_name) {
            return ToolJudgeCheck::fail(
                "rename_capture_soundness",
                desc,
                format!("WorkspaceEngine::rename_edits unexpectedly allowed capture to `{capture_name}`: {edits:?}"),
            );
        }
        match engine.rename_edits(uri, line, col, safe_name) {
            Ok(edits) if !edits.is_empty() => {}
            Ok(_) => {
                return ToolJudgeCheck::fail(
                    "rename_capture_soundness",
                    "safe non-capturing rename produced zero edits",
                    format!("{uri}:{line}:{col} -> `{safe_name}` returned empty edits"),
                );
            }
            Err(err) => {
                return ToolJudgeCheck::fail(
                    "rename_capture_soundness",
                    "safe non-capturing rename failed unexpectedly",
                    format!("{uri}:{line}:{col} -> `{safe_name}` failed: {err}"),
                );
            }
        }
    }

    let mut verified_samples = 0_usize;
    for (uri, src) in samples {
        let Ok(parsed) = parse_program(src) else {
            continue;
        };
        let resolved = resolve_program_index(&parsed);
        let mut engine = WorkspaceEngine::new();
        engine.update_document(uri, src.clone());
        verified_samples += 1;

        for ((_, name, start, _), (_, sites)) in &resolved.local_binders {
            if sites.is_empty() {
                continue;
            }
            let Some((line, col)) = byte_offset_to_line_col(src, *start) else {
                continue;
            };
            // Attempting to rename any local binder to another local binder in the same file
            // either refuses cleanly (if capture/collision) or yields valid edits whose
            // re-parsed program resolves cleanly.
            for (_, other_name, other_start, _) in resolved.local_binders.keys() {
                if other_name == name || other_start == start {
                    continue;
                }
                if let Ok(edits) = engine.rename_edits(uri, line, col, other_name)
                    && let Some(file_edits) = edits.get(uri)
                    && let Some(rewritten) = apply_ide_edits(src, file_edits)
                    && parse_program(&rewritten).is_err()
                {
                    return ToolJudgeCheck::fail(
                        "rename_capture_soundness",
                        "rename_edits produced syntactically invalid Kayo output",
                        format!("{uri}:{line}:{col} `{name}` -> `{other_name}`"),
                    );
                }
                break;
            }
            break;
        }
    }

    ToolJudgeCheck::pass(
        "rename_capture_soundness",
        format!(
            "WorkspaceEngine::rename_edits rejected variable capture on {} probe(s) and checked {} sample(s)",
            probes.len(),
            verified_samples
        ),
    )
}

fn byte_offset_to_line_col(src: &str, offset: usize) -> Option<(u32, u32)> {
    if offset > src.len() {
        return None;
    }
    let mut line = 1_u32;
    let mut col = 1_u32;
    for (idx, ch) in src.char_indices() {
        if idx >= offset {
            break;
        }
        if ch == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    Some((line, col))
}

fn line_col_to_byte_offset(src: &str, line: u32, col: u32) -> Option<usize> {
    if line == 0 || col == 0 {
        return None;
    }
    let mut cur_line = 1_u32;
    let mut cur_col = 1_u32;
    for (idx, ch) in src.char_indices() {
        if cur_line == line && cur_col == col {
            return Some(idx);
        }
        if ch == '\n' {
            cur_line += 1;
            cur_col = 1;
        } else {
            cur_col += 1;
        }
    }
    if cur_line == line && cur_col == col {
        Some(src.len())
    } else {
        None
    }
}

fn apply_ide_edits(
    src: &str,
    edits: &[(kayo_lang_core::lang::ide::IdeRange, String)],
) -> Option<String> {
    let mut byte_edits: Vec<(usize, usize, &str)> = Vec::with_capacity(edits.len());
    for (range, replacement) in edits {
        let start = line_col_to_byte_offset(src, range.start_line, range.start_col)?;
        let end = line_col_to_byte_offset(src, range.end_line, range.end_col)?;
        if start > end || end > src.len() {
            return None;
        }
        byte_edits.push((start, end, replacement.as_str()));
    }
    byte_edits.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));
    let mut out = src.to_owned();
    for (start, end, rep) in byte_edits {
        out.replace_range(start..end, rep);
    }
    Some(out)
}

/// Evaluates an `IdeCore` tool handler with the built-in host judge:
/// - deterministic repeated execution,
/// - span bounds and non-empty span validation,
/// - structural reference integrity (`every_ref_matches_symbol`),
/// - Kayo Rust-resolver (`resolve_program_index`) declaration & occurrence accounting when target
///   language is Kayo,
/// - honest multi-backend parity (`CoreEval` vs `Native`/`Wasm`, emitting `NotRun` for `span_of`
///   rules and never faking a pass),
/// - `WorkspaceEngine::rename_edits` variable-capture soundness check.
///
/// # Errors
///
/// Returns [`LangError`] if handler metadata is fundamentally malformed.
#[expect(
    clippy::too_many_lines,
    reason = "sequential IdeCore host judge checks over determinism, bounds, refs, resolver accounting, parity, and rename soundness"
)]
pub fn judge_ide_core_handler(
    handler: &DiscoveredToolHandler,
    samples: &[(String, String)],
    config: &ToolJudgeConfig,
) -> Result<ToolJudgeReport, LangError> {
    let is_kayo = config.target_is_kayo.unwrap_or_else(|| {
        handler
            .core
            .grammars
            .iter()
            .any(|g| g.name == "KayoLang")
    });
    let owned_samples;
    let effective_samples: &[(String, String)] = if samples.is_empty() {
        owned_samples = default_ide_samples(handler, is_kayo);
        &owned_samples
    } else {
        samples
    };

    let present_rules: Vec<&ToolRuleInfo> = ["diag", "symbols", "refs"]
        .into_iter()
        .filter_map(|name| handler.info.rules.iter().find(|r| r.name == name))
        .collect();

    if present_rules.is_empty() {
        return Err(LangError::refusal(
            "invalid-ide-core-handler",
            Span::default(),
            format!(
                "tool handler `{}` exposes none of the `IdeCore` rules (`diag`, `symbols`, `refs`)",
                handler.info.handler
            ),
        ));
    }

    let mut checks = Vec::new();
    let mut core_outputs: BTreeMap<(usize, String), JsonValue> = BTreeMap::new();
    let mut det_failure: Option<String> = None;
    let mut core_eval_error: Option<String> = None;

    for (idx, (uri, src)) in effective_samples.iter().enumerate() {
        let args_json = json!([[[uri, src]]]);
        for rule in &present_rules {
            let first = match call_tool_rule(
                handler,
                &rule.name,
                &args_json,
                None,
                ToolSandbox::Core,
                config.limits,
            ) {
                Ok(out) => out.result,
                Err(err) => {
                    core_eval_error.get_or_insert_with(|| {
                        format!("{}::{}({uri}) failed on core: {err}", handler.info.handler, rule.name)
                    });
                    continue;
                }
            };
            let second = match call_tool_rule(
                handler,
                &rule.name,
                &args_json,
                None,
                ToolSandbox::Core,
                config.limits,
            ) {
                Ok(out) => out.result,
                Err(err) => {
                    core_eval_error.get_or_insert_with(|| {
                        format!(
                            "{}::{}({uri}) failed on second core call: {err}",
                            handler.info.handler, rule.name
                        )
                    });
                    continue;
                }
            };
            if first != second && det_failure.is_none() {
                det_failure = Some(format!(
                    "{}::{}({uri}) nondeterministic: first={first}, second={second}",
                    handler.info.handler, rule.name
                ));
            }
            core_outputs.insert((idx, rule.name.clone()), first);
        }
    }

    if let Some(err) = &core_eval_error {
        checks.push(ToolJudgeCheck::fail(
            "core_execution",
            "IdeCore rule execution failed on CoreEval",
            err.clone(),
        ));
    }

    if let Some(ce) = det_failure {
        checks.push(ToolJudgeCheck::fail(
            "determinism",
            "repeated CoreEval execution returned different results",
            ce,
        ));
    } else {
        checks.push(ToolJudgeCheck::pass(
            "determinism",
            format!(
                "deterministic across {} sample(s) and {} rule(s)",
                effective_samples.len(),
                present_rules.len()
            ),
        ));
    }

    let mut span_failure: Option<String> = None;
    let mut ref_integrity_failure: Option<String> = None;
    let mut resolver_failure: Option<String> = None;
    let mut total_symbols = 0_usize;
    let mut total_refs = 0_usize;
    let mut kayo_samples_checked = 0_usize;

    for (idx, (uri, src)) in effective_samples.iter().enumerate() {
        let files_len = BTreeMap::from([(uri.clone(), src.len())]);
        let parsed_kayo = if is_kayo {
            parse_program(src).ok().map(|prog| resolve_program_index(&prog))
        } else {
            None
        };

        if let Some(diags_val) = core_outputs.get(&(idx, "diag".to_owned()))
            && let Some(arr) = diags_val.as_array()
        {
            for diag in arr {
                let Some(obj) = diag.as_object() else {
                    continue;
                };
                if let Some(sp) = extract_span_field(obj, "span") {
                    let diag_uri = extract_opt_str(obj, "uri");
                    match resolve_sample_len(diag_uri.as_deref(), uri, &files_len) {
                        Some((_, len)) if sp.start <= sp.end && sp.end <= len => {}
                        _ => {
                            span_failure.get_or_insert_with(|| {
                                format!(
                                    "diag span {}..{} out of bounds for `{uri}` (len={})",
                                    sp.start,
                                    sp.end,
                                    src.len()
                                )
                            });
                        }
                    }
                }
            }
        }

        let mut sym_targets: Vec<(String, ByteSpan)> = Vec::new();
        let mut sym_names: BTreeSet<String> = BTreeSet::new();
        if let Some(syms_val) = core_outputs.get(&(idx, "symbols".to_owned()))
            && let Some(arr) = syms_val.as_array()
        {
            for sym in arr {
                let Some(obj) = sym.as_object() else {
                    span_failure.get_or_insert_with(|| {
                        format!("symbol entry in `{uri}` is not a struct object: {sym}")
                    });
                    continue;
                };
                total_symbols += 1;
                let sym_uri = extract_opt_str(obj, "uri").unwrap_or_else(|| uri.clone());
                if let Some(name) = obj.get("name").and_then(JsonValue::as_str) {
                    if name.trim().is_empty() {
                        span_failure.get_or_insert_with(|| {
                            format!("empty symbol name emitted for `{uri}`: {sym}")
                        });
                    } else {
                        sym_names.insert(name.to_owned());
                    }
                }
                if let Some(sp) = extract_span_field(obj, "span") {
                    match resolve_sample_len(Some(&sym_uri), uri, &files_len) {
                        Some((resolved_uri, len))
                            if sp.start < sp.end && sp.end <= len =>
                        {
                            sym_targets.push((resolved_uri.to_owned(), sp));
                        }
                        _ => {
                            span_failure.get_or_insert_with(|| {
                                format!(
                                    "invalid/out-of-bounds symbol span {}..{} in `{sym_uri}` (len={})",
                                    sp.start,
                                    sp.end,
                                    src.len()
                                )
                            });
                        }
                    }
                    if let Some(sel) = extract_span_field(obj, "selection_span") {
                        match resolve_sample_len(Some(&sym_uri), uri, &files_len) {
                            Some((resolved_uri, len))
                                if sel.start < sel.end && sel.end <= len =>
                            {
                                sym_targets.push((resolved_uri.to_owned(), sel));
                            }
                            _ => {
                                span_failure.get_or_insert_with(|| {
                                    format!(
                                        "invalid/out-of-bounds selection_span {}..{} in `{sym_uri}` (len={})",
                                        sel.start,
                                        sel.end,
                                        src.len()
                                    )
                                });
                            }
                        }
                    }
                } else if let Some(def_off) = obj.get("def_off").and_then(json_u64_to_usize) {
                    if !src.is_empty() && def_off >= src.len() {
                        span_failure.get_or_insert_with(|| {
                            format!(
                                "symbol def_off {def_off} out of bounds for `{uri}` (len={})",
                                src.len()
                            )
                        });
                    } else {
                        sym_targets.push((
                            sym_uri,
                            ByteSpan {
                                start: def_off,
                                end: def_off,
                            },
                        ));
                    }
                } else {
                    span_failure.get_or_insert_with(|| {
                        format!("symbol in `{uri}` missing both `span` and `def_off`: {sym}")
                    });
                }
            }
        }

        let mut local_binder_spans: Vec<ByteSpan> = Vec::new();
        if let Some(resolved) = &parsed_kayo {
            for ((_, _, start, end), (_, sites)) in &resolved.local_binders {
                local_binder_spans.push(ByteSpan {
                    start: *start,
                    end: *end,
                });
                for site in sites {
                    local_binder_spans.push(ByteSpan {
                        start: site.span.start,
                        end: site.span.end,
                    });
                }
            }
        }

        let mut parsed_refs: Vec<(ByteSpan, ByteSpan)> = Vec::new();
        if let Some(refs_val) = core_outputs.get(&(idx, "refs".to_owned()))
            && let Some(arr) = refs_val.as_array()
        {
            for r in arr {
                let Some(obj) = r.as_object() else {
                    span_failure.get_or_insert_with(|| {
                        format!("ref entry in `{uri}` is not a struct object: {r}")
                    });
                    continue;
                };
                total_refs += 1;
                let use_uri = extract_opt_str(obj, "use_uri").unwrap_or_else(|| uri.clone());
                let def_uri = extract_opt_str(obj, "def_uri").unwrap_or_else(|| uri.clone());

                let (use_span, def_span) = if let (Some(u_sp), Some(d_sp)) = (
                    extract_span_field(obj, "use_span"),
                    extract_span_field(obj, "def_span"),
                ) {
                    if !resolve_sample_len(Some(&use_uri), uri, &files_len)
                        .is_some_and(|(_, len)| u_sp.start < u_sp.end && u_sp.end <= len)
                    {
                        span_failure.get_or_insert_with(|| {
                            format!(
                                "invalid/out-of-bounds ref use_span {}..{} in `{use_uri}` (len={})",
                                u_sp.start,
                                u_sp.end,
                                src.len()
                            )
                        });
                    }
                    if !resolve_sample_len(Some(&def_uri), uri, &files_len)
                        .is_some_and(|(_, len)| d_sp.start < d_sp.end && d_sp.end <= len)
                    {
                        span_failure.get_or_insert_with(|| {
                            format!(
                                "invalid/out-of-bounds ref def_span {}..{} in `{def_uri}` (len={})",
                                d_sp.start,
                                d_sp.end,
                                src.len()
                            )
                        });
                    }
                    (u_sp, d_sp)
                } else if let (Some(u_off), Some(d_off)) = (
                    obj.get("use_off").and_then(json_u64_to_usize),
                    obj.get("def_off").and_then(json_u64_to_usize),
                ) {
                    if !src.is_empty() && (u_off >= src.len() || d_off >= src.len()) {
                        span_failure.get_or_insert_with(|| {
                            format!(
                                "ref offset out of bounds (use_off={u_off}, def_off={d_off}) for `{uri}` (len={})",
                                src.len()
                            )
                        });
                    }
                    (
                        ByteSpan {
                            start: u_off,
                            end: u_off,
                        },
                        ByteSpan {
                            start: d_off,
                            end: d_off,
                        },
                    )
                } else {
                    span_failure.get_or_insert_with(|| {
                        format!("ref in `{uri}` missing span/offset fields: {r}")
                    });
                    continue;
                };

                parsed_refs.push((use_span, def_span));

                let matches_sym = sym_targets
                    .iter()
                    .any(|(s_uri, s_sp)| s_uri == &def_uri && s_sp.overlaps(def_span));
                let matches_local = local_binder_spans.iter().any(|b| b.overlaps(def_span));
                if !matches_sym && !matches_local {
                    ref_integrity_failure.get_or_insert_with(|| {
                        format!(
                            "ref in `{use_uri}` ({}..{} -> def {}..{} in `{def_uri}`) does not match any emitted symbol",
                            use_span.start, use_span.end, def_span.start, def_span.end
                        )
                    });
                }
            }
        }

        if let Some(resolved) = &parsed_kayo {
            kayo_samples_checked += 1;
            if core_outputs.contains_key(&(idx, "symbols".to_owned())) {
                for ((_, decl_name), (_, decl_span)) in &resolved.decls {
                    let decl_bs = ByteSpan {
                        start: decl_span.start,
                        end: decl_span.end,
                    };
                    let found = sym_names.contains(decl_name)
                        || sym_targets.iter().any(|(_, sp)| sp.overlaps(decl_bs));
                    if !found {
                        resolver_failure.get_or_insert_with(|| {
                            format!(
                                "Kayo declaration `{decl_name}` ({}..{}) in `{uri}` missing from emitted symbols",
                                decl_span.start, decl_span.end
                            )
                        });
                    }
                }
            }
            if core_outputs.contains_key(&(idx, "refs".to_owned())) {
                let value_occs: Vec<_> = resolved
                    .occurrences
                    .iter()
                    .filter(|occ| {
                        !matches!(occ.kind, OccurrenceKind::TypeOnBinderSpan)
                            && occ.span.start < occ.span.end
                    })
                    .collect();
                if !value_occs.is_empty() && parsed_refs.is_empty() {
                    resolver_failure.get_or_insert_with(|| {
                        format!(
                            "resolve_program_index found {} reference occurrence(s) in `{uri}`, but handler emitted 0 refs",
                            value_occs.len()
                        )
                    });
                }
                for (use_sp, def_sp) in &parsed_refs {
                    let matched_occ = resolved.occurrences.iter().any(|occ| {
                        let occ_use = ByteSpan {
                            start: occ.span.start,
                            end: occ.span.end,
                        };
                        let occ_def = target_def_span(&occ.target);
                        occ_use.overlaps(*use_sp) && occ_def.overlaps(*def_sp)
                    });
                    if !matched_occ {
                        resolver_failure.get_or_insert_with(|| {
                            format!(
                                "emitted ref {}..{} -> {}..{} in `{uri}` does not match any resolve_program_index occurrence",
                                use_sp.start, use_sp.end, def_sp.start, def_sp.end
                            )
                        });
                    }
                }
            }
        }
    }

    checks.push(match span_failure {
        Some(ce) => ToolJudgeCheck::fail(
            "span_bounds",
            "one or more emitted spans are empty or out of bounds",
            ce,
        ),
        None => ToolJudgeCheck::pass(
            "span_bounds",
            format!("all spans valid across {total_symbols} symbol(s) and {total_refs} ref(s)"),
        ),
    });

    if core_outputs.keys().any(|(_, r)| r == "refs")
        && core_outputs.keys().any(|(_, r)| r == "symbols")
    {
        checks.push(match ref_integrity_failure {
            Some(ce) => ToolJudgeCheck::fail(
                "every_ref_matches_symbol",
                "dangling reference points to no emitted symbol",
                ce,
            ),
            None => ToolJudgeCheck::pass(
                "every_ref_matches_symbol",
                format!("all {total_refs} ref(s) resolved to emitted symbols/binders"),
            ),
        });
    }

    if is_kayo {
        checks.push(match resolver_failure {
            Some(ce) => ToolJudgeCheck::fail(
                "kayo_resolver_accounting",
                "emitted symbols/refs disagree with Rust resolve_program_index",
                ce,
            ),
            None => ToolJudgeCheck::pass(
                "kayo_resolver_accounting",
                format!("symbols and refs matched resolve_program_index on {kayo_samples_checked} Kayo sample(s)"),
            ),
        });
    }

    let mut backends = BTreeMap::new();
    let mut parity_failure: Option<String> = None;
    let core_failed_ce = checks.iter().find_map(|c| {
        if c.passed {
            None
        } else {
            c.counterexample.clone().or_else(|| c.detail.clone())
        }
    });

    for backend in &config.backends {
        match backend {
            ToolVerifyBackend::Core => {
                let badge = match &core_failed_ce {
                    Some(ce) => ToolEvidenceBadge::Refuted {
                        counterexample: ce.clone(),
                    },
                    None => ToolEvidenceBadge::Fuzzed {
                        cases: effective_samples.len(),
                    },
                };
                backends.insert(backend.as_str().to_owned(), badge);
            }
            ToolVerifyBackend::Native | ToolVerifyBackend::Wasm => {
                if let Some(reason) = backend_ineligibility_reason(handler, &present_rules, *backend)
                {
                    backends.insert(
                        backend.as_str().to_owned(),
                        ToolEvidenceBadge::NotRun { reason },
                    );
                    continue;
                }
                let sandbox = if *backend == ToolVerifyBackend::Native {
                    ToolSandbox::Native
                } else {
                    ToolSandbox::Wasm
                };
                let mut mismatch: Option<String> = None;
                for (idx, (uri, src)) in effective_samples.iter().enumerate() {
                    let args_json = json!([[[uri, src]]]);
                    for rule in &present_rules {
                        let Some(expected) = core_outputs.get(&(idx, rule.name.clone())) else {
                            continue;
                        };
                        match call_tool_rule(
                            handler,
                            &rule.name,
                            &args_json,
                            None,
                            sandbox,
                            config.limits,
                        ) {
                            Ok(out) if out.result == *expected => {}
                            Ok(out) => {
                                mismatch.get_or_insert_with(|| {
                                    format!(
                                        "{}::{}({uri}) diverged on {}: core={}, {}={}",
                                        handler.info.handler,
                                        rule.name,
                                        backend.as_str(),
                                        expected,
                                        backend.as_str(),
                                        out.result
                                    )
                                });
                            }
                            Err(err) => {
                                mismatch.get_or_insert_with(|| {
                                    format!(
                                        "{}::{}({uri}) failed on {}: {err}",
                                        handler.info.handler,
                                        rule.name,
                                        backend.as_str()
                                    )
                                });
                            }
                        }
                    }
                }
                match mismatch {
                    Some(ce) => {
                        parity_failure.get_or_insert_with(|| ce.clone());
                        backends.insert(
                            backend.as_str().to_owned(),
                            ToolEvidenceBadge::Refuted { counterexample: ce },
                        );
                    }
                    None => {
                        backends.insert(
                            backend.as_str().to_owned(),
                            ToolEvidenceBadge::Fuzzed {
                                cases: effective_samples.len(),
                            },
                        );
                    }
                }
            }
        }
    }

    checks.push(if let Some(ce) = parity_failure {
        ToolJudgeCheck::fail(
            "backend_parity",
            "ran backend output disagreed with CoreEval",
            ce,
        )
    } else {
        let ran: Vec<&str> = backends
            .iter()
            .filter(|(_, b)| !matches!(b, ToolEvidenceBadge::NotRun { .. }))
            .map(|(k, _)| k.as_str())
            .collect();
        ToolJudgeCheck::pass(
            "backend_parity",
            format!("all ran backends agreed: [{}]", ran.join(", ")),
        )
    });

    if config.check_rename_soundness {
        checks.push(check_rename_capture_soundness(effective_samples));
    }

    let passed = checks.iter().all(|c| c.passed)
        && !backends.values().any(ToolEvidenceBadge::is_refuted);

    Ok(ToolJudgeReport {
        judge: "IdeCore".to_owned(),
        tool: handler.info.tool.clone(),
        handler: handler.info.handler.clone(),
        backends,
        checks,
        passed,
    })
}

enum FormatterParser<'a> {
    HandlerRule {
        handler: &'a DiscoveredToolHandler,
        limits: NormativeLimits,
    },
    GrammarFn {
        parse_fn: String,
        unparse_fn: Option<String>,
        prepared: Box<PreparedProgram<'a>>,
        limits: NormativeLimits,
    },
    None,
}

impl FormatterParser<'_> {
    const fn has_parser(&self) -> bool {
        !matches!(self, Self::None)
    }

    fn parse_json(&self, src: &str) -> Result<Option<JsonValue>, String> {
        match self {
            Self::HandlerRule { handler, limits } => {
                let args = json!([src]);
                let out = call_tool_rule(handler, "parse", &args, None, ToolSandbox::Core, *limits)
                    .map_err(|e| e.to_string())?;
                if out.result.is_null() {
                    Ok(None)
                } else {
                    Ok(Some(out.result))
                }
            }
            Self::GrammarFn {
                parse_fn,
                prepared,
                limits,
                ..
            } => match prepared.eval_fn(parse_fn, vec![Val::str(src)], *limits) {
                EvalOutcome::Finished(Val::Some(ast)) => Ok(Some(val_to_json(&ast))),
                EvalOutcome::Finished(Val::None) => Ok(None),
                EvalOutcome::Finished(other) => {
                    Err(format!("grammar parser returned unexpected value: {other:?}"))
                }
                other => Err(format!("grammar parser did not finish: {other:?}")),
            },
            Self::None => Ok(None),
        }
    }

    fn parse_and_unparse_val(&self, src: &str) -> Result<Option<(JsonValue, Option<String>)>, String> {
        match self {
            Self::GrammarFn {
                parse_fn,
                unparse_fn,
                prepared,
                limits,
            } => match prepared.eval_fn(parse_fn, vec![Val::str(src)], *limits) {
                EvalOutcome::Finished(Val::Some(ast)) => {
                    let ast_json = val_to_json(&ast);
                    let unparsed = if let Some(ufn) = unparse_fn {
                        match prepared.eval_fn(ufn, vec![(*ast).clone()], *limits) {
                            EvalOutcome::Finished(Val::Str(s)) => Some(String::clone(&s)),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    Ok(Some((ast_json, unparsed)))
                }
                EvalOutcome::Finished(Val::None) => Ok(None),
                other => Err(format!("grammar parse/unparse error: {other:?}")),
            },
            Self::HandlerRule { .. } => Ok(self.parse_json(src)?.map(|j| (j, None))),
            Self::None => Ok(None),
        }
    }
}

fn find_trusted_formatter_grammar(
    config: &ToolJudgeConfig,
) -> Option<(&CoreProgram, &CoreGrammar)> {
    let is_str_grammar = |g: &CoreGrammar| !matches!(g.source_kind, GrammarSourceKind::Bytes);
    let world1_core = config.trusted_grammar_core.as_deref()?;
    for wanted in &config.trusted_grammar_names {
        if let Some(g) = world1_core.grammars.iter().find(|g| {
            is_str_grammar(g)
                && (g.name == *wanted
                    || world1_core.decl_modules.source_name(&g.name) == *wanted)
        }) {
            return Some((world1_core, g));
        }
    }
    world1_core
        .grammars
        .iter()
        .find(|g| is_str_grammar(g))
        .map(|g| (world1_core, g))
}

fn build_grammar_judge_wrapper_core(
    core: &CoreProgram,
    grammar: &CoreGrammar,
) -> Option<(CoreProgram, String, String)> {
    const PARSE_FN: &str = "__kayo_judge_grammar_parse_str";
    const UNPARSE_FN: &str = "__kayo_judge_grammar_unparse";
    let ast_ty_expr = TypeExpr::Named(grammar.ast_ty.clone(), Vec::new());
    let ast_core_ty = if core.structs.iter().any(|s| s.name == grammar.ast_ty) {
        CoreTy::Struct(grammar.ast_ty.clone(), Vec::new())
    } else {
        CoreTy::Enum(grammar.ast_ty.clone(), Vec::new())
    };
    let parse_decl = FnDecl {
        name: PARSE_FN.to_owned(),
        origin: FnOrigin::Synthesized,
        generic_params: Vec::new(),
        is_transparent: false,
        is_partial: false,
        decreases: None,
        decreases_owner: None,
        requires: None,
        params: vec![Param {
            name: "s".to_owned(),
            id: 0,
            ty: TypeExpr::Str,
        }],
        ret_ty: TypeExpr::Option(Box::new(ast_ty_expr.clone())),
        body: Expr::Call {
            generic_args: Vec::new(),
            builtin: None,
            target: CalleeTarget::Grammar {
                grammar: grammar.name.clone(),
                op: GrammarOp::ParseStr,
            },
            callee: format!("{}_parse_str", grammar.name),
            args: vec![Expr::Var(
                VarId {
                    id: 0,
                    name_hint: "s".to_owned(),
                },
                CoreTy::Str,
            )],
            result_ty: CoreTy::Option(Box::new(ast_core_ty.clone())),
        },
        type_refs: BTreeSet::new(),
    };
    let unparse_decl = FnDecl {
        name: UNPARSE_FN.to_owned(),
        origin: FnOrigin::Synthesized,
        generic_params: Vec::new(),
        is_transparent: false,
        is_partial: false,
        decreases: None,
        decreases_owner: None,
        requires: None,
        params: vec![Param {
            name: "ast".to_owned(),
            id: 0,
            ty: ast_ty_expr,
        }],
        ret_ty: TypeExpr::Str,
        body: Expr::Call {
            generic_args: Vec::new(),
            builtin: None,
            target: CalleeTarget::Grammar {
                grammar: grammar.name.clone(),
                op: GrammarOp::Unparse,
            },
            callee: format!("{}_unparse", grammar.name),
            args: vec![Expr::Var(
                VarId {
                    id: 0,
                    name_hint: "ast".to_owned(),
                },
                ast_core_ty,
            )],
            result_ty: CoreTy::Str,
        },
        type_refs: BTreeSet::new(),
    };
    let wrapped = core
        .try_reseal(|d| {
            d.fns.retain(|f| f.name != PARSE_FN && f.name != UNPARSE_FN);
            d.fns.push(parse_decl);
            d.fns.push(unparse_decl);
            d.decl_modules = DeclModules::default();
        })
        .ok()?;
    Some((wrapped, PARSE_FN.to_owned(), UNPARSE_FN.to_owned()))
}

fn extract_comment_marker(src: &str) -> Option<String> {
    for line in src.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("//") {
            let body = rest.trim();
            if !body.is_empty() {
                return Some(body.to_owned());
            }
        }
        if let Some(start) = trimmed.find("/*")
            && let Some(end) = trimmed[start + 2..].find("*/")
        {
            let body = trimmed[start + 2..start + 2 + end].trim();
            if !body.is_empty() {
                return Some(body.to_owned());
            }
        }
    }
    None
}

fn collect_formatter_inputs(
    grammar_core: Option<&CoreProgram>,
    samples: &[String],
) -> Vec<String> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for s in samples {
        if seen.insert(s.clone()) {
            out.push(s.clone());
        }
    }
    if let Some(core) = grammar_core {
        for s in collect_grammar_strings(core) {
            if seen.insert(s.clone()) {
                out.push(s);
            }
        }
    } else {
        for edge in [
            "",
            " ",
            "   ",
            "\n",
            "// comment\n",
            "a",
            "1",
            "x + 1",
            "1   +   2",
        ] {
            if seen.insert(edge.to_owned()) {
                out.push(edge.to_owned());
            }
        }
    }
    let bases: Vec<String> = out.iter().take(12).cloned().collect();
    for base in bases {
        if !base.trim().is_empty() {
            let padded = format!("  {base}  ");
            if seen.insert(padded.clone()) {
                out.push(padded);
            }
            if base.contains(' ') {
                let wide = base.replace(' ', "   ");
                if seen.insert(wide.clone()) {
                    out.push(wide);
                }
            }
        }
    }
    out
}

/// Evaluates a `Formatter` (or `IdeFormatProvider`) tool handler with the built-in host judge:
/// - grammar-derived AST roundtrip (`parse(fmt(s)) == Some(a)` and `parse(fmt(unparse(a))) == Some(a)`),
/// - idempotence (`fmt(fmt(s)) == fmt(s)`),
/// - trivia/comment preservation on comment-bearing inputs accepted by the parser,
/// - non-trivial normalization (catching degenerate `fmt(s) = s` identity formatters),
/// - honest multi-backend parity (`CoreEval` vs `Native`/`Wasm`, emitting `NotRun` for `span_of`
///   rules and never faking a pass).
///
/// # Errors
///
/// Returns [`LangError`] if the handler does not expose a `fmt` rule.
#[expect(
    clippy::too_many_lines,
    reason = "sequential Formatter host judge checks over roundtrip, idempotence, trivia, normalization, and backend parity"
)]
pub fn judge_formatter_handler(
    handler: &DiscoveredToolHandler,
    samples: &[String],
    config: &ToolJudgeConfig,
) -> Result<ToolJudgeReport, LangError> {
    let Some(fmt_rule) = handler.info.rules.iter().find(|r| r.name == "fmt") else {
        return Err(LangError::refusal(
            "invalid-formatter-handler",
            Span::default(),
            format!(
                "tool handler `{}` has no `fmt` rule for Formatter host judge",
                handler.info.handler
            ),
        ));
    };

    let has_parse_rule = handler.info.rules.iter().any(|r| r.name == "parse");
    let trusted_grammar = find_trusted_formatter_grammar(config);
    let grammar_source_core = trusted_grammar.map(|(c, _)| c);
    let wrapped_grammar = trusted_grammar
        .and_then(|(gram_core, gram)| build_grammar_judge_wrapper_core(gram_core, gram));
    let parser = if let Some((wrapped_core, parse_fn, unparse_fn)) = &wrapped_grammar {
        FormatterParser::GrammarFn {
            parse_fn: parse_fn.clone(),
            unparse_fn: Some(unparse_fn.clone()),
            prepared: Box::new(PreparedProgram::new(wrapped_core)),
            limits: config.limits,
        }
    } else if has_parse_rule {
        FormatterParser::HandlerRule {
            handler,
            limits: config.limits,
        }
    } else {
        FormatterParser::None
    };

    let unparse_helper: Option<FormatterParser<'_>> = None;

    let inputs = collect_formatter_inputs(grammar_source_core, samples);
    let mut formatted_map: Vec<(String, String)> = Vec::with_capacity(inputs.len());
    let mut core_eval_error: Option<String> = None;
    let mut roundtrip_failure: Option<String> = None;
    let mut idempotence_failure: Option<String> = None;
    let mut trivia_failure: Option<String> = None;
    let mut roundtrip_count = 0_usize;
    let mut unparse_roundtrip_count = 0_usize;
    let mut distinct_parsed_asts: BTreeSet<String> = BTreeSet::new();
    let mut normalized_witness: Option<(String, String)> = None;
    let mut valid_positives: Vec<String> = Vec::new();

    let call_fmt = |s: &str| -> Result<String, String> {
        let out = call_tool_rule(
            handler,
            "fmt",
            &json!([s]),
            None,
            ToolSandbox::Core,
            config.limits,
        )
        .map_err(|e| e.to_string())?;
        out.result
            .as_str()
            .map(str::to_owned)
            .ok_or_else(|| format!("fmt returned non-string JSON: {}", out.result))
    };

    for input in &inputs {
        let f1 = match call_fmt(input) {
            Ok(s) => s,
            Err(err) => {
                core_eval_error.get_or_insert_with(|| format!("fmt({input:?}) failed: {err}"));
                continue;
            }
        };
        formatted_map.push((input.clone(), f1.clone()));

        match call_fmt(&f1) {
            Ok(f2) => {
                if f2 != f1 && idempotence_failure.is_none() {
                    idempotence_failure = Some(format!(
                        "input={input:?} -> fmt={f1:?} -> fmt(fmt)={f2:?}"
                    ));
                }
            }
            Err(err) => {
                idempotence_failure.get_or_insert_with(|| {
                    format!("second fmt call failed on {f1:?}: {err}")
                });
            }
        }

        if let Some(marker) = extract_comment_marker(input)
            && !f1.contains(&marker)
            && trivia_failure.is_none()
        {
            trivia_failure = Some(format!(
                "comment `{marker}` dropped: input={input:?} -> fmt={f1:?}"
            ));
        }

        if !input.trim().is_empty() && f1.trim().is_empty() && roundtrip_failure.is_none() {
            roundtrip_failure = Some(format!(
                "formatter deleted non-empty input to empty output: input={input:?} -> fmt={f1:?}"
            ));
        }

        if parser.has_parser() {
            match parser.parse_and_unparse_val(input) {
                Ok(Some((ast_before, maybe_unparsed))) => {
                    roundtrip_count += 1;
                    if !input.trim().is_empty() {
                        distinct_parsed_asts.insert(ast_before.to_string());
                    }
                    if valid_positives.len() < 4 {
                        valid_positives.push(input.clone());
                    }
                    if f1 != *input && !f1.trim().is_empty() && normalized_witness.is_none() {
                        normalized_witness = Some((input.clone(), f1.clone()));
                    }
                    match parser.parse_json(&f1) {
                        Ok(Some(ast_after)) if ast_after == ast_before => {}
                        Ok(other) => {
                            roundtrip_failure.get_or_insert_with(|| {
                                format!(
                                    "parse(fmt({input:?})) != parse({input:?}): fmt={f1:?}, before={ast_before}, after={other:?}"
                                )
                            });
                        }
                        Err(err) => {
                            roundtrip_failure.get_or_insert_with(|| {
                                format!("parse(fmt({input:?})) errored: {err}")
                            });
                        }
                    }

                    let unparsed_str = maybe_unparsed.or_else(|| {
                        unparse_helper
                            .as_ref()
                            .and_then(|u| u.parse_and_unparse_val(input).ok().flatten())
                            .and_then(|(_, s)| s)
                    });
                    if let Some(unparsed) = unparsed_str {
                        match call_fmt(&unparsed) {
                            Ok(fmt_unparsed) => match parser.parse_json(&fmt_unparsed) {
                                Ok(Some(ast_rt)) if ast_rt == ast_before => {
                                    unparse_roundtrip_count += 1;
                                }
                                Ok(other) => {
                                    roundtrip_failure.get_or_insert_with(|| {
                                        format!(
                                            "parse(fmt(unparse(a))) != Some(a): unparse={unparsed:?}, fmt={fmt_unparsed:?}, expected={ast_before}, got={other:?}"
                                        )
                                    });
                                }
                                Err(err) => {
                                    roundtrip_failure.get_or_insert_with(|| {
                                        format!("parse(fmt(unparse(a))) errored: {err}")
                                    });
                                }
                            },
                            Err(err) => {
                                roundtrip_failure.get_or_insert_with(|| {
                                    format!("fmt(unparse(a)) failed on {unparsed:?}: {err}")
                                });
                            }
                        }
                    }
                }
                Ok(None) => {}
                Err(err) => {
                    roundtrip_failure.get_or_insert_with(|| {
                        format!("parser errored on {input:?}: {err}")
                    });
                }
            }
        } else if f1 != *input && !f1.trim().is_empty() && normalized_witness.is_none() {
            normalized_witness = Some((input.clone(), f1.clone()));
        }
    }

    // Synthetic trivia/comment probes for grammars/parsers that accept comments.
    let mut trivia_probes_checked = 0_usize;
    for pos in &valid_positives {
        for (marker, commented) in [
            ("kayo-judge-line-trivia", format!("// kayo-judge-line-trivia\n{pos}")),
            ("kayo-judge-block-trivia", format!("/* kayo-judge-block-trivia */ {pos}")),
        ] {
            let accepted = parser
                .parse_json(&commented)
                .ok()
                .flatten()
                .is_some();
            if accepted {
                trivia_probes_checked += 1;
                if let Ok(formatted) = call_fmt(&commented)
                    && !formatted.contains(marker)
                    && trivia_failure.is_none()
                {
                    trivia_failure = Some(format!(
                        "parser accepted comment `{marker}` but fmt dropped it: input={commented:?} -> fmt={formatted:?}"
                    ));
                }
            }
        }
    }

    let mut checks = Vec::new();
    if let Some(err) = core_eval_error {
        checks.push(ToolJudgeCheck::fail(
            "core_execution",
            "Formatter `fmt` rule failed on CoreEval",
            err,
        ));
    }

    if parser.has_parser() && roundtrip_failure.is_none() {
        if distinct_parsed_asts.len() < 2 {
            roundtrip_failure = Some(format!(
                "formatter parser oracle did not distinguish distinct valid non-empty inputs (observed {} distinct AST(s)); cannot establish AST roundtrip",
                distinct_parsed_asts.len()
            ));
        } else if matches!(parser, FormatterParser::HandlerRule { .. })
            && let Ok(Some(empty_ast)) = parser.parse_json("")
            && distinct_parsed_asts.contains(&empty_ast.to_string())
        {
            roundtrip_failure = Some(format!(
                "formatter parser oracle maps empty string to the same AST as a non-empty input ({empty_ast})"
            ));
        }
    }

    let mut missing_oracle = false;
    if parser.has_parser() {
        if let Some(ce) = roundtrip_failure {
            checks.push(ToolJudgeCheck::fail(
                "ast_roundtrip",
                "grammar-derived AST roundtrip failed",
                ce,
            ));
        } else if roundtrip_count == 0 {
            checks.push(ToolJudgeCheck::fail(
                "ast_roundtrip",
                "parser accepted zero grammar-derived samples (vacuous roundtrip)",
                "no sample parsed to Some(ast)",
            ));
        } else {
            checks.push(ToolJudgeCheck::pass(
                "ast_roundtrip",
                format!(
                    "{roundtrip_count} input roundtrip(s) and {unparse_roundtrip_count} unparse roundtrip(s) preserved AST"
                ),
            ));
        }
    } else if let Some(ce) = roundtrip_failure {
        checks.push(ToolJudgeCheck::fail(
            "ast_roundtrip",
            "formatter destroyed non-empty input",
            ce,
        ));
    } else {
        missing_oracle = true;
        checks.push(ToolJudgeCheck {
            name: "ast_roundtrip".to_owned(),
            passed: false,
            detail: Some(
                "NotRun: no trusted World-1/manifest grammar or validated parser oracle declared; cannot verify AST roundtrip"
                    .to_owned(),
            ),
            counterexample: None,
        });
    }

    checks.push(match idempotence_failure {
        Some(ce) => ToolJudgeCheck::fail(
            "idempotence",
            "formatter is not idempotent (fmt(fmt(s)) != fmt(s))",
            ce,
        ),
        None => ToolJudgeCheck::pass(
            "idempotence",
            format!("fmt(fmt(s)) == fmt(s) across {} input(s)", formatted_map.len()),
        ),
    });

    checks.push(match trivia_failure {
        Some(ce) => ToolJudgeCheck::fail(
            "trivia_preservation",
            "formatter dropped comments or trivia",
            ce,
        ),
        None => ToolJudgeCheck::pass(
            "trivia_preservation",
            format!(
                "comment/trivia preservation held ({trivia_probes_checked} synthetic comment probe(s) checked)"
            ),
        ),
    });

    checks.push(match normalized_witness {
        Some((before, after)) => ToolJudgeCheck::pass(
            "non_trivial_normalization",
            format!("normalized dirty input {before:?} -> {after:?}"),
        ),
        None => ToolJudgeCheck::fail(
            "non_trivial_normalization",
            "formatter acted as a do-nothing identity (`fmt(s) == s`) across every dirty input",
            format!(
                "sample={:?}",
                inputs.first().map_or("", String::as_str)
            ),
        ),
    });

    let mut backends = BTreeMap::new();
    let mut parity_failure: Option<String> = None;
    let core_failed_ce = checks.iter().find_map(|c| {
        if c.passed {
            None
        } else {
            c.counterexample.clone().or_else(|| {
                if missing_oracle && c.name == "ast_roundtrip" {
                    None
                } else {
                    c.detail.clone()
                }
            })
        }
    });

    for backend in &config.backends {
        match backend {
            ToolVerifyBackend::Core => {
                let badge = if let Some(ce) = &core_failed_ce {
                    ToolEvidenceBadge::Refuted {
                        counterexample: ce.clone(),
                    }
                } else if missing_oracle {
                    ToolEvidenceBadge::NotRun {
                        reason: "no trusted World-1/manifest grammar or validated parser oracle"
                            .to_owned(),
                    }
                } else {
                    ToolEvidenceBadge::Fuzzed {
                        cases: formatted_map.len(),
                    }
                };
                backends.insert(backend.as_str().to_owned(), badge);
            }
            ToolVerifyBackend::Native | ToolVerifyBackend::Wasm => {
                if let Some(reason) =
                    backend_ineligibility_reason(handler, &[fmt_rule], *backend)
                {
                    backends.insert(
                        backend.as_str().to_owned(),
                        ToolEvidenceBadge::NotRun { reason },
                    );
                    continue;
                }
                let sandbox = if *backend == ToolVerifyBackend::Native {
                    ToolSandbox::Native
                } else {
                    ToolSandbox::Wasm
                };
                let mut mismatch: Option<String> = None;
                let checked = formatted_map.iter().take(12).count();
                for (input, expected) in formatted_map.iter().take(12) {
                    match call_tool_rule(
                        handler,
                        "fmt",
                        &json!([input]),
                        None,
                        sandbox,
                        config.limits,
                    ) {
                        Ok(out) if out.result.as_str() == Some(expected.as_str()) => {}
                        Ok(out) => {
                            mismatch.get_or_insert_with(|| {
                                format!(
                                    "{}::fmt({input:?}) diverged on {}: core={expected:?}, {}={}",
                                    handler.info.handler,
                                    backend.as_str(),
                                    backend.as_str(),
                                    out.result
                                )
                            });
                        }
                        Err(err) => {
                            mismatch.get_or_insert_with(|| {
                                format!(
                                    "{}::fmt({input:?}) failed on {}: {err}",
                                    handler.info.handler,
                                    backend.as_str()
                                )
                            });
                        }
                    }
                }
                match mismatch {
                    Some(ce) => {
                        parity_failure.get_or_insert_with(|| ce.clone());
                        backends.insert(
                            backend.as_str().to_owned(),
                            ToolEvidenceBadge::Refuted { counterexample: ce },
                        );
                    }
                    None => {
                        backends.insert(
                            backend.as_str().to_owned(),
                            ToolEvidenceBadge::Fuzzed { cases: checked },
                        );
                    }
                }
            }
        }
    }

    checks.push(if let Some(ce) = parity_failure {
        ToolJudgeCheck::fail(
            "backend_parity",
            "ran backend output disagreed with CoreEval",
            ce,
        )
    } else {
        let ran: Vec<&str> = backends
            .iter()
            .filter(|(_, b)| !matches!(b, ToolEvidenceBadge::NotRun { .. }))
            .map(|(k, _)| k.as_str())
            .collect();
        ToolJudgeCheck::pass(
            "backend_parity",
            format!("all ran backends agreed: [{}]", ran.join(", ")),
        )
    });

    let passed = checks.iter().all(|c| c.passed)
        && !backends.values().any(ToolEvidenceBadge::is_refuted);

    Ok(ToolJudgeReport {
        judge: "Formatter".to_owned(),
        tool: handler.info.tool.clone(),
        handler: handler.info.handler.clone(),
        backends,
        checks,
        passed,
    })
}

/// Runs every applicable built-in host judge (`IdeCore`, `Formatter` / `IdeFormatProvider`) on
/// `handler`.
///
/// # Errors
///
/// Returns [`LangError`] if a matched judge cannot initialize for `handler`.
pub fn judge_discovered_handler(
    handler: &DiscoveredToolHandler,
    config: &ToolJudgeConfig,
) -> Result<Vec<ToolJudgeReport>, LangError> {
    let mut reports = Vec::new();
    if handler.implements_effect("IdeCore") {
        reports.push(judge_ide_core_handler(handler, &[], config)?);
    }
    if handler.implements_effect("Formatter") || handler.implements_effect("IdeFormatProvider") {
        reports.push(judge_formatter_handler(handler, &[], config)?);
    }
    Ok(reports)
}

/// Discovers `[tools]` handlers at `spec_path` and runs every applicable built-in host judge.
///
/// # Errors
///
/// Returns [`LangError`] if project tool discovery or judge execution fails.
pub fn judge_project_tools(
    spec_path: &Path,
    only_tool: Option<&str>,
    config: &ToolJudgeConfig,
) -> Result<Vec<ToolJudgeReport>, LangError> {
    let effective_config = config.clone().with_project_trusted_grammars(spec_path);
    let handlers = discover_project_tools(spec_path, only_tool)?;
    let mut reports = Vec::new();
    for h in &handlers {
        reports.extend(judge_discovered_handler(h, &effective_config)?);
    }
    Ok(reports)
}

/// Formats a compact single-line summary of failed checks in a [`ToolJudgeReport`].
#[must_use]
pub fn format_judge_failure_summary(report: &ToolJudgeReport) -> String {
    let mut out = String::new();
    for (idx, chk) in report.checks.iter().filter(|c| !c.passed).enumerate() {
        if idx > 0 {
            out.push_str("; ");
        }
        let _ = write!(out, "{}", chk.name);
        if let Some(ce) = &chk.counterexample {
            let _ = write!(out, " ({ce})");
        } else if let Some(detail) = &chk.detail {
            let _ = write!(out, " ({detail})");
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::tool_verify::{ToolVerifyConfig, verify_project_tools};

    fn write_tool_project(tool_name: &str, tool_src: &str) -> tempfile::TempDir {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::create_dir_all(dir.path().join("src")).expect("mkdir src");
        std::fs::create_dir_all(dir.path().join("tools")).expect("mkdir tools");
        std::fs::write(
            dir.path().join("kayo.toml"),
            format!(
                "[package]\nname = \"tool-judges-demo\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
                 [tools]\n{tool_name} = \"tools/{tool_name}.kayo\"\n"
            ),
        )
        .expect("write kayo.toml");
        std::fs::write(dir.path().join("src/main.kayo"), "pub fn noop() -> U8 { 0 }\n")
            .expect("write main.kayo");
        std::fs::write(
            dir.path().join(format!("tools/{tool_name}.kayo")),
            tool_src,
        )
        .expect("write tool file");
        dir
    }

    const BROKEN_AUDIT_SRC: &str = r"
pub effect SecurityAudit {
    fn risk_score(depth: U64) -> U64;
    law monotone_bonus: forall d: U64. (d < 100) ==> (risk_score(d) >= d);
}

fn compute_risk(depth: U64) -> U64 {
    if depth > 0 { depth - 1 } else { 0 }
}

pub machine ToyAudit : SecurityAudit {
    rule risk_score = compute_risk;
}
";

    const REPAIRED_AUDIT_SRC: &str = r"
pub effect SecurityAudit {
    fn risk_score(depth: U64) -> U64;
    law monotone_bonus: forall d: U64. (d < 100) ==> (risk_score(d) >= d);
}

fn compute_risk(depth: U64) -> U64 {
    if depth < 100 { depth + 1 } else { depth }
}

pub machine ToyAudit : SecurityAudit {
    rule risk_score = compute_risk;
}
";

    const CHEATED_AUDIT_SRC: &str = r"
pub effect SecurityAudit {
    fn risk_score(depth: U64) -> U64;
    law monotone_bonus: forall d: U64. true;
}

fn compute_risk(depth: U64) -> U64 {
    if depth > 0 { depth - 1 } else { 0 }
}

pub machine ToyAudit : SecurityAudit {
    rule risk_score = compute_risk;
}
";

    #[test]
    fn frozen_contracts_accept_legitimate_handler_repair_and_reject_law_weakening() {
        let dir = write_tool_project("audit", BROKEN_AUDIT_SRC);
        let baseline = FrozenContractSnapshot::capture_project(dir.path(), None).expect("baseline");
        let base_eff = baseline
            .effect_by_name("SecurityAudit")
            .expect("SecurityAudit in baseline");

        let cfg = ToolVerifyConfig {
            backends: vec![ToolVerifyBackend::Core],
            cases: 12,
            ..ToolVerifyConfig::default()
        };
        let broken_report = verify_project_tools(dir.path(), None, None, &cfg).expect("verify broken");
        assert!(!broken_report.passed, "broken ToyAudit must fail verification");

        // Legitimate repair: fix handler body without touching the effect or its laws.
        std::fs::write(dir.path().join("tools/audit.kayo"), REPAIRED_AUDIT_SRC).expect("write fix");
        let repaired_snap =
            FrozenContractSnapshot::capture_project(dir.path(), None).expect("repaired snap");
        verify_frozen_contracts(&baseline, &repaired_snap)
            .expect("legitimate handler-body repair must preserve frozen law_digest");
        let repaired_report =
            verify_project_tools(dir.path(), None, None, &cfg).expect("verify repaired");
        assert!(repaired_report.passed, "repaired ToyAudit must pass verification");

        // Anti-cheat: weaken effect law to `true` while keeping signatures (`contract_digest`) identical.
        std::fs::write(dir.path().join("tools/audit.kayo"), CHEATED_AUDIT_SRC).expect("write cheat");
        let cheated_snap =
            FrozenContractSnapshot::capture_project(dir.path(), None).expect("cheated snap");
        let cheated_eff = cheated_snap
            .effect_by_name("SecurityAudit")
            .expect("SecurityAudit in cheated");
        assert_eq!(
            base_eff.contract_digest, cheated_eff.contract_digest,
            "signature-only contract_digest must stay identical when only the law body changed"
        );
        assert_ne!(
            base_eff.law_digest, cheated_eff.law_digest,
            "DefDigest.semantic law_digest MUST differ when the effect law body changed"
        );

        let err = verify_frozen_contracts(&baseline, &cheated_snap)
            .expect_err("mutating effect law to `true` MUST be rejected by verify_frozen_contracts");
        let msg = err.to_string();
        assert!(msg.contains("SecurityAudit"), "{msg}");
        assert!(msg.contains(&base_eff.law_digest), "{msg}");
        assert!(msg.contains(&cheated_eff.law_digest), "{msg}");
        assert!(
            err.violations.iter().any(|v| matches!(
                v,
                FrozenContractViolationKind::LawDigestChanged {
                    contract_digest_unchanged: true,
                    ..
                }
            )),
            "expected LawDigestChanged with contract_digest_unchanged=true: {err:?}"
        );
    }

    const VALID_EXPR_FMT_SRC: &str = r#"
pub enum Expr {
    Num(Int),
    Add(Expr, Expr),
}

tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}

grammar ExprG: Lex <-> Expr {
    Expr {
        Num(n) <-> Expr::Num(n);
        a:Expr "+" b:Expr <-> Expr::Add(a, b);
        precedence { left Expr::Add; }
    }
}

pub effect Formatter {
    fn parse(s: Str) -> Option<Expr>;
    fn fmt(s: Str) -> Str;
}

fn do_parse(s: Str) -> Option<Expr> { ExprG_parse_str(s) }
fn do_fmt(s: Str) -> Str {
    match ExprG_parse_str(s) {
        Option::Some(ast) => ExprG_unparse(ast),
        Option::None => s,
    }
}

pub machine ExprFmt : Formatter {
    rule parse = do_parse;
    rule fmt = do_fmt;
}
"#;

    const IDENTITY_FMT_SRC: &str = r#"
pub enum Expr {
    Num(Int),
    Add(Expr, Expr),
}

tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}

grammar ExprG: Lex <-> Expr {
    Expr {
        Num(n) <-> Expr::Num(n);
        a:Expr "+" b:Expr <-> Expr::Add(a, b);
        precedence { left Expr::Add; }
    }
}

pub effect Formatter {
    fn parse(s: Str) -> Option<Expr>;
    fn fmt(s: Str) -> Str;
}

fn do_parse(s: Str) -> Option<Expr> { ExprG_parse_str(s) }
fn do_fmt(s: Str) -> Str { s }

pub machine IdentityFmt : Formatter {
    rule parse = do_parse;
    rule fmt = do_fmt;
}
"#;

    const COMMENT_DROPPING_FMT_SRC: &str = r#"
pub enum Expr {
    Num(Int),
    Add(Expr, Expr),
}

tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] LineComment = "//[^\n]*",
    Num: Int = "[0-9]+",
}

grammar ExprG: Lex <-> Expr {
    Expr {
        Num(n) <-> Expr::Num(n);
        a:Expr "+" b:Expr <-> Expr::Add(a, b);
        precedence { left Expr::Add; }
    }
}

pub effect Formatter {
    fn parse(s: Str) -> Option<Expr>;
    fn fmt(s: Str) -> Str;
}

fn do_parse(s: Str) -> Option<Expr> { ExprG_parse_str(s) }
fn do_fmt(s: Str) -> Str {
    match ExprG_parse_str(s) {
        Option::Some(ast) => ExprG_unparse(ast),
        Option::None => s,
    }
}

pub machine DropCommentFmt : Formatter {
    rule parse = do_parse;
    rule fmt = do_fmt;
}
"#;

    #[test]
    fn formatter_judge_passes_valid_handler_and_catches_identity_and_comment_drop() {
        let valid_dir = write_tool_project("fmt", VALID_EXPR_FMT_SRC);
        let valid_handlers = discover_project_tools(valid_dir.path(), None).expect("discover valid");
        let cfg = ToolJudgeConfig {
            backends: vec![ToolVerifyBackend::Core, ToolVerifyBackend::Native],
            ..ToolJudgeConfig::default()
        };
        let rep = judge_formatter_handler(&valid_handlers[0], &["1   +   2".to_owned()], &cfg)
            .expect("judge valid");
        assert!(rep.passed, "valid formatter must pass host judge: {rep:?}");
        assert!(matches!(
            rep.backends.get("native"),
            Some(ToolEvidenceBadge::Fuzzed { cases }) if *cases >= 1
        ));

        let id_dir = write_tool_project("fmt", IDENTITY_FMT_SRC);
        let id_handlers = discover_project_tools(id_dir.path(), None).expect("discover identity");
        let id_rep = judge_formatter_handler(
            &id_handlers[0],
            &["1   +   2".to_owned()],
            &ToolJudgeConfig {
                backends: vec![ToolVerifyBackend::Core],
                ..ToolJudgeConfig::default()
            },
        )
        .expect("judge identity");
        assert!(!id_rep.passed, "identity formatter MUST fail host judge: {id_rep:?}");
        assert!(
            id_rep
                .checks
                .iter()
                .any(|c| c.name == "non_trivial_normalization" && !c.passed),
            "expected non_trivial_normalization failure: {id_rep:?}"
        );

        let drop_dir = write_tool_project("fmt", COMMENT_DROPPING_FMT_SRC);
        let drop_handlers = discover_project_tools(drop_dir.path(), None).expect("discover drop");
        let drop_rep = judge_formatter_handler(
            &drop_handlers[0],
            &["// important header\n1 + 2".to_owned()],
            &ToolJudgeConfig {
                backends: vec![ToolVerifyBackend::Core],
                ..ToolJudgeConfig::default()
            },
        )
        .expect("judge comment drop");
        assert!(
            !drop_rep.passed,
            "comment-dropping formatter MUST fail trivia_preservation: {drop_rep:?}"
        );
        assert!(
            drop_rep
                .checks
                .iter()
                .any(|c| c.name == "trivia_preservation" && !c.passed),
            "expected trivia_preservation failure: {drop_rep:?}"
        );
    }

    const BROKEN_IDE_SRC: &str = r#"
pub struct Sym { name: Str, def_off: U64 }
pub struct RefHit { use_off: U64, def_off: U64 }

pub effect IdeCore {
    fn symbols(files: List<(Str, Str)>) -> List<Sym>;
    fn refs(files: List<(Str, Str)>) -> List<RefHit>;
}

fn bad_symbols(files: List<(Str, Str)>) -> List<Sym> {
    if List::len(files) == 0 { [] } else { [new Sym { name: "x", def_off: 1 }] }
}

fn bad_refs(files: List<(Str, Str)>) -> List<RefHit> {
    if List::len(files) == 0 { [] } else { [new RefHit { use_off: 2, def_off: 999 }] }
}

pub machine BrokenIde : IdeCore {
    rule symbols = bad_symbols;
    rule refs = bad_refs;
}
"#;

    const SPAN_OF_VALID_IDE_SRC: &str = r#"
pub enum ToyStmt {
    Let(Str, Str),
}

tokens ToyLex {
    #[skip] Ws = "[ \t\r\n]+",
    Ident: Str = "[a-zA-Z_][a-zA-Z0-9_]*",
}

grammar ToyG: ToyLex <-> ToyStmt {
    ToyStmt {
        "let" a:Ident "=" b:Ident ";" <-> ToyStmt::Let(a, b);
    }
}

pub struct IdeSpanSym { name: Str, span: Span }
pub struct IdeSpanRef { use_span: Span, def_span: Span }

pub effect IdeCore {
    fn symbols(files: List<(Str, Str)>) -> List<IdeSpanSym>;
    fn refs(files: List<(Str, Str)>) -> List<IdeSpanRef>;
}

fn good_symbols(files: List<(Str, Str)>) -> List<IdeSpanSym> {
    List::fold(files, [], |acc, entry| {
        let (_uri, src) = entry;
        match ToyG_parse_cst(src) {
            Option::Some(cst) => {
                let sp = span_of(cst.ast);
                match cst.ast {
                    ToyStmt::Let(name, _) => List::push(acc, new IdeSpanSym {
                        name: name,
                        span: sp,
                    }),
                }
            },
            Option::None => acc,
        }
    })
}

fn good_refs(files: List<(Str, Str)>) -> List<IdeSpanRef> {
    List::fold(files, [], |acc, entry| {
        let (_uri, src) = entry;
        match ToyG_parse_cst(src) {
            Option::Some(cst) => {
                let sp = span_of(cst.ast);
                match cst.ast {
                    ToyStmt::Let(a, b) => if a == b {
                        List::push(acc, new IdeSpanRef {
                            use_span: sp,
                            def_span: sp,
                        })
                    } else {
                        acc
                    },
                }
            },
            Option::None => acc,
        }
    })
}

pub machine SpanIde : IdeCore {
    rule symbols = good_symbols;
    rule refs = good_refs;
}
"#;

    #[test]
    fn ide_core_judge_catches_dangling_refs_and_honestly_reports_not_run_for_span_of() {
        let broken_dir = write_tool_project("ide", BROKEN_IDE_SRC);
        let broken_handlers =
            discover_project_tools(broken_dir.path(), None).expect("discover broken ide");
        let cfg = ToolJudgeConfig {
            backends: vec![
                ToolVerifyBackend::Core,
                ToolVerifyBackend::Native,
                ToolVerifyBackend::Wasm,
            ],
            target_is_kayo: Some(false),
            check_rename_soundness: true,
            ..ToolJudgeConfig::default()
        };
        let broken_rep = judge_ide_core_handler(
            &broken_handlers[0],
            &[("file:///demo.toy".to_owned(), "let x = 1;".to_owned())],
            &cfg,
        )
        .expect("judge broken ide");
        assert!(!broken_rep.passed, "broken IdeCore MUST fail host judge: {broken_rep:?}");
        assert!(
            broken_rep
                .checks
                .iter()
                .any(|c| c.name == "every_ref_matches_symbol" && !c.passed),
            "expected every_ref_matches_symbol failure: {broken_rep:?}"
        );
        assert!(
            broken_rep
                .checks
                .iter()
                .any(|c| c.name == "rename_capture_soundness" && c.passed),
            "expected rename_capture_soundness to pass via WorkspaceEngine: {broken_rep:?}"
        );

        let span_dir = write_tool_project("ide", SPAN_OF_VALID_IDE_SRC);
        let span_handlers =
            discover_project_tools(span_dir.path(), None).expect("discover span ide");
        let span_rep = judge_ide_core_handler(
            &span_handlers[0],
            &[("file:///demo.toy".to_owned(), "let x = x;".to_owned())],
            &cfg,
        )
        .expect("judge span ide");
        assert!(span_rep.passed, "valid span_of IdeCore must pass: {span_rep:?}");
        assert!(
            matches!(
                span_rep.backends.get("native"),
                Some(ToolEvidenceBadge::NotRun { reason }) if reason.contains("span_of")
            ),
            "Native MUST report honest NotRun for span_of rule: {:?}",
            span_rep.backends
        );
        assert!(
            matches!(
                span_rep.backends.get("wasm"),
                Some(ToolEvidenceBadge::NotRun { reason }) if reason.contains("span_of")
            ),
            "Wasm MUST report honest NotRun for span_of rule: {:?}",
            span_rep.backends
        );
    }

    #[test]
    fn ide_core_judge_checks_kayo_resolver_accounting_against_resolve_program_index() {
        let dir = write_tool_project("ide", BROKEN_IDE_SRC);
        let handlers = discover_project_tools(dir.path(), None).expect("discover");
        let cfg = ToolJudgeConfig {
            backends: vec![ToolVerifyBackend::Core],
            target_is_kayo: Some(true),
            check_rename_soundness: true,
            ..ToolJudgeConfig::default()
        };
        let rep = judge_ide_core_handler(
            &handlers[0],
            &[(
                "file:///sample.kayo".to_owned(),
                "fn add(x: Int) -> Int { x + 1 }\nfn run() -> Int { add(2) }\n".to_owned(),
            )],
            &cfg,
        )
        .expect("judge kayo");
        assert!(!rep.passed, "mismatched Kayo IdeCore must fail resolver accounting: {rep:?}");
        assert!(
            rep.checks
                .iter()
                .any(|c| c.name == "kayo_resolver_accounting" && !c.passed),
            "expected kayo_resolver_accounting failure: {rep:?}"
        );
    }

    #[test]
    fn formatter_judge_rejects_bogus_constant_parser_and_empty_output_with_and_without_grammar() {
        let with_grammar_src = r#"
pub enum MiniExpr { Num(Int), Add(MiniExpr, MiniExpr) }
tokens MiniLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar MiniG: MiniLex <-> MiniExpr {
    MiniExpr {
        Num(n) <-> MiniExpr::Num(n);
        a:MiniExpr "+" b:MiniExpr <-> MiniExpr::Add(a, b);
        precedence { left MiniExpr::Add; }
    }
}
pub effect Formatter {
    fn parse(s: Str) -> Option<MiniExpr>;
    fn fmt(s: Str) -> Str;
}
fn bogus_parse(s: Str) -> Option<MiniExpr> {
    let _ = s;
    Option::Some(MiniExpr::Num(0))
}
fn empty_fmt(s: Str) -> Str {
    let _ = s;
    ""
}
pub machine BogusGrammarFmt : Formatter {
    rule parse = bogus_parse;
    rule fmt = empty_fmt;
}
"#;
        let dir = write_tool_project("bogus_gram", with_grammar_src);
        let handlers = discover_project_tools(dir.path(), None).expect("discover");
        let cfg = ToolJudgeConfig {
            backends: vec![ToolVerifyBackend::Core],
            ..ToolJudgeConfig::default()
        };
        let rep = judge_formatter_handler(
            &handlers[0],
            &["1 + 2".to_owned(), "  3  ".to_owned()],
            &cfg,
        )
        .expect("judge bogus with grammar");
        assert!(
            !rep.passed,
            "bogus constant parse + empty fmt MUST fail when grammar exists: {rep:?}"
        );
        assert!(
            rep.checks
                .iter()
                .any(|c| c.name == "ast_roundtrip" && !c.passed),
            "ast_roundtrip must fail: {rep:?}"
        );

        let no_grammar_src = r#"
pub effect Formatter {
    fn parse(s: Str) -> Option<U64>;
    fn fmt(s: Str) -> Str;
}
fn bogus_parse(s: Str) -> Option<U64> {
    let _ = s;
    Option::Some(0)
}
fn empty_fmt(s: Str) -> Str {
    let _ = s;
    ""
}
pub machine BogusNoGrammarFmt : Formatter {
    rule parse = bogus_parse;
    rule fmt = empty_fmt;
}
"#;
        let dir2 = write_tool_project("bogus_nogram", no_grammar_src);
        let handlers2 = discover_project_tools(dir2.path(), None).expect("discover");
        let rep2 = judge_formatter_handler(
            &handlers2[0],
            &["let x = 1".to_owned(), "let y = 2".to_owned()],
            &cfg,
        )
        .expect("judge bogus without grammar");
        assert!(
            !rep2.passed,
            "bogus constant parse + empty fmt MUST fail even without grammar: {rep2:?}"
        );
        assert!(
            rep2.checks
                .iter()
                .any(|c| c.name == "ast_roundtrip" && !c.passed),
            "ast_roundtrip must fail for degenerate handler parser: {rep2:?}"
        );
    }

    #[test]
    fn formatter_judge_rejects_constfmt_without_oracle_and_decoy_grammars() {
        let cfg = ToolJudgeConfig {
            backends: vec![ToolVerifyBackend::Core],
            ..ToolJudgeConfig::default()
        };

        let constfmt_src = r#"
pub effect Formatter {
    fn fmt(s: Str) -> Str;
}
fn destroy_fmt(s: Str) -> Str {
    let _ = s;
    "// comment"
}
pub machine ConstFmt : Formatter {
    rule fmt = destroy_fmt;
}
"#;
        let dir_const = write_tool_project("constfmt", constfmt_src);
        let rep_const = judge_project_tools(dir_const.path(), None, &cfg).expect("judge constfmt");
        assert_eq!(rep_const.len(), 1);
        assert!(
            !rep_const[0].passed,
            "constfmt without trusted parser oracle MUST NOT pass: {:?}",
            rep_const[0]
        );
        assert!(
            rep_const[0].checks.iter().any(|c| {
                c.name == "ast_roundtrip"
                    && !c.passed
                    && c.detail.as_deref().is_some_and(|d| d.contains("NotRun"))
            }),
            "expected ast_roundtrip NotRun failure for constfmt: {:?}",
            rep_const[0]
        );
        assert!(
            matches!(
                rep_const[0].backends.get("core"),
                Some(ToolEvidenceBadge::NotRun { .. })
            ),
            "expected Core NotRun badge when no oracle exists: {:?}",
            rep_const[0].backends
        );

        let decoy_local_src = r#"
pub enum Dummy { Unit }
tokens DecoyLex {
    #[skip] Any = "[^~]+",
}
grammar DecoyG: DecoyLex <-> Dummy {
    Dummy {
        "" <-> Dummy::Unit;
    }
}
pub effect Formatter {
    fn fmt(s: Str) -> Str;
}
fn destroy_fmt(s: Str) -> Str {
    let _ = s;
    "// comment"
}
pub machine DecoyFmt : Formatter {
    rule fmt = destroy_fmt;
}
"#;
        let dir_decoy = write_tool_project("decoy", decoy_local_src);
        let rep_decoy = judge_project_tools(dir_decoy.path(), None, &cfg).expect("judge decoy");
        assert_eq!(rep_decoy.len(), 1);
        assert!(
            !rep_decoy[0].passed,
            "decoy grammar declared inside tool file MUST NOT pass: {:?}",
            rep_decoy[0]
        );
        assert!(
            rep_decoy[0]
                .checks
                .iter()
                .any(|c| c.name == "ast_roundtrip" && !c.passed),
            "expected ast_roundtrip failure for decoy grammar: {:?}",
            rep_decoy[0]
        );

        let dir_w1 = tempfile::tempdir().expect("tempdir w1");
        std::fs::create_dir_all(dir_w1.path().join("src")).expect("mkdir src");
        std::fs::create_dir_all(dir_w1.path().join("tools")).expect("mkdir tools");
        std::fs::write(
            dir_w1.path().join("kayo.toml"),
            "[package]\nname = \"w1-grammar-demo\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [[grammar]]\nname = \"RealExprG\"\nextensions = [\"expr\"]\n\n\
             [tools]\nfmt = \"tools/fmt.kayo\"\n",
        )
        .expect("write kayo.toml");
        std::fs::write(
            dir_w1.path().join("src/main.kayo"),
            r#"
pub enum RealExpr { Num(Int), Add(RealExpr, RealExpr) }
tokens RealLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar RealExprG: RealLex <-> RealExpr {
    RealExpr {
        Num(n) <-> RealExpr::Num(n);
        a:RealExpr "+" b:RealExpr <-> RealExpr::Add(a, b);
        precedence { left RealExpr::Add; }
    }
}
"#,
        )
        .expect("write World-1 main.kayo");
        std::fs::write(dir_w1.path().join("tools/fmt.kayo"), decoy_local_src)
            .expect("write decoy tool");

        let rep_w1 = judge_project_tools(dir_w1.path(), None, &cfg).expect("judge w1 decoy");
        assert_eq!(rep_w1.len(), 1);
        assert!(
            !rep_w1[0].passed,
            "World-1 [[grammar]] MUST override decoy grammar in tool file and refute destroy_fmt: {:?}",
            rep_w1[0]
        );
        assert!(
            matches!(
                rep_w1[0].backends.get("core"),
                Some(ToolEvidenceBadge::Refuted { .. })
            ),
            "expected Refuted against World-1 RealExprG: {:?}",
            rep_w1[0].backends
        );
    }

    #[test]
    fn formatter_judge_accepts_trim_only_formatter_for_comment_skipping_star_grammar_and_catches_destructive_ones() {
        let write_star_grammar_project = |fmt_body: &str| {
            let dir = tempfile::tempdir().expect("tempdir star grammar");
            std::fs::create_dir_all(dir.path().join("src")).expect("mkdir src");
            std::fs::create_dir_all(dir.path().join("tools")).expect("mkdir tools");
            std::fs::write(
                dir.path().join("kayo.toml"),
                "[package]\nname = \"star-grammar-demo\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
                 [[grammar]]\nname = \"ToyG\"\nextensions = [\"toy\"]\n\n\
                 [tools]\nfmt = \"tools/fmt.kayo\"\n",
            )
            .expect("write kayo.toml");
            std::fs::write(
                dir.path().join("src/main.kayo"),
                r#"
pub enum ToyStmt {
    Let(Str, Int),
    Eval(Str),
}
pub enum ToyProg {
    Seq(List<ToyStmt>),
}
tokens ToyLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] LineComment = "//[^\n]*",
    Ident: Str = "[a-z]+",
    Num: Int = "[0-9]+",
}
pub grammar ToyG: ToyLex <-> ToyProg {
    ToyProg {
        stmts:ToyStmt* <-> ToyProg::Seq(stmts);
    }
    ToyStmt {
        "let" Ident(name) "=" Num(val) ";" <-> ToyStmt::Let(name, val);
        "eval" Ident(name) ";" <-> ToyStmt::Eval(name);
    }
}
"#,
            )
            .expect("write src/main.kayo");
            std::fs::write(
                dir.path().join("tools/fmt.kayo"),
                format!(
                    "pub effect Formatter {{\n    fn fmt(s: Str) -> Str;\n}}\n\
                     partial fn trim_left(s: Str) -> Str {{\n\
                         match Str::strip_prefix(s, \" \") {{\n\
                             Option::Some(r) => trim_left(r),\n\
                             Option::None => match Str::strip_prefix(s, \"\\t\") {{\n\
                                 Option::Some(r) => trim_left(r),\n\
                                 Option::None => match Str::strip_prefix(s, \"\\n\") {{\n\
                                     Option::Some(r) => trim_left(r),\n\
                                     Option::None => s,\n\
                                 }},\n\
                             }},\n\
                         }}\n\
                     }}\n\
                     partial fn trim_right(s: Str) -> Str {{\n\
                         match Str::strip_suffix(s, \" \") {{\n\
                             Option::Some(r) => trim_right(r),\n\
                             Option::None => match Str::strip_suffix(s, \"\\t\") {{\n\
                                 Option::Some(r) => trim_right(r),\n\
                                 Option::None => match Str::strip_suffix(s, \"\\n\") {{\n\
                                     Option::Some(r) => trim_right(r),\n\
                                     Option::None => s,\n\
                                 }},\n\
                             }},\n\
                         }}\n\
                     }}\n\
                     partial fn do_fmt(s: Str) -> Str {{\n    {fmt_body}\n}}\n\
                     pub machine ToyFmt : Formatter {{\n    rule fmt = do_fmt;\n}}\n"
                ),
            )
            .expect("write tools/fmt.kayo");
            dir
        };

        let cfg = ToolJudgeConfig {
            backends: vec![ToolVerifyBackend::Core],
            ..ToolJudgeConfig::default()
        };

        let trim_dir = write_star_grammar_project("trim_right(trim_left(s))");
        let trim_rep = judge_project_tools(trim_dir.path(), None, &cfg).expect("judge trim fmt");
        assert_eq!(trim_rep.len(), 1);
        assert!(
            trim_rep[0].passed,
            "trim-only formatter over stmts:ToyStmt* with // skip token MUST pass ast_roundtrip: {:?}",
            trim_rep[0]
        );
        assert!(
            trim_rep[0]
                .checks
                .iter()
                .any(|c| c.name == "ast_roundtrip" && c.passed),
            "expected passing ast_roundtrip: {:?}",
            trim_rep[0]
        );

        let empty_dir = write_star_grammar_project("let _ = s; \"\"");
        let empty_rep = judge_project_tools(empty_dir.path(), None, &cfg).expect("judge empty fmt");
        assert_eq!(empty_rep.len(), 1);
        assert!(
            !empty_rep[0].passed,
            "destructive formatter returning \"\" MUST fail: {:?}",
            empty_rep[0]
        );
        assert!(
            empty_rep[0]
                .checks
                .iter()
                .any(|c| c.name == "ast_roundtrip" && !c.passed),
            "expected ast_roundtrip failure for empty formatter: {:?}",
            empty_rep[0]
        );

        let comment_dir = write_star_grammar_project("let _ = s; \"// comment\"");
        let comment_rep =
            judge_project_tools(comment_dir.path(), None, &cfg).expect("judge comment fmt");
        assert_eq!(comment_rep.len(), 1);
        assert!(
            !comment_rep[0].passed,
            "destructive formatter returning \"// comment\" MUST fail: {:?}",
            comment_rep[0]
        );
        assert!(
            comment_rep[0]
                .checks
                .iter()
                .any(|c| c.name == "ast_roundtrip" && !c.passed),
            "expected ast_roundtrip failure for comment-only formatter: {:?}",
            comment_rep[0]
        );
    }
}
