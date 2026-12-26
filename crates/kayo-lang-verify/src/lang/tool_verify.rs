#![forbid(unsafe_code)]
//! `kayo tools verify` verification engine: Z3 effect-law proving via handler hoisting,
//! grammar-derived + `TypeGen` property fuzzing across `CoreEval`, Native, and Wasm backends,
//! honest 6-badge evidence reporting, and automatic vacuity mutation testing.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::Path;
use std::sync::Arc;

use kayo_budget::NormativeLimits;
use kayo_lang_core::lang::ast::{BinOp, DeclModules};
use kayo_lang_core::lang::core_ir::{
    BitField, CoreProgram, CoreTy, CtorOwner, Expr, FieldPat, FloatWidth, FnDecl, FnOrigin,
    IfaceKind, IntWidth, LawBody, LawDecl, Param, Pat, QualTarget, TypeExpr, VarId, VariantKind,
    for_each_child,
};
use kayo_lang_core::lang::grammar_gen::cached_default_synthesis;
use kayo_lang_core::lang::span::{LangError, Span};
use kayo_lang_core::lang::stdlib_pure::val_eq;
use kayo_lang_core::lang::u256::KayoU256;
use kayo_lang_core::lang::val::{CtorStructVal, CtorVal, EvalOutcome, StructVal, Val};
use kayo_lang_eval::lang::core_eval::PreparedProgram;
use kayo_lang_eval::lang::tool_registry::{
    DiscoveredToolHandler, call_stateful_tool_rule_core, discover_project_tools, val_to_json,
};
use serde::{Deserialize, Serialize};
use serde_json::Value as JsonValue;

#[cfg(feature = "wasm-hooks")]
use kayo_lang_eval::lang::ide_contract::{CancelToken, IdeProviderError, IdeSemanticProvider};

use super::native_runner::{NativeJsonOutcome, NativeJsonSession, supports_native_json_fn};
use super::prove::{
    LawProofEntry, LawProofStatus, hoist_effect_handler_laws, prove_handler_effect_laws_with_z3,
    type_expr_to_core_ty, z3_available,
};
use super::tool_provider::fn_uses_span_of;

/// Default number of generated property-testing cases per quantified law.
pub const DEFAULT_VERIFY_CASES: usize = 32;

/// Verification backend targeted by `kayo tools verify`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ToolVerifyBackend {
    /// Core-IR verification (`Z3` proof attempt followed by `CoreEval` property fuzzing).
    Core,
    /// Compiled Native runner property fuzzing (honestly reports `NotRun` for `span_of` or
    /// unsupported types/grammars; never falls back to `CoreEval`).
    Native,
    /// Sandboxed Wasmtime WebAssembly Component property fuzzing (honestly reports `NotRun` for
    /// `span_of`, unsupported types/grammars, or builds without `--features wasm-hooks`).
    Wasm,
}

impl ToolVerifyBackend {
    /// All three supported backends in canonical display order.
    pub const ALL: [Self; 3] = [Self::Core, Self::Native, Self::Wasm];

    /// Canonical lowercase backend identifier.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Core => "core",
            Self::Native => "native",
            Self::Wasm => "wasm",
        }
    }
}

impl fmt::Display for ToolVerifyBackend {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Six honest per-backend evidence badges for a verified tool effect law.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum ToolEvidenceBadge {
    /// Exhaustively proved by Z3 SMT solver (verified non-vacuous).
    Proved,
    /// Exhaustively checked over a bounded finite input domain.
    Bounded,
    /// Passed property fuzzing across `cases` generated inputs.
    Fuzzed {
        /// Number of evaluated test cases.
        cases: usize,
    },
    /// Neither proved nor refuted (e.g., solver unknown, incomplete budget, or stateful handler).
    Unknown {
        /// Human-readable reason why the obligation remained unknown.
        reason: String,
    },
    /// Falsified with a concrete counterexample (or existential witness not found).
    Refuted {
        /// Concrete counterexample or failure description.
        counterexample: String,
    },
    /// Backend could not honestly execute this obligation (e.g., `span_of`, stateful handler,
    /// unsupported parameter type, or missing `--features wasm-hooks`).
    NotRun {
        /// Human-readable reason why this backend was not run.
        reason: String,
    },
}

impl ToolEvidenceBadge {
    /// Returns `true` iff this badge represents a refutation.
    #[must_use]
    pub const fn is_refuted(&self) -> bool {
        matches!(self, Self::Refuted { .. })
    }

    /// Returns `true` iff this badge represents positive verification evidence.
    #[must_use]
    pub const fn is_passing(&self) -> bool {
        matches!(self, Self::Proved | Self::Bounded | Self::Fuzzed { .. })
    }

    /// Compact table-cell label (`proved | bounded | fuzzed(N) | refuted | unknown | not-run`).
    #[must_use]
    pub fn short_label(&self) -> String {
        match self {
            Self::Proved => "proved".to_owned(),
            Self::Bounded => "bounded".to_owned(),
            Self::Fuzzed { cases } => format!("fuzzed({cases})"),
            Self::Unknown { .. } => "unknown".to_owned(),
            Self::Refuted { .. } => "refuted".to_owned(),
            Self::NotRun { .. } => "not-run".to_owned(),
        }
    }

    /// Optional counterexample or explanatory reason attached to this badge.
    #[must_use]
    pub fn detail(&self) -> Option<&str> {
        match self {
            Self::Proved | Self::Bounded | Self::Fuzzed { .. } => None,
            Self::Unknown { reason } | Self::NotRun { reason } => Some(reason.as_str()),
            Self::Refuted { counterexample } => Some(counterexample.as_str()),
        }
    }
}

/// Quantifier polarity used when evaluating a property function across generated inputs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum LawQuantifier {
    /// Universal (`forall`): every generated case must evaluate to `true`.
    Forall,
    /// Existential (`exists`): at least one generated witness case must evaluate to `true`.
    Exists,
}

/// Configuration for [`verify_project_tools`] and [`verify_discovered_handler`].
#[derive(Debug, Clone)]
pub struct ToolVerifyConfig {
    /// Backends to evaluate per law.
    pub backends: Vec<ToolVerifyBackend>,
    /// Target number of generated property-fuzzing cases per quantified law.
    pub cases: usize,
    /// Normative resource limits for `CoreEval` and Native invocations.
    pub limits: NormativeLimits,
    /// Whether to run automatic degenerate vacuity mutation testing on each handler's rules.
    pub run_vacuity_mutants: bool,
}

impl Default for ToolVerifyConfig {
    fn default() -> Self {
        Self {
            backends: ToolVerifyBackend::ALL.to_vec(),
            cases: DEFAULT_VERIFY_CASES,
            limits: NormativeLimits::DEFAULT,
            run_vacuity_mutants: true,
        }
    }
}

/// Per-law verification result for one discovered tool handler.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolLawVerifyRow {
    /// `[tools]` entry key.
    pub tool: String,
    /// Canonical handler machine name.
    pub handler: String,
    /// Effect interface source name.
    pub effect: String,
    /// Unqualified law name inside the effect.
    pub law: String,
    /// Per-backend honest evidence badges keyed by backend name (`"core"`, `"native"`, `"wasm"`).
    pub backends: BTreeMap<String, ToolEvidenceBadge>,
    /// `true` iff no backend refuted this law.
    pub passed: bool,
    /// First counterexample string across backends when refuted.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub counterexample: Option<String>,
}

/// Outcome of testing one canonical degenerate vacuity mutant against a handler's effect laws.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VacuityMutantOutcome {
    /// Canonical mutant identifier (e.g. `fmt::identity`, `diag::empty_list`, `hover::none`).
    pub name: String,
    /// Rule name whose implementation was replaced.
    pub rule: String,
    /// `true` iff at least one contract law was refuted by this degenerate mutant.
    pub killed: bool,
    /// Law that killed the mutant, if any.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub killed_by: Option<String>,
}

/// Verification summary for one discovered tool handler.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolHandlerVerifyReport {
    /// `[tools]` entry key.
    pub tool: String,
    /// Canonical handler machine name.
    pub handler: String,
    /// Whether the handler is stateless.
    pub stateless: bool,
    /// Per-law verification rows across all effects implemented by this handler.
    pub laws: Vec<ToolLawVerifyRow>,
    /// Number of canonical degenerate vacuity mutants killed by the handler's laws.
    pub vacuity_mutants_killed: usize,
    /// Total canonical degenerate vacuity mutants generated for this handler's rules.
    pub vacuity_mutants_total: usize,
    /// Names of degenerate vacuity mutants that survived every contract law.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub surviving_mutants: Vec<String>,
    /// Detailed per-mutant outcomes.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub mutants: Vec<VacuityMutantOutcome>,
}

/// Aggregate verification report returned by [`verify_project_tools`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolVerifyReport {
    /// Inspected specification / project path.
    pub spec: String,
    /// Per-handler verification reports.
    pub handlers: Vec<ToolHandlerVerifyReport>,
    /// Total non-premise effect laws checked across all selected handlers.
    pub total_laws: usize,
    /// Number of laws that passed (not refuted on any backend).
    pub passed_laws: usize,
    /// Number of laws refuted on at least one backend.
    pub refuted_laws: usize,
    /// Total canonical degenerate vacuity mutants killed across all handlers.
    pub vacuity_mutants_killed: usize,
    /// Total canonical degenerate vacuity mutants generated across all handlers.
    pub vacuity_mutants_total: usize,
    /// `true` iff `refuted_laws == 0`.
    pub passed: bool,
}

#[derive(Debug, Clone)]
struct PreparedLaw {
    effect_display: String,
    law_name: String,
    hoisted_name: String,
    fn_name: String,
    params: Vec<Param>,
    quantifier: LawQuantifier,
    uses_span_of: bool,
    cases: Vec<Vec<Val>>,
    exhaustive_domain: bool,
}

#[derive(Debug, Clone)]
struct DegenerateMutantSpec {
    name: String,
    rule: String,
    synth_fn: String,
    body: Expr,
}

struct SplitMix64(u64);

impl SplitMix64 {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    const fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    const fn next_usize(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        #[expect(
            clippy::cast_possible_truncation,
            reason = "modulo by usize bound guarantees value fits in usize"
        )]
        let idx = (self.next_u64() % (bound as u64)) as usize;
        idx
    }
}

/// Collects deterministic grammar-derived source strings (Purdom k=1 + Tribble k=2 +
/// whitespace-perturbed unnormalized variants + edge cases + negative probes) for `core`.
#[must_use]
pub fn collect_grammar_strings(core: &CoreProgram) -> Vec<String> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    let mut push = |s: String| {
        if seen.insert(s.clone()) {
            out.push(s);
        }
    };

    for g in &core.grammars {
        let synth = cached_default_synthesis(g);
        let positives = synth.positive_texts();
        for text in positives.iter().take(24) {
            push((*text).to_owned());
        }
        for text in positives.iter().take(12) {
            push(format!("  {text}  "));
            if text.contains(' ') {
                push(text.replace(' ', "   "));
                push(text.replace(' ', "\n"));
                push(text.replace(' ', "\t"));
            }
            if !text.ends_with('\n') {
                push(format!("{text}\n"));
            }
        }
        for neg in synth.negatives.iter().take(6) {
            push(neg.text.clone());
        }
    }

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
        push(edge.to_owned());
    }
    out
}

struct TypeGen<'a> {
    core: &'a CoreProgram,
    grammar_strings: &'a [String],
    rng: SplitMix64,
    str_cursor: usize,
}

impl<'a> TypeGen<'a> {
    fn new(core: &'a CoreProgram, grammar_strings: &'a [String], seed: u64) -> Self {
        Self {
            core,
            grammar_strings,
            rng: SplitMix64::new(seed),
            str_cursor: 0,
        }
    }

    fn next_grammar_str(&mut self, case_idx: usize) -> String {
        if self.grammar_strings.is_empty() {
            return format!("s_{case_idx}");
        }
        let idx = self.str_cursor % self.grammar_strings.len();
        self.str_cursor += 1;
        self.grammar_strings[idx].clone()
    }

    const fn field_case_idx(
        &mut self,
        case_idx: usize,
        field_idx: usize,
        field_count: usize,
    ) -> usize {
        if field_count <= 1 || case_idx == 0 {
            return case_idx;
        }
        if case_idx <= field_count {
            if field_idx + 1 == case_idx { 1 } else { 0 }
        } else if field_count == 2 && case_idx == 3 {
            1
        } else {
            self.rng.next_usize(12)
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive deterministic TypeGen over all TypeExpr variants"
    )]
    fn gen_val(&mut self, ty: &TypeExpr, case_idx: usize, depth: usize) -> Val {
        match ty {
            TypeExpr::Unit | TypeExpr::Pool(_) | TypeExpr::ConstNat(_) => Val::Unit,
            TypeExpr::Bool => Val::Bool(match case_idx {
                0 => false,
                1 => true,
                _ => (self.rng.next_u64() & 1) == 1,
            }),
            TypeExpr::U8 => {
                const EDGES: [i128; 6] = [0, 1, 2, 10, 127, 255];
                let n = EDGES
                    .get(case_idx)
                    .copied()
                    .unwrap_or_else(|| i128::from(self.rng.next_u64() % 256));
                Val::Int(IntWidth::U8, n)
            }
            TypeExpr::U16 => {
                const EDGES: [i128; 6] = [0, 1, 2, 42, 100, 65_535];
                let n = EDGES
                    .get(case_idx)
                    .copied()
                    .unwrap_or_else(|| i128::from(self.rng.next_u64() % 1024));
                Val::Int(IntWidth::U16, n)
            }
            TypeExpr::U32 => {
                const EDGES: [i128; 7] = [0, 1, 2, 10, 42, 99, 100];
                let n = EDGES
                    .get(case_idx)
                    .copied()
                    .unwrap_or_else(|| i128::from(self.rng.next_u64() % 2048));
                Val::Int(IntWidth::U32, n)
            }
            TypeExpr::U64 => {
                const EDGES: [i128; 8] = [0, 1, 2, 7, 10, 42, 99, 100];
                let n = EDGES
                    .get(case_idx)
                    .copied()
                    .unwrap_or_else(|| i128::from(self.rng.next_u64() % 4096));
                Val::Int(IntWidth::U64, n)
            }
            TypeExpr::I64 => {
                const EDGES: [i128; 8] = [0, 1, -1, 2, -2, 42, -42, 100];
                let n = EDGES.get(case_idx).copied().unwrap_or_else(|| {
                    let raw = i128::from(self.rng.next_u64() % 2048);
                    raw - 1024
                });
                Val::Int(IntWidth::I64, n)
            }
            TypeExpr::Int => {
                const EDGES: [i64; 8] = [0, 1, -1, 2, -2, 42, -42, 100];
                let n = EDGES.get(case_idx).copied().unwrap_or_else(|| {
                    #[expect(
                        clippy::cast_possible_wrap,
                        reason = "modulo 2048 fits comfortably in i64"
                    )]
                    let raw = (self.rng.next_u64() % 2048) as i64;
                    raw - 1024
                });
                Val::Z(n.into())
            }
            TypeExpr::U256 => {
                const EDGES: [u64; 6] = [0, 1, 2, 10, 42, 100];
                let n = EDGES
                    .get(case_idx)
                    .copied()
                    .unwrap_or_else(|| self.rng.next_u64() % 4096);
                Val::U256(KayoU256::from_u64(n))
            }
            TypeExpr::F32 => {
                const EDGES: [f32; 4] = [0.0, 1.0, -1.0, 2.5];
                let v = EDGES[case_idx % EDGES.len()];
                Val::F32(kayo_native_rt::KayoF32::from_bits(v.to_bits()))
            }
            TypeExpr::F64 => {
                const EDGES: [f64; 4] = [0.0, 1.0, -1.0, 2.5];
                let v = EDGES[case_idx % EDGES.len()];
                Val::F64(kayo_native_rt::KayoF64::from_bits(v.to_bits()))
            }
            TypeExpr::Str => Val::str(self.next_grammar_str(case_idx)),
            TypeExpr::Bytes => {
                let s = self.next_grammar_str(case_idx);
                Val::Bytes(Arc::new(s.into_bytes()))
            }
            TypeExpr::Option(inner) => {
                if depth >= 3 || case_idx.is_multiple_of(4) {
                    Val::None
                } else {
                    Val::Some(Box::new(self.gen_val(inner, case_idx, depth + 1)))
                }
            }
            TypeExpr::Result(ok, err) => {
                if case_idx.is_multiple_of(3) {
                    Val::Err(Box::new(self.gen_val(err, case_idx, depth + 1)))
                } else {
                    Val::Ok(Box::new(self.gen_val(ok, case_idx, depth + 1)))
                }
            }
            TypeExpr::List(inner) | TypeExpr::Trace(inner) => {
                if depth >= 3 {
                    return Val::List(Vec::new().into());
                }
                // Special case: `List<(Str, Str)>` is the canonical `IdeCore` multi-file input.
                if let TypeExpr::Tuple(a, b, false) = inner.as_ref()
                    && **a == TypeExpr::Str
                    && **b == TypeExpr::Str
                {
                    return self.gen_file_list(case_idx);
                }
                let len = match case_idx {
                    0 => 0,
                    1 => 1,
                    2 => 2,
                    _ => 1 + self.rng.next_usize(3),
                };
                let items: Vec<Val> = (0..len)
                    .map(|j| self.gen_val(inner, case_idx + j, depth + 1))
                    .collect();
                Val::List(items.into())
            }
            TypeExpr::Set(inner) => {
                if depth >= 3 {
                    return Val::set(BTreeSet::new());
                }
                let len = if case_idx == 0 {
                    0
                } else {
                    1 + self.rng.next_usize(3)
                };
                let mut items = BTreeSet::new();
                for j in 0..len {
                    items.insert(self.gen_val(inner, case_idx + j, depth + 1));
                }
                Val::set(items)
            }
            TypeExpr::Map(k, v) => {
                if depth >= 3 {
                    return Val::Map(Arc::new(BTreeMap::new()));
                }
                let len = if case_idx == 0 {
                    0
                } else {
                    1 + self.rng.next_usize(2)
                };
                let mut entries = BTreeMap::new();
                for j in 0..len {
                    let key = self.gen_val(k, case_idx + j, depth + 1);
                    let val = self.gen_val(v, case_idx + j, depth + 1);
                    entries.insert(key, val);
                }
                Val::Map(Arc::new(entries))
            }
            TypeExpr::Tuple(a, b, _) => {
                let idx_a = self.field_case_idx(case_idx, 0, 2);
                let idx_b = self.field_case_idx(case_idx, 1, 2);
                Val::Tuple(
                    Box::new(self.gen_val(a, idx_a, depth + 1)),
                    Box::new(self.gen_val(b, idx_b, depth + 1)),
                )
            }
            TypeExpr::MachineStates(inner, _) => self.gen_val(inner, case_idx, depth),
            TypeExpr::Named(name, args) => self.gen_named(name, args, case_idx, depth),
        }
    }

    fn gen_file_list(&mut self, case_idx: usize) -> Val {
        if case_idx == 0 {
            return Val::List(Vec::new().into());
        }
        let file_count = if case_idx.is_multiple_of(4) { 2 } else { 1 };
        let mut files = Vec::with_capacity(file_count);
        for f in 0..file_count {
            let uri = if file_count == 1 {
                "file:///main.kayo".to_owned()
            } else {
                format!("file:///mod_{f}.kayo")
            };
            let src = self.next_grammar_str(case_idx + f);
            files.push(Val::Tuple(Box::new(Val::str(uri)), Box::new(Val::str(src))));
        }
        Val::List(files.into())
    }

    fn gen_span(case_idx: usize) -> Val {
        let start = (case_idx as u64).saturating_mul(4);
        let end = start.saturating_add(4);
        let line = (case_idx as u64).saturating_add(1);
        Val::structure(
            "Span",
            BTreeMap::from([
                ("start".to_owned(), Val::Int(IntWidth::U64, i128::from(start))),
                ("end".to_owned(), Val::Int(IntWidth::U64, i128::from(end))),
                ("line".to_owned(), Val::Int(IntWidth::U64, i128::from(line))),
                ("col".to_owned(), Val::Int(IntWidth::U64, 1)),
            ]),
        )
    }

    fn gen_named(&mut self, name: &str, args: &[TypeExpr], case_idx: usize, depth: usize) -> Val {
        if let Some(st) = self.core.structs.iter().find(|s| s.name == name) {
            let param_names = st.generic_param_names();
            let field_count = st.fields.len();
            let mut fields = BTreeMap::new();
            for (field_idx, f) in st.fields.iter().enumerate() {
                let mut fty = f.ty.clone();
                if !param_names.is_empty() && param_names.len() == args.len() {
                    let _ = kayo_lang_core::lang::resolve::substitute(&mut fty, &param_names, args);
                }
                let f_case_idx = self.field_case_idx(case_idx, field_idx, field_count);
                fields.insert(f.name.clone(), self.gen_val(&fty, f_case_idx, depth + 1));
            }
            return Val::Struct(Arc::new(StructVal {
                name: st.name.clone(),
                fields,
            }));
        }
        if let Some(en) = self.core.enums.iter().find(|e| e.name == name)
            && !en.variants.is_empty()
        {
            let param_names = en.generic_param_names();
            let variant = if depth >= 3 {
                en.variants
                    .iter()
                    .find(|v| matches!(v.kind, VariantKind::Unit))
                    .or_else(|| {
                        en.variants
                            .iter()
                            .find(|v| !variant_mentions_type(&v.kind, name))
                    })
                    .unwrap_or(&en.variants[0])
            } else {
                &en.variants[case_idx % en.variants.len()]
            };
            let payload_idx = case_idx / en.variants.len().max(1);
            return match &variant.kind {
                VariantKind::Unit => Val::Ctor(Arc::new(CtorVal {
                    enum_name: en.name.clone(),
                    variant: variant.name.clone(),
                    args: Vec::new(),
                })),
                VariantKind::Tuple(tys) => {
                    let field_count = tys.len();
                    let vals = tys
                        .iter()
                        .enumerate()
                        .map(|(field_idx, t)| {
                            let mut inst = t.clone();
                            if !param_names.is_empty() && param_names.len() == args.len() {
                                let _ = kayo_lang_core::lang::resolve::substitute(
                                    &mut inst,
                                    &param_names,
                                    args,
                                );
                            }
                            let f_case_idx =
                                self.field_case_idx(payload_idx, field_idx, field_count);
                            self.gen_val(&inst, f_case_idx, depth + 1)
                        })
                        .collect();
                    Val::Ctor(Arc::new(CtorVal {
                        enum_name: en.name.clone(),
                        variant: variant.name.clone(),
                        args: vals,
                    }))
                }
                VariantKind::Struct(field_decls) => {
                    let field_count = field_decls.len();
                    let mut fields = BTreeMap::new();
                    for (field_idx, f) in field_decls.iter().enumerate() {
                        let mut inst = f.ty.clone();
                        if !param_names.is_empty() && param_names.len() == args.len() {
                            let _ = kayo_lang_core::lang::resolve::substitute(
                                &mut inst,
                                &param_names,
                                args,
                            );
                        }
                        let f_case_idx =
                            self.field_case_idx(payload_idx, field_idx, field_count);
                        fields.insert(f.name.clone(), self.gen_val(&inst, f_case_idx, depth + 1));
                    }
                    Val::CtorStruct(Arc::new(CtorStructVal {
                        enum_name: en.name.clone(),
                        variant: variant.name.clone(),
                        fields,
                    }))
                }
            };
        }
        if name == "Span" {
            return Self::gen_span(case_idx);
        }
        Val::Unit
    }
}

fn variant_mentions_type(kind: &VariantKind, type_name: &str) -> bool {
    match kind {
        VariantKind::Unit => false,
        VariantKind::Tuple(tys) => tys.iter().any(|t| type_mentions(t, type_name)),
        VariantKind::Struct(fields) => fields.iter().any(|f| type_mentions(&f.ty, type_name)),
    }
}

fn type_mentions(ty: &TypeExpr, name: &str) -> bool {
    match ty {
        TypeExpr::Named(n, args) => n == name || args.iter().any(|a| type_mentions(a, name)),
        TypeExpr::Option(i)
        | TypeExpr::List(i)
        | TypeExpr::Trace(i)
        | TypeExpr::Set(i)
        | TypeExpr::Pool(i)
        | TypeExpr::MachineStates(i, _) => type_mentions(i, name),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            type_mentions(a, name) || type_mentions(b, name)
        }
        _ => false,
    }
}

fn cartesian_product_capped(domains: &[Vec<Val>], max_cases: usize) -> Option<Vec<Vec<Val>>> {
    let mut product: usize = 1;
    for dom in domains {
        if dom.is_empty() {
            return Some(Vec::new());
        }
        product = product.checked_mul(dom.len())?;
        if product > max_cases {
            return None;
        }
    }
    let mut cases = vec![Vec::with_capacity(domains.len())];
    for dom in domains {
        let mut next = Vec::with_capacity(cases.len() * dom.len());
        for prefix in &cases {
            for val in dom {
                let mut row = prefix.clone();
                row.push(val.clone());
                next.push(row);
            }
        }
        cases = next;
    }
    Some(cases)
}

#[expect(
    clippy::too_many_lines,
    reason = "enumerates small finite domains across primitive, Option/Result/Tuple, struct, and enum types"
)]
fn finite_domain_values(
    core: &CoreProgram,
    ty: &TypeExpr,
    max_size: usize,
    depth: usize,
) -> Option<Vec<Val>> {
    if max_size == 0 || depth >= 5 {
        return None;
    }
    match ty {
        TypeExpr::Unit => Some(vec![Val::Unit]),
        TypeExpr::Bool => (max_size >= 2).then(|| vec![Val::Bool(false), Val::Bool(true)]),
        TypeExpr::Option(inner) => {
            let inner_vals = finite_domain_values(core, inner, max_size.saturating_sub(1), depth + 1)?;
            let mut out = Vec::with_capacity(1 + inner_vals.len());
            out.push(Val::None);
            for v in inner_vals {
                out.push(Val::Some(Box::new(v)));
            }
            (out.len() <= max_size).then_some(out)
        }
        TypeExpr::Result(ok, err) => {
            let ok_vals = finite_domain_values(core, ok, max_size, depth + 1)?;
            let rem = max_size.checked_sub(ok_vals.len())?;
            let err_vals = finite_domain_values(core, err, rem, depth + 1)?;
            let mut out = Vec::with_capacity(ok_vals.len() + err_vals.len());
            for v in ok_vals {
                out.push(Val::Ok(Box::new(v)));
            }
            for v in err_vals {
                out.push(Val::Err(Box::new(v)));
            }
            Some(out)
        }
        TypeExpr::Tuple(a, b, _) => {
            let a_vals = finite_domain_values(core, a, max_size, depth + 1)?;
            let b_vals = finite_domain_values(core, b, max_size, depth + 1)?;
            if a_vals.len().checked_mul(b_vals.len())? > max_size {
                return None;
            }
            let mut out = Vec::with_capacity(a_vals.len() * b_vals.len());
            for av in &a_vals {
                for bv in &b_vals {
                    out.push(Val::Tuple(Box::new(av.clone()), Box::new(bv.clone())));
                }
            }
            Some(out)
        }
        TypeExpr::MachineStates(inner, _) => finite_domain_values(core, inner, max_size, depth),
        TypeExpr::Named(name, args) => {
            if let Some(en) = core.enums.iter().find(|e| e.name == *name) {
                if en.variants.is_empty() {
                    return None;
                }
                let param_names = en.generic_param_names();
                let mut out = Vec::new();
                for variant in &en.variants {
                    if out.len() >= max_size {
                        return None;
                    }
                    let rem = max_size - out.len();
                    match &variant.kind {
                        VariantKind::Unit => {
                            out.push(Val::Ctor(Arc::new(CtorVal {
                                enum_name: en.name.clone(),
                                variant: variant.name.clone(),
                                args: Vec::new(),
                            })));
                        }
                        VariantKind::Tuple(tys) => {
                            let mut field_doms = Vec::with_capacity(tys.len());
                            for t in tys {
                                let mut inst = t.clone();
                                if !param_names.is_empty() && param_names.len() == args.len() {
                                    kayo_lang_core::lang::resolve::substitute(
                                        &mut inst,
                                        &param_names,
                                        args,
                                    )
                                    .ok()?;
                                }
                                field_doms.push(finite_domain_values(core, &inst, rem, depth + 1)?);
                            }
                            for tuple in cartesian_product_capped(&field_doms, rem)? {
                                out.push(Val::Ctor(Arc::new(CtorVal {
                                    enum_name: en.name.clone(),
                                    variant: variant.name.clone(),
                                    args: tuple,
                                })));
                            }
                        }
                        VariantKind::Struct(fields) => {
                            let mut field_doms = Vec::with_capacity(fields.len());
                            for f in fields {
                                let mut inst = f.ty.clone();
                                if !param_names.is_empty() && param_names.len() == args.len() {
                                    kayo_lang_core::lang::resolve::substitute(
                                        &mut inst,
                                        &param_names,
                                        args,
                                    )
                                    .ok()?;
                                }
                                field_doms.push(finite_domain_values(core, &inst, rem, depth + 1)?);
                            }
                            for row in cartesian_product_capped(&field_doms, rem)? {
                                let map = fields
                                    .iter()
                                    .zip(row)
                                    .map(|(f, v)| (f.name.clone(), v))
                                    .collect();
                                out.push(Val::CtorStruct(Arc::new(CtorStructVal {
                                    enum_name: en.name.clone(),
                                    variant: variant.name.clone(),
                                    fields: map,
                                })));
                            }
                        }
                    }
                    if out.len() > max_size {
                        return None;
                    }
                }
                return Some(out);
            }
            if let Some(st) = core.structs.iter().find(|s| s.name == *name) {
                let param_names = st.generic_param_names();
                let mut field_doms = Vec::with_capacity(st.fields.len());
                for f in &st.fields {
                    let mut inst = f.ty.clone();
                    if !param_names.is_empty() && param_names.len() == args.len() {
                        kayo_lang_core::lang::resolve::substitute(&mut inst, &param_names, args)
                            .ok()?;
                    }
                    field_doms.push(finite_domain_values(core, &inst, max_size, depth + 1)?);
                }
                let rows = cartesian_product_capped(&field_doms, max_size)?;
                let mut out = Vec::with_capacity(rows.len());
                for row in rows {
                    let fields = st
                        .fields
                        .iter()
                        .zip(row)
                        .map(|(f, v)| (f.name.clone(), v))
                        .collect();
                    out.push(Val::Struct(Arc::new(StructVal {
                        name: st.name.clone(),
                        fields,
                    })));
                }
                return Some(out);
            }
            None
        }
        _ => None,
    }
}

fn try_exhaustive_cases(
    core: &CoreProgram,
    params: &[Param],
    max_cases: usize,
) -> Option<Vec<Vec<Val>>> {
    if params.is_empty() {
        return Some(vec![Vec::new()]);
    }
    let mut domains = Vec::with_capacity(params.len());
    let mut product: usize = 1;
    for p in params {
        let dom = finite_domain_values(core, &p.ty, max_cases, 0)?;
        if dom.is_empty() {
            return None;
        }
        product = product.checked_mul(dom.len())?;
        if product > max_cases {
            return None;
        }
        domains.push(dom);
    }
    cartesian_product_capped(&domains, max_cases)
}

fn param_radix(core: &CoreProgram, ty: &TypeExpr, param_count: usize) -> usize {
    match ty {
        TypeExpr::Unit | TypeExpr::Pool(_) | TypeExpr::ConstNat(_) => 1,
        TypeExpr::Bool | TypeExpr::Option(_) | TypeExpr::Result(_, _) => 2,
        TypeExpr::MachineStates(inner, _) => param_radix(core, inner, param_count),
        TypeExpr::Named(name, _) => core
            .enums
            .iter()
            .find(|e| e.name == *name)
            .map_or(if param_count <= 2 { 4 } else { 3 }, |en| {
                en.variants.len().clamp(1, 8)
            }),
        _ => {
            if param_count <= 2 {
                4
            } else {
                3
            }
        }
    }
}

fn generate_law_cases(
    core: &CoreProgram,
    grammar_strings: &[String],
    params: &[Param],
    target_cases: usize,
    seed: u64,
) -> (Vec<Vec<Val>>, bool) {
    let target = target_cases.max(1);
    if let Some(exhaustive) = try_exhaustive_cases(core, params, target.max(64)) {
        return (exhaustive, true);
    }
    let radices: Vec<usize> = params
        .iter()
        .map(|p| param_radix(core, &p.ty, params.len()))
        .collect();
    let mut strides = Vec::with_capacity(radices.len());
    let mut total_prod: usize = 1;
    for &r in &radices {
        strides.push(total_prod);
        total_prod = total_prod.saturating_mul(r.max(1));
    }
    let total_prod = total_prod.max(1);

    let mut type_gen = TypeGen::new(core, grammar_strings, seed);
    let mut cases = Vec::with_capacity(target);
    let mut unique_cases = BTreeSet::new();
    let max_attempts = target.saturating_mul(4).max(8);
    for attempt in 0..max_attempts {
        if cases.len() >= target {
            break;
        }
        let cycle = attempt / total_prod;
        let mut rem = attempt % total_prod;
        let mut tuple = Vec::with_capacity(params.len());
        for (p, (&r, &stride)) in params.iter().zip(radices.iter().zip(&strides)) {
            let r = r.max(1);
            let digit = rem % r;
            rem /= r;
            let param_idx = if attempt == 0 || stride < target {
                cycle.saturating_mul(r).saturating_add(digit)
            } else {
                type_gen.rng.next_usize(target.max(8))
            };
            tuple.push(type_gen.gen_val(&p.ty, param_idx, 0));
        }
        if unique_cases.insert(tuple.clone()) {
            cases.push(tuple);
        }
    }
    if cases.is_empty() {
        cases.push(
            params
                .iter()
                .map(|p| type_gen.gen_val(&p.ty, 0, 0))
                .collect(),
        );
    }
    (cases, false)
}

fn format_args_counterexample(params: &[Param], args: &[Val]) -> String {
    if params.is_empty() {
        return "ground expression evaluated to false".to_owned();
    }
    params
        .iter()
        .zip(args)
        .map(|(p, v)| format!("{} = {}", p.name, val_to_json(v)))
        .collect::<Vec<_>>()
        .join(", ")
}

fn law_fn_decl(fn_name: String, law: &LawDecl) -> Option<(FnDecl, Vec<Param>)> {
    let (params, body) = match &law.body {
        LawBody::Expr(body) => (Vec::new(), body.clone()),
        LawBody::ForallVal { params, body } => (params.clone(), body.clone()),
        LawBody::Steps { .. } | LawBody::Runs { .. } => return None,
    };
    Some((
        FnDecl {
            name: fn_name,
            origin: FnOrigin::Synthesized,
            generic_params: Vec::new(),
            is_transparent: false,
            is_partial: false,
            decreases: None,
            decreases_owner: None,
            requires: None,
            params: params.clone(),
            ret_ty: TypeExpr::Bool,
            body,
            type_refs: BTreeSet::new(),
        },
        params,
    ))
}

fn build_verify_core(core: &CoreProgram, extra_fns: Vec<FnDecl>) -> Result<CoreProgram, LangError> {
    core.try_reseal(|d| {
        d.fns.extend(extra_fns);
        d.decl_modules = DeclModules::default();
    })
}

fn eval_cases_core(
    prepared: &PreparedProgram<'_>,
    fn_name: &str,
    params: &[Param],
    cases: &[Vec<Val>],
    quantifier: LawQuantifier,
    exhaustive_domain: bool,
    limits: NormativeLimits,
) -> ToolEvidenceBadge {
    let mut evaluated = 0_usize;
    let mut first_unknown: Option<String> = None;

    for args in cases {
        evaluated += 1;
        match prepared.eval_fn(fn_name, args.clone(), limits) {
            EvalOutcome::Finished(Val::Bool(true)) => {
                if quantifier == LawQuantifier::Exists {
                    return ToolEvidenceBadge::Fuzzed { cases: evaluated };
                }
            }
            EvalOutcome::Finished(Val::Bool(false)) => {
                if quantifier == LawQuantifier::Forall {
                    return ToolEvidenceBadge::Refuted {
                        counterexample: format_args_counterexample(params, args),
                    };
                }
            }
            EvalOutcome::Finished(other) => {
                return ToolEvidenceBadge::Unknown {
                    reason: format!("law body returned non-Bool value: {}", val_to_json(&other)),
                };
            }
            EvalOutcome::Refused(code) => {
                if quantifier == LawQuantifier::Forall {
                    return ToolEvidenceBadge::Refuted {
                        counterexample: format!(
                            "refused({code}) at {}",
                            format_args_counterexample(params, args)
                        ),
                    };
                }
            }
            EvalOutcome::Incomplete { reason } => {
                first_unknown.get_or_insert(format!("incomplete: {reason}"));
            }
            EvalOutcome::SoundnessFault { reason } => {
                return ToolEvidenceBadge::Refuted {
                    counterexample: format!("soundness fault: {reason}"),
                };
            }
        }
    }

    if let Some(reason) = first_unknown {
        return ToolEvidenceBadge::Unknown { reason };
    }
    match quantifier {
        LawQuantifier::Forall => {
            if exhaustive_domain && !params.is_empty() {
                ToolEvidenceBadge::Bounded
            } else {
                ToolEvidenceBadge::Fuzzed { cases: evaluated }
            }
        }
        LawQuantifier::Exists => ToolEvidenceBadge::Refuted {
            counterexample: format!(
                "no witness satisfied existential law across {evaluated} generated case(s)"
            ),
        },
    }
}

fn eval_cases_native(
    session: &NativeJsonSession,
    law: &PreparedLaw,
    limits: NormativeLimits,
) -> ToolEvidenceBadge {
    if !session.supports_fn(&law.fn_name) {
        return ToolEvidenceBadge::NotRun {
            reason: format!(
                "native runner does not expose law entry `{}`",
                law.law_name
            ),
        };
    }
    let mut evaluated = 0_usize;
    let mut first_unknown: Option<String> = None;

    for args in &law.cases {
        evaluated += 1;
        match session.invoke_fn_json(&law.fn_name, args, limits) {
            Ok(NativeJsonOutcome::Finished {
                value: JsonValue::Bool(true),
            }) => {
                if law.quantifier == LawQuantifier::Exists {
                    return ToolEvidenceBadge::Fuzzed { cases: evaluated };
                }
            }
            Ok(NativeJsonOutcome::Finished {
                value: JsonValue::Bool(false),
            }) => {
                if law.quantifier == LawQuantifier::Forall {
                    return ToolEvidenceBadge::Refuted {
                        counterexample: format_args_counterexample(&law.params, args),
                    };
                }
            }
            Ok(NativeJsonOutcome::Finished { value }) => {
                return ToolEvidenceBadge::Unknown {
                    reason: format!("native law body returned non-Bool JSON: {value}"),
                };
            }
            Ok(NativeJsonOutcome::Refused { code, .. }) => {
                if law.quantifier == LawQuantifier::Forall {
                    return ToolEvidenceBadge::Refuted {
                        counterexample: format!(
                            "native refused({code}) at {}",
                            format_args_counterexample(&law.params, args)
                        ),
                    };
                }
            }
            Ok(NativeJsonOutcome::Incomplete { reason }) => {
                first_unknown.get_or_insert(format!("native incomplete: {reason}"));
            }
            Ok(NativeJsonOutcome::Error { message }) | Err(message) => {
                return ToolEvidenceBadge::Unknown {
                    reason: format!("native runner error: {message}"),
                };
            }
        }
    }

    if let Some(reason) = first_unknown {
        return ToolEvidenceBadge::Unknown { reason };
    }
    match law.quantifier {
        LawQuantifier::Forall => {
            if law.exhaustive_domain && !law.params.is_empty() {
                ToolEvidenceBadge::Bounded
            } else {
                ToolEvidenceBadge::Fuzzed { cases: evaluated }
            }
        }
        LawQuantifier::Exists => ToolEvidenceBadge::Refuted {
            counterexample: format!(
                "no witness satisfied existential law on native across {evaluated} generated case(s)"
            ),
        },
    }
}

#[cfg(feature = "wasm-hooks")]
fn eval_cases_wasm(
    target_core: &Arc<CoreProgram>,
    handler_name: &str,
    law: &PreparedLaw,
    limits: NormativeLimits,
) -> ToolEvidenceBadge {
    let (fuel, max_memory_bytes) = super::tool_provider::effective_wasm_limits(limits, None);
    let provider = super::ide_wasm::WasmComponentIdeProvider::new(
        Arc::clone(target_core),
        None,
        handler_name.to_owned(),
    )
    .with_strict_sandbox(true)
    .with_limits(fuel, max_memory_bytes);
    let cancel = CancelToken::new();
    let mut evaluated = 0_usize;
    let mut first_unknown: Option<String> = None;

    for args in &law.cases {
        evaluated += 1;
        let json_args: Vec<JsonValue> = args.iter().map(val_to_json).collect();
        match provider.eval_query(&law.fn_name, &json_args, &cancel) {
            Ok(JsonValue::Bool(true)) => {
                if !provider.ran_in_wasm() {
                    return ToolEvidenceBadge::NotRun {
                        reason: "wasm sandbox invariant: query did not execute inside Wasmtime"
                            .to_owned(),
                    };
                }
                if law.quantifier == LawQuantifier::Exists {
                    return ToolEvidenceBadge::Fuzzed { cases: evaluated };
                }
            }
            Ok(JsonValue::Bool(false)) => {
                if !provider.ran_in_wasm() {
                    return ToolEvidenceBadge::NotRun {
                        reason: "wasm sandbox invariant: query did not execute inside Wasmtime"
                            .to_owned(),
                    };
                }
                if law.quantifier == LawQuantifier::Forall {
                    return ToolEvidenceBadge::Refuted {
                        counterexample: format_args_counterexample(&law.params, args),
                    };
                }
            }
            Ok(other) => {
                return ToolEvidenceBadge::Unknown {
                    reason: format!("wasm law body returned non-Bool JSON: {other}"),
                };
            }
            Err(IdeProviderError::Unsupported(reason)) => {
                return ToolEvidenceBadge::NotRun { reason };
            }
            Err(IdeProviderError::BudgetExceeded(reason)) => {
                first_unknown.get_or_insert(format!("wasm budget exceeded: {reason}"));
            }
            Err(IdeProviderError::SpecError(msg)) => {
                if law.quantifier == LawQuantifier::Forall {
                    return ToolEvidenceBadge::Refuted {
                        counterexample: format!(
                            "wasm refused({msg}) at {}",
                            format_args_counterexample(&law.params, args)
                        ),
                    };
                }
            }
            Err(IdeProviderError::Cancelled) => {
                return ToolEvidenceBadge::Unknown {
                    reason: "wasm verification cancelled".to_owned(),
                };
            }
            Err(IdeProviderError::SoundnessFault(reason)) => {
                return ToolEvidenceBadge::Refuted {
                    counterexample: format!("wasm soundness fault: {reason}"),
                };
            }
        }
    }

    if let Some(reason) = first_unknown {
        return ToolEvidenceBadge::Unknown { reason };
    }
    if !provider.ran_in_wasm() {
        return ToolEvidenceBadge::NotRun {
            reason: "wasm backend did not execute inside Wasmtime".to_owned(),
        };
    }
    match law.quantifier {
        LawQuantifier::Forall => {
            if law.exhaustive_domain && !law.params.is_empty() {
                ToolEvidenceBadge::Bounded
            } else {
                ToolEvidenceBadge::Fuzzed { cases: evaluated }
            }
        }
        LawQuantifier::Exists => ToolEvidenceBadge::Refuted {
            counterexample: format!(
                "no witness satisfied existential law on wasm across {evaluated} generated case(s)"
            ),
        },
    }
}

#[cfg(not(feature = "wasm-hooks"))]
fn eval_cases_wasm(
    _target_core: &Arc<CoreProgram>,
    _handler_name: &str,
    _law: &PreparedLaw,
    _limits: NormativeLimits,
) -> ToolEvidenceBadge {
    ToolEvidenceBadge::NotRun {
        reason: "wasm backend requires building with --features wasm-hooks".to_owned(),
    }
}

fn collect_degenerate_mutants(
    core: &CoreProgram,
    handler: &DiscoveredToolHandler,
) -> Vec<DegenerateMutantSpec> {
    if !handler.info.stateless {
        return Vec::new();
    }
    let mut mutants = Vec::new();
    for rule in &handler.info.rules {
        let Some(synth_name) = &rule.synthetic_fn else {
            continue;
        };
        let Some(f) = core.fns.iter().find(|f| f.name == *synth_name) else {
            continue;
        };
        if f.params.len() == 1
            && f.params[0].ty == TypeExpr::Str
            && f.ret_ty == TypeExpr::Str
        {
            mutants.push(DegenerateMutantSpec {
                name: format!("{}::identity", rule.name),
                rule: rule.name.clone(),
                synth_fn: synth_name.clone(),
                body: Expr::Var(
                    VarId {
                        id: f.params[0].id,
                        name_hint: f.params[0].name.clone(),
                    },
                    CoreTy::Str,
                ),
            });
        }
        match &f.ret_ty {
            TypeExpr::List(_) => {
                mutants.push(DegenerateMutantSpec {
                    name: format!("{}::empty_list", rule.name),
                    rule: rule.name.clone(),
                    synth_fn: synth_name.clone(),
                    body: Expr::List(Vec::new(), type_expr_to_core_ty(&f.ret_ty, core)),
                });
            }
            TypeExpr::Option(_) => {
                mutants.push(DegenerateMutantSpec {
                    name: format!("{}::none", rule.name),
                    rule: rule.name.clone(),
                    synth_fn: synth_name.clone(),
                    body: Expr::None(type_expr_to_core_ty(&f.ret_ty, core)),
                });
            }
            TypeExpr::Bool => {
                mutants.push(DegenerateMutantSpec {
                    name: format!("{}::const_true", rule.name),
                    rule: rule.name.clone(),
                    synth_fn: synth_name.clone(),
                    body: Expr::Bool(true, CoreTy::Bool),
                });
                mutants.push(DegenerateMutantSpec {
                    name: format!("{}::const_false", rule.name),
                    rule: rule.name.clone(),
                    synth_fn: synth_name.clone(),
                    body: Expr::Bool(false, CoreTy::Bool),
                });
            }
            _ => {}
        }
    }
    mutants
}

fn run_vacuity_mutations(
    verify_core: &CoreProgram,
    handler: &DiscoveredToolHandler,
    passing_laws: &[&PreparedLaw],
    passing_hoisted_names: &BTreeSet<&str>,
    limits: NormativeLimits,
) -> Vec<VacuityMutantOutcome> {
    let specs = collect_degenerate_mutants(verify_core, handler);
    let mut outcomes = Vec::with_capacity(specs.len());

    for spec in specs {
        let Ok(mutated_core) = verify_core.try_reseal(|d| {
            if let Some(target_fn) = d.fns.iter_mut().find(|f| f.name == spec.synth_fn) {
                target_fn.body = spec.body.clone();
            }
            d.decl_modules = DeclModules::default();
        }) else {
            outcomes.push(VacuityMutantOutcome {
                name: spec.name,
                rule: spec.rule,
                killed: false,
                killed_by: None,
            });
            continue;
        };

        let prepared = PreparedProgram::new(&mutated_core);
        let mut killed_by = None;
        for law in passing_laws {
            let badge = eval_cases_core(
                &prepared,
                &law.fn_name,
                &law.params,
                &law.cases,
                law.quantifier,
                law.exhaustive_domain,
                limits,
            );
            if badge.is_refuted() {
                killed_by = Some(format!("{}::{}", law.effect_display, law.law_name));
                break;
            }
        }

        if killed_by.is_none()
            && !passing_laws.is_empty()
            && z3_available()
            && let Ok(z3_rep) = prove_handler_effect_laws_with_z3(&mutated_core, &handler.info.handler)
            && let Some(refuted) = z3_rep.laws.iter().find(|l| {
                l.status == LawProofStatus::Refuted
                    && passing_hoisted_names.contains(l.name.as_str())
            })
        {
            killed_by = Some(refuted.name.clone());
        }

        outcomes.push(VacuityMutantOutcome {
            name: spec.name,
            rule: spec.rule,
            killed: killed_by.is_some(),
            killed_by,
        });
    }
    outcomes
}

fn prepare_native_target_core(
    verify_core: &CoreProgram,
    eligible_fn_names: &[&str],
) -> Result<Arc<CoreProgram>, String> {
    let any_span_of = verify_core
        .fns
        .iter()
        .any(|f| fn_uses_span_of(verify_core, &f.name));
    if any_span_of && !eligible_fn_names.is_empty() {
        let sliced = kayo_lang_eval::lang::ide_provider::slice_pure_for_native(verify_core)?;
        return Ok(Arc::new(sliced.into_owned()));
    }
    Ok(Arc::new(verify_core.clone()))
}

fn expr_contains_effect_hook(expr: &Expr, effects: &BTreeSet<String>) -> bool {
    if let Expr::QualCall {
        target: QualTarget::Hook { effect, .. },
        ..
    } = expr
        && effects.contains(effect)
    {
        return true;
    }
    let mut found = false;
    for_each_child(expr, &mut |child| {
        if !found && expr_contains_effect_hook(child, effects) {
            found = true;
        }
    });
    found
}

fn core_ty_to_type_expr(ty: &CoreTy) -> TypeExpr {
    match ty {
        CoreTy::Unit => TypeExpr::Unit,
        CoreTy::Bool => TypeExpr::Bool,
        CoreTy::Str => TypeExpr::Str,
        CoreTy::Bytes => TypeExpr::Bytes,
        CoreTy::Int(IntWidth::U8) => TypeExpr::U8,
        CoreTy::Int(IntWidth::U16) => TypeExpr::U16,
        CoreTy::Int(IntWidth::U32) => TypeExpr::U32,
        CoreTy::Int(IntWidth::U64) => TypeExpr::U64,
        CoreTy::Int(IntWidth::I64) => TypeExpr::I64,
        CoreTy::Int(IntWidth::U256) => TypeExpr::U256,
        CoreTy::Int(IntWidth::Int) => TypeExpr::Int,
        CoreTy::Float(FloatWidth::F32) => TypeExpr::F32,
        CoreTy::Float(FloatWidth::F64) => TypeExpr::F64,
        CoreTy::Pair(a, b) => TypeExpr::Tuple(
            Box::new(core_ty_to_type_expr(a)),
            Box::new(core_ty_to_type_expr(b)),
            false,
        ),
        CoreTy::List(inner) => TypeExpr::List(Box::new(core_ty_to_type_expr(inner))),
        CoreTy::Option(inner) => TypeExpr::Option(Box::new(core_ty_to_type_expr(inner))),
        CoreTy::Result(ok, err) => TypeExpr::Result(
            Box::new(core_ty_to_type_expr(ok)),
            Box::new(core_ty_to_type_expr(err)),
        ),
        CoreTy::Map(k, v) => TypeExpr::Map(
            Box::new(core_ty_to_type_expr(k)),
            Box::new(core_ty_to_type_expr(v)),
        ),
        CoreTy::Set(inner) => TypeExpr::Set(Box::new(core_ty_to_type_expr(inner))),
        CoreTy::Struct(name, args) | CoreTy::Enum(name, args) => {
            TypeExpr::Named(name.clone(), args.iter().map(core_ty_to_type_expr).collect())
        }
        CoreTy::MachineState(m)
        | CoreTy::Trace(m)
        | CoreTy::Step(m)
        | CoreTy::Tapes(m) => TypeExpr::Named(m.name.clone(), Vec::new()),
        CoreTy::TypeParam(name) => TypeExpr::Named(name.clone(), Vec::new()),
        CoreTy::Nat(expr) => TypeExpr::ConstNat(expr.clone()),
    }
}

fn collect_referenced_var_ids(expr: &Expr, out: &mut BTreeSet<u32>) {
    match expr {
        Expr::Var(var, _) => {
            out.insert(var.id);
        }
        Expr::Quantifier { list_id, pred, .. } => {
            out.insert(list_id.id);
            collect_referenced_var_ids(pred, out);
        }
        _ => {
            for_each_child(expr, &mut |child| collect_referenced_var_ids(child, out));
        }
    }
}

#[derive(Debug, Clone)]
enum StatefulPatMatch {
    Matched(Vec<(u32, TypeExpr, Val)>),
    NoMatch,
    Unsupported(String),
}

fn named_type_args(ty: &TypeExpr) -> &[TypeExpr] {
    match ty {
        TypeExpr::Named(_, args) => args.as_slice(),
        TypeExpr::MachineStates(inner, _) => named_type_args(inner),
        _ => &[],
    }
}

fn instantiate_type_with_args(
    ty: &TypeExpr,
    param_names: &[String],
    type_args: &[TypeExpr],
) -> Result<TypeExpr, String> {
    let mut out = ty.clone();
    if !param_names.is_empty() && param_names.len() == type_args.len() {
        kayo_lang_core::lang::resolve::substitute(&mut out, param_names, type_args)
            .map_err(|err| format!("type substitution failed: {err:?}"))?;
    }
    Ok(out)
}

fn resolve_ctor_tuple_types(
    core: &CoreProgram,
    enum_name: &str,
    owner: CtorOwner,
    variant: &str,
    scrutinee_ty: &TypeExpr,
) -> Result<Vec<TypeExpr>, String> {
    let type_args = named_type_args(scrutinee_ty);
    match owner {
        CtorOwner::Enum => {
            if let Some(en) = core.enums.iter().find(|e| e.name == enum_name) {
                let param_names = en.generic_param_names();
                let v = en.variants.iter().find(|v| v.name == variant).ok_or_else(|| {
                    format!("unknown variant `{enum_name}::{variant}` in stateful pattern")
                })?;
                return match &v.kind {
                    VariantKind::Unit => Ok(Vec::new()),
                    VariantKind::Tuple(tys) => tys
                        .iter()
                        .map(|t| instantiate_type_with_args(t, &param_names, type_args))
                        .collect(),
                    VariantKind::Struct(_) => Err(format!(
                        "variant `{enum_name}::{variant}` is a struct variant, not tuple"
                    )),
                };
            }
            Err(format!(
                "unknown enum `{enum_name}` for constructor pattern `{enum_name}::{variant}`"
            ))
        }
        CtorOwner::MachineState => {
            let m = core
                .machines
                .iter()
                .find(|m| m.name == enum_name)
                .ok_or_else(|| format!("unknown machine `{enum_name}` in stateful pattern"))?;
            let st = m.states.iter().find(|v| v.name == variant).ok_or_else(|| {
                format!("unknown state `{enum_name}::{variant}` in stateful pattern")
            })?;
            match &st.kind {
                VariantKind::Unit => Ok(Vec::new()),
                VariantKind::Tuple(tys) => Ok(tys.clone()),
                VariantKind::Struct(_) => Err(format!(
                    "state `{enum_name}::{variant}` is a struct variant, not tuple"
                )),
            }
        }
    }
}

fn resolve_ctor_struct_field_types(
    core: &CoreProgram,
    enum_name: &str,
    owner: CtorOwner,
    variant: &str,
    scrutinee_ty: &TypeExpr,
) -> Result<BTreeMap<String, TypeExpr>, String> {
    let type_args = named_type_args(scrutinee_ty);
    match owner {
        CtorOwner::Enum => {
            if let Some(en) = core.enums.iter().find(|e| e.name == enum_name) {
                let param_names = en.generic_param_names();
                let v = en.variants.iter().find(|v| v.name == variant).ok_or_else(|| {
                    format!("unknown variant `{enum_name}::{variant}` in stateful pattern")
                })?;
                let VariantKind::Struct(fields) = &v.kind else {
                    return Err(format!(
                        "variant `{enum_name}::{variant}` is not a struct variant"
                    ));
                };
                let mut out = BTreeMap::new();
                for f in fields {
                    let fty = instantiate_type_with_args(&f.ty, &param_names, type_args)?;
                    out.insert(f.name.clone(), fty);
                }
                return Ok(out);
            }
            Err(format!(
                "unknown enum `{enum_name}` for struct-variant pattern `{enum_name}::{variant}`"
            ))
        }
        CtorOwner::MachineState => {
            let m = core
                .machines
                .iter()
                .find(|m| m.name == enum_name)
                .ok_or_else(|| format!("unknown machine `{enum_name}` in stateful pattern"))?;
            let st = m.states.iter().find(|v| v.name == variant).ok_or_else(|| {
                format!("unknown state `{enum_name}::{variant}` in stateful pattern")
            })?;
            let VariantKind::Struct(fields) = &st.kind else {
                return Err(format!(
                    "state `{enum_name}::{variant}` is not a struct variant"
                ));
            };
            Ok(fields
                .iter()
                .map(|f| (f.name.clone(), f.ty.clone()))
                .collect())
        }
    }
}

fn resolve_struct_field_types(
    core: &CoreProgram,
    struct_name: &str,
    scrutinee_ty: &TypeExpr,
) -> Result<BTreeMap<String, TypeExpr>, String> {
    let st = core
        .structs
        .iter()
        .find(|s| s.name == struct_name)
        .ok_or_else(|| format!("unknown struct `{struct_name}` in stateful pattern"))?;
    let param_names = st.generic_param_names();
    let type_args = named_type_args(scrutinee_ty);
    let mut out = BTreeMap::new();
    for f in &st.fields {
        let fty = instantiate_type_with_args(&f.ty, &param_names, type_args)?;
        out.insert(f.name.clone(), fty);
    }
    Ok(out)
}

fn stateful_bits_carrier(val: &Val) -> Option<KayoU256> {
    match val {
        Val::Int(IntWidth::I64, raw) => {
            let bits = i64::try_from(*raw).ok()?.cast_unsigned();
            Some(KayoU256::from_u64(bits))
        }
        Val::Int(IntWidth::U8 | IntWidth::U16 | IntWidth::U32 | IntWidth::U64, raw) => {
            KayoU256::from_i128(*raw)
        }
        Val::U256(u) => Some(*u),
        _ => None,
    }
}

fn stateful_extract_bits(raw: KayoU256, shift: u32, width: u32) -> KayoU256 {
    let shifted = raw.shr(shift);
    if width >= 256 {
        shifted
    } else {
        shifted.bitand(KayoU256::ONE.shl(width).wrapping_sub(KayoU256::ONE))
    }
}

fn stateful_bits_field(bits: KayoU256, width: u32) -> Option<(TypeExpr, Val)> {
    match IntWidth::for_bit_width(width) {
        IntWidth::U8 => bits
            .to_i128()
            .map(|n| (TypeExpr::U8, Val::Int(IntWidth::U8, n))),
        IntWidth::U16 => bits
            .to_i128()
            .map(|n| (TypeExpr::U16, Val::Int(IntWidth::U16, n))),
        IntWidth::U32 => bits
            .to_i128()
            .map(|n| (TypeExpr::U32, Val::Int(IntWidth::U32, n))),
        IntWidth::U64 => bits
            .to_i128()
            .map(|n| (TypeExpr::U64, Val::Int(IntWidth::U64, n))),
        IntWidth::I64 => bits
            .to_i128()
            .map(|n| (TypeExpr::I64, Val::Int(IntWidth::I64, n))),
        IntWidth::U256 => Some((TypeExpr::U256, Val::U256(bits))),
        IntWidth::Int => Some((
            TypeExpr::Int,
            Val::Z(kayo_native_rt::KayoInt::from_words(bits.0)),
        )),
    }
}

fn match_stateful_field_pats(
    core: &CoreProgram,
    fps: &[FieldPat],
    field_vals: &BTreeMap<String, Val>,
    field_tys: &BTreeMap<String, TypeExpr>,
    env: &mut BTreeMap<u32, (TypeExpr, Val)>,
    added: &mut Vec<(u32, TypeExpr, Val)>,
) -> Result<bool, String> {
    for fp in fps {
        match fp {
            FieldPat::Rest => {}
            FieldPat::Named(fname, fpat) => {
                let Some(fval) = field_vals.get(fname) else {
                    return Ok(false);
                };
                let fty = field_tys.get(fname).ok_or_else(|| {
                    format!("missing type for field `{fname}` in stateful pattern")
                })?;
                if !match_stateful_pat_rec(core, fpat, fval, fty, env, added)? {
                    return Ok(false);
                }
            }
            FieldPat::Shorthand(var) => {
                let Some(fval) = field_vals.get(&var.name_hint) else {
                    return Ok(false);
                };
                let fty = field_tys.get(&var.name_hint).ok_or_else(|| {
                    format!(
                        "missing type for shorthand field `{}` in stateful pattern",
                        var.name_hint
                    )
                })?;
                env.insert(var.id, (fty.clone(), fval.clone()));
                added.push((var.id, fty.clone(), fval.clone()));
            }
        }
    }
    Ok(true)
}

fn val_matches_int_pat(n: i128, val: &Val) -> bool {
    match val {
        Val::Int(_, v) => n == *v,
        Val::Z(z) => *z == n.into(),
        Val::U256(u) => KayoU256::from_i128(n) == Some(*u),
        _ => false,
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive pattern matcher across every CorePat variant with no wildcard fallback"
)]
fn match_stateful_pat_rec(
    core: &CoreProgram,
    pat: &Pat,
    val: &Val,
    ty: &TypeExpr,
    env: &mut BTreeMap<u32, (TypeExpr, Val)>,
    added: &mut Vec<(u32, TypeExpr, Val)>,
) -> Result<bool, String> {
    match pat {
        Pat::Wild => Ok(true),
        Pat::None => Ok(matches!(val, Val::None)),
        Pat::Bool(b) => Ok(matches!(val, Val::Bool(v) if b == v)),
        Pat::Str(s) => Ok(matches!(val, Val::Str(v) if s == v.as_str())),
        Pat::Int(n) => Ok(val_matches_int_pat(*n, val)),
        Pat::BigZ(u) => Ok(matches!(val, Val::Z(m) if m == u)),
        Pat::U256(u) => Ok(matches!(val, Val::U256(m) if m == u)),
        Pat::Float(FloatWidth::F32, bits) => {
            Ok(matches!(val, Val::F32(x) if u64::from(x.to_bits()) == *bits))
        }
        Pat::Float(FloatWidth::F64, bits) => {
            Ok(matches!(val, Val::F64(x) if x.to_bits() == *bits))
        }
        Pat::Bind(var) => {
            env.insert(var.id, (ty.clone(), val.clone()));
            added.push((var.id, ty.clone(), val.clone()));
            Ok(true)
        }
        Pat::EqVar(var) => {
            Ok(env.get(&var.id).is_some_and(|(_, prev)| val_eq(prev, val)))
        }
        Pat::At(var, inner) => {
            if let Some((_, prev)) = env.get(&var.id) {
                if !val_eq(prev, val) {
                    return Ok(false);
                }
            } else {
                env.insert(var.id, (ty.clone(), val.clone()));
                added.push((var.id, ty.clone(), val.clone()));
            }
            match_stateful_pat_rec(core, inner, val, ty, env, added)
        }
        Pat::Or(a, b) => {
            let mut copy_env = env.clone();
            let mut copy_added = added.clone();
            if match_stateful_pat_rec(core, a, val, ty, &mut copy_env, &mut copy_added)? {
                *env = copy_env;
                *added = copy_added;
                Ok(true)
            } else {
                match_stateful_pat_rec(core, b, val, ty, env, added)
            }
        }
        Pat::Some(inner) => {
            let Val::Some(v) = val else {
                return Ok(false);
            };
            let TypeExpr::Option(inner_ty) = ty else {
                return Err(format!("expected Option type for Some pattern, got {ty:?}"));
            };
            match_stateful_pat_rec(core, inner, v, inner_ty, env, added)
        }
        Pat::Ok(inner) => {
            let Val::Ok(v) = val else {
                return Ok(false);
            };
            let TypeExpr::Result(inner_ty, _) = ty else {
                return Err(format!("expected Result type for Ok pattern, got {ty:?}"));
            };
            match_stateful_pat_rec(core, inner, v, inner_ty, env, added)
        }
        Pat::Err(inner) => {
            let Val::Err(v) = val else {
                return Ok(false);
            };
            let TypeExpr::Result(_, inner_ty) = ty else {
                return Err(format!("expected Result type for Err pattern, got {ty:?}"));
            };
            match_stateful_pat_rec(core, inner, v, inner_ty, env, added)
        }
        Pat::Tuple(pa, pb) => {
            let Val::Tuple(va, vb) = val else {
                return Ok(false);
            };
            let TypeExpr::Tuple(ta, tb, _) = ty else {
                return Err(format!("expected Tuple type for tuple pattern, got {ty:?}"));
            };
            if !match_stateful_pat_rec(core, pa, va, ta, env, added)? {
                return Ok(false);
            }
            match_stateful_pat_rec(core, pb, vb, tb, env, added)
        }
        Pat::Ctor {
            enum_name,
            owner,
            variant,
            args,
        } => {
            let Val::Ctor(cv) = val else {
                return Ok(false);
            };
            if cv.enum_name != *enum_name || cv.variant != *variant || args.len() != cv.args.len() {
                return Ok(false);
            }
            if args.is_empty() {
                return Ok(true);
            }
            let payload_tys = resolve_ctor_tuple_types(core, enum_name, *owner, variant, ty)?;
            if payload_tys.len() != args.len() {
                return Err(format!(
                    "constructor `{enum_name}::{variant}` arity mismatch: expected {}, got {}",
                    payload_tys.len(),
                    args.len()
                ));
            }
            for ((p, v), pty) in args.iter().zip(&cv.args).zip(&payload_tys) {
                if !match_stateful_pat_rec(core, p, v, pty, env, added)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Pat::CtorStruct {
            enum_name,
            owner,
            variant,
            fields,
        } => {
            let Val::CtorStruct(csv) = val else {
                return Ok(false);
            };
            if csv.enum_name != *enum_name || csv.variant != *variant {
                return Ok(false);
            }
            let field_tys = resolve_ctor_struct_field_types(core, enum_name, *owner, variant, ty)?;
            match_stateful_field_pats(core, fields, &csv.fields, &field_tys, env, added)
        }
        Pat::Struct { name, fields } => {
            let Val::Struct(sv) = val else {
                return Ok(false);
            };
            if name.as_deref().is_some_and(|n| n != sv.name) {
                return Ok(false);
            }
            let field_tys = resolve_struct_field_types(core, &sv.name, ty)?;
            match_stateful_field_pats(core, fields, &sv.fields, &field_tys, env, added)
        }
        Pat::Bits(bfs) => {
            let Some(raw) = stateful_bits_carrier(val) else {
                return Ok(false);
            };
            let total: u32 = bfs
                .iter()
                .map(|b| match b {
                    BitField::Lit { width, .. } | BitField::Var { width, .. } => *width,
                })
                .sum();
            let mut rem = total;
            for bf in bfs {
                match bf {
                    BitField::Lit { value, width } => {
                        rem = rem.saturating_sub(*width);
                        if KayoU256::from_i128(*value)
                            != Some(stateful_extract_bits(raw, rem, *width))
                        {
                            return Ok(false);
                        }
                    }
                    BitField::Var { name, width } => {
                        rem = rem.saturating_sub(*width);
                        let Some((fty, fval)) =
                            stateful_bits_field(stateful_extract_bits(raw, rem, *width), *width)
                        else {
                            return Ok(false);
                        };
                        if let Some((_, prev)) = env.get(&name.id) {
                            if !val_eq(prev, &fval) {
                                return Ok(false);
                            }
                        } else {
                            env.insert(name.id, (fty.clone(), fval.clone()));
                            added.push((name.id, fty, fval));
                        }
                    }
                }
            }
            Ok(true)
        }
        Pat::ListEmpty => Ok(matches!(val, Val::List(vs) if vs.is_empty())),
        Pat::ListSingle(inner) => {
            let Val::List(vs) = val else {
                return Ok(false);
            };
            if vs.len() != 1 {
                return Ok(false);
            }
            let (TypeExpr::List(elem_ty) | TypeExpr::Trace(elem_ty)) = ty else {
                return Err(format!("expected List type for ListSingle pattern, got {ty:?}"));
            };
            match_stateful_pat_rec(core, inner, &vs[0], elem_ty, env, added)
        }
        Pat::ListCons { head, tail } => {
            let Val::List(vs) = val else {
                return Ok(false);
            };
            if vs.is_empty() {
                return Ok(false);
            }
            let (TypeExpr::List(elem_ty) | TypeExpr::Trace(elem_ty)) = ty else {
                return Err(format!("expected List type for ListCons pattern, got {ty:?}"));
            };
            if !match_stateful_pat_rec(core, head, &vs[0], elem_ty, env, added)? {
                return Ok(false);
            }
            let rest = Val::List(vs.tail_from(1));
            match_stateful_pat_rec(core, tail, &rest, ty, env, added)
        }
    }
}

fn match_stateful_pat(
    core: &CoreProgram,
    pat: &Pat,
    val: &Val,
    ty: &TypeExpr,
    env: &BTreeMap<u32, (TypeExpr, Val)>,
) -> StatefulPatMatch {
    let mut local = env.clone();
    let mut added = Vec::new();
    match match_stateful_pat_rec(core, pat, val, ty, &mut local, &mut added) {
        Ok(true) => StatefulPatMatch::Matched(added),
        Ok(false) => StatefulPatMatch::NoMatch,
        Err(reason) => StatefulPatMatch::Unsupported(reason),
    }
}

struct StatefulLawEvaluator<'a> {
    handler: &'a DiscoveredToolHandler,
    implemented_effects: &'a BTreeSet<String>,
    limits: NormativeLimits,
    next_tmp_id: u32,
    cur_tapes: Option<BTreeMap<String, Val>>,
    cur_state: Option<Val>,
}

impl<'a> StatefulLawEvaluator<'a> {
    const fn new(
        handler: &'a DiscoveredToolHandler,
        implemented_effects: &'a BTreeSet<String>,
        limits: NormativeLimits,
    ) -> Self {
        Self {
            handler,
            implemented_effects,
            limits,
            next_tmp_id: 1_000_000,
            cur_tapes: None,
            cur_state: None,
        }
    }

    fn reset_state(&mut self) {
        self.cur_tapes = None;
        self.cur_state = None;
    }

    const fn alloc_tmp_var(&mut self) -> VarId {
        let id = self.next_tmp_id;
        self.next_tmp_id = self.next_tmp_id.saturating_add(1);
        VarId {
            id,
            name_hint: String::new(),
        }
    }

    fn eval_pure_expr(
        &self,
        expr: &Expr,
        env: &BTreeMap<u32, (TypeExpr, Val)>,
    ) -> EvalOutcome {
        match expr {
            Expr::Unit(_) => return EvalOutcome::Finished(Val::Unit),
            Expr::Bool(b, _) => return EvalOutcome::Finished(Val::Bool(*b)),
            Expr::Str(s, _) => return EvalOutcome::Finished(Val::str(s.clone())),
            Expr::None(_) => return EvalOutcome::Finished(Val::None),
            Expr::Var(var, _) => {
                if let Some((_, val)) = env.get(&var.id) {
                    return EvalOutcome::Finished(val.clone());
                }
            }
            _ => {}
        }

        let mut referenced = BTreeSet::new();
        collect_referenced_var_ids(expr, &mut referenced);
        let mut params = Vec::new();
        let mut args = Vec::new();
        for id in referenced {
            if let Some((ty, val)) = env.get(&id) {
                params.push(Param {
                    name: format!("__v{id}"),
                    id,
                    ty: ty.clone(),
                });
                args.push(val.clone());
            }
        }
        let fn_name = "__kayo_stateful_law_chunk".to_owned();
        let decl = FnDecl {
            name: fn_name.clone(),
            origin: FnOrigin::Synthesized,
            generic_params: Vec::new(),
            is_transparent: false,
            is_partial: false,
            decreases: None,
            decreases_owner: None,
            requires: None,
            params,
            ret_ty: core_ty_to_type_expr(expr.ty()),
            body: expr.clone(),
            type_refs: BTreeSet::new(),
        };
        let scratch = match build_verify_core(&self.handler.core, vec![decl]) {
            Ok(c) => c,
            Err(err) => {
                return EvalOutcome::Incomplete {
                    reason: format!("internal scratch rebuild failed: {err}"),
                };
            }
        };
        PreparedProgram::new(&scratch).eval_fn(&fn_name, args, self.limits)
    }

    #[expect(
        clippy::too_many_lines,
        clippy::large_stack_frames,
        reason = "evaluates effect laws containing stateful handler calls across CoreExpr forms"
    )]
    fn eval_expr(
        &mut self,
        expr: &Expr,
        env: &BTreeMap<u32, (TypeExpr, Val)>,
    ) -> EvalOutcome {
        if !expr_contains_effect_hook(expr, self.implemented_effects) {
            return self.eval_pure_expr(expr, env);
        }

        match expr {
            Expr::QualCall {
                target: QualTarget::Hook { effect, op },
                args,
                ..
            } if self.implemented_effects.contains(effect) => {
                let mut arg_vals = Vec::new();
                if let Some(arg_exprs) = args {
                    for arg_expr in arg_exprs {
                        match self.eval_expr(arg_expr, env) {
                            EvalOutcome::Finished(v) => arg_vals.push(v),
                            other => return other,
                        }
                    }
                }
                match call_stateful_tool_rule_core(
                    &self.handler.core,
                    &self.handler.info,
                    op,
                    &arg_vals,
                    self.cur_tapes.clone(),
                    self.cur_state.clone(),
                    self.limits,
                ) {
                    Ok(res) => {
                        self.cur_tapes = Some(res.next_tapes);
                        self.cur_state = Some(res.next_state);
                        EvalOutcome::Finished(res.returned)
                    }
                    Err(LangError::Refusal {
                        code: "tool-eval-incomplete",
                        message,
                        ..
                    }) => EvalOutcome::Incomplete { reason: message },
                    Err(LangError::Refusal {
                        code: "tool-eval-soundness-fault",
                        message,
                        ..
                    }) => EvalOutcome::SoundnessFault { reason: message },
                    Err(err) => EvalOutcome::Refused(err.to_string()),
                }
            }
            Expr::Binary {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } => match self.eval_expr(lhs, env) {
                EvalOutcome::Finished(Val::Bool(false)) => EvalOutcome::Finished(Val::Bool(false)),
                EvalOutcome::Finished(Val::Bool(true)) => self.eval_expr(rhs, env),
                EvalOutcome::Finished(other) => {
                    EvalOutcome::Refused(format!("non-Bool lhs in &&: {}", val_to_json(&other)))
                }
                other => other,
            },
            Expr::Binary {
                op: BinOp::Or,
                lhs,
                rhs,
                ..
            } => match self.eval_expr(lhs, env) {
                EvalOutcome::Finished(Val::Bool(true)) => EvalOutcome::Finished(Val::Bool(true)),
                EvalOutcome::Finished(Val::Bool(false)) => self.eval_expr(rhs, env),
                EvalOutcome::Finished(other) => {
                    EvalOutcome::Refused(format!("non-Bool lhs in ||: {}", val_to_json(&other)))
                }
                other => other,
            },
            Expr::Binary {
                op: BinOp::Implies,
                lhs,
                rhs,
                ..
            } => match self.eval_expr(lhs, env) {
                EvalOutcome::Finished(Val::Bool(false)) => EvalOutcome::Finished(Val::Bool(true)),
                EvalOutcome::Finished(Val::Bool(true)) => self.eval_expr(rhs, env),
                EvalOutcome::Finished(other) => {
                    EvalOutcome::Refused(format!("non-Bool lhs in ==>: {}", val_to_json(&other)))
                }
                other => other,
            },
            Expr::Binary {
                op,
                lhs,
                rhs,
                mode,
                result_ty,
            } => {
                let lv = match self.eval_expr(lhs, env) {
                    EvalOutcome::Finished(v) => v,
                    other => return other,
                };
                let rv = match self.eval_expr(rhs, env) {
                    EvalOutcome::Finished(v) => v,
                    other => return other,
                };
                let tl = self.alloc_tmp_var();
                let tr = self.alloc_tmp_var();
                let mut local = env.clone();
                local.insert(tl.id, (core_ty_to_type_expr(lhs.ty()), lv));
                local.insert(tr.id, (core_ty_to_type_expr(rhs.ty()), rv));
                let synth = Expr::Binary {
                    op: *op,
                    lhs: Box::new(Expr::Var(tl, lhs.ty().clone())),
                    rhs: Box::new(Expr::Var(tr, rhs.ty().clone())),
                    mode: *mode,
                    result_ty: result_ty.clone(),
                };
                self.eval_pure_expr(&synth, &local)
            }
            Expr::Unary {
                op,
                expr: inner,
                result_ty,
            } => {
                let iv = match self.eval_expr(inner, env) {
                    EvalOutcome::Finished(v) => v,
                    other => return other,
                };
                let ti = self.alloc_tmp_var();
                let mut local = env.clone();
                local.insert(ti.id, (core_ty_to_type_expr(inner.ty()), iv));
                let synth = Expr::Unary {
                    op: *op,
                    expr: Box::new(Expr::Var(ti, inner.ty().clone())),
                    result_ty: result_ty.clone(),
                };
                self.eval_pure_expr(&synth, &local)
            }
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } => match self.eval_expr(cond, env) {
                EvalOutcome::Finished(Val::Bool(true)) => self.eval_expr(then_br, env),
                EvalOutcome::Finished(Val::Bool(false)) => self.eval_expr(else_br, env),
                EvalOutcome::Finished(other) => {
                    EvalOutcome::Refused(format!("non-Bool if condition: {}", val_to_json(&other)))
                }
                other => other,
            },
            Expr::Let {
                pat,
                ty,
                value,
                body,
                result_ty,
            } => {
                let val = match self.eval_expr(value, env) {
                    EvalOutcome::Finished(v) => v,
                    other => return other,
                };
                let val_ty = ty
                    .as_deref()
                    .cloned()
                    .unwrap_or_else(|| core_ty_to_type_expr(value.ty()));
                if !expr_contains_effect_hook(body, self.implemented_effects) {
                    let tv = self.alloc_tmp_var();
                    let mut local = env.clone();
                    local.insert(tv.id, (val_ty, val));
                    let synth = Expr::Let {
                        pat: pat.clone(),
                        ty: ty.clone(),
                        value: Box::new(Expr::Var(tv, value.ty().clone())),
                        body: body.clone(),
                        result_ty: result_ty.clone(),
                    };
                    return self.eval_pure_expr(&synth, &local);
                }
                match match_stateful_pat(&self.handler.core, pat, &val, &val_ty, env) {
                    StatefulPatMatch::Matched(added) => {
                        let mut local = env.clone();
                        for (id, bty, bval) in added {
                            local.insert(id, (bty, bval));
                        }
                        self.eval_expr(body, &local)
                    }
                    StatefulPatMatch::NoMatch => {
                        EvalOutcome::Refused("let pattern did not match".to_owned())
                    }
                    StatefulPatMatch::Unsupported(reason) => EvalOutcome::Incomplete { reason },
                }
            }
            Expr::Match {
                scrutinee,
                arms,
                result_ty,
                site,
            } => {
                let sv = match self.eval_expr(scrutinee, env) {
                    EvalOutcome::Finished(v) => v,
                    other => return other,
                };
                let scr_ty = core_ty_to_type_expr(scrutinee.ty());
                if !arms
                    .iter()
                    .any(|(_, b)| expr_contains_effect_hook(b, self.implemented_effects))
                {
                    let ts = self.alloc_tmp_var();
                    let mut local = env.clone();
                    local.insert(ts.id, (scr_ty, sv));
                    let synth = Expr::Match {
                        scrutinee: Box::new(Expr::Var(ts, scrutinee.ty().clone())),
                        arms: arms.clone(),
                        result_ty: result_ty.clone(),
                        site: *site,
                    };
                    return self.eval_pure_expr(&synth, &local);
                }
                for (pat, arm_body) in arms {
                    match match_stateful_pat(&self.handler.core, pat, &sv, &scr_ty, env) {
                        StatefulPatMatch::Matched(added) => {
                            let mut local = env.clone();
                            for (id, bty, bval) in added {
                                local.insert(id, (bty, bval));
                            }
                            return self.eval_expr(arm_body, &local);
                        }
                        StatefulPatMatch::NoMatch => {}
                        StatefulPatMatch::Unsupported(reason) => {
                            return EvalOutcome::Incomplete { reason };
                        }
                    }
                }
                EvalOutcome::Refused("non-exhaustive match in stateful effect law".to_owned())
            }
            Expr::Quantifier {
                universal,
                var,
                list_id,
                pred,
                ..
            } => {
                let Some((list_ty, list_val)) = env.get(&list_id.id) else {
                    return EvalOutcome::Refused(format!(
                        "unbound quantified list `{}`",
                        list_id.name_hint
                    ));
                };
                let elem_ty = match list_ty {
                    TypeExpr::List(inner) | TypeExpr::Set(inner) | TypeExpr::Trace(inner) => {
                        inner.as_ref().clone()
                    }
                    other => other.clone(),
                };
                let items: Vec<Val> = match list_val {
                    Val::List(xs) => xs.iter().cloned().collect(),
                    Val::Set(xs) => xs.iter().cloned().collect(),
                    other => {
                        return EvalOutcome::Refused(format!(
                            "quantified collection is not a list/set: {}",
                            val_to_json(other)
                        ));
                    }
                };
                for item in items {
                    let mut local = env.clone();
                    local.insert(var.id, (elem_ty.clone(), item));
                    match self.eval_expr(pred, &local) {
                        EvalOutcome::Finished(Val::Bool(b)) => {
                            if *universal && !b {
                                return EvalOutcome::Finished(Val::Bool(false));
                            }
                            if !*universal && b {
                                return EvalOutcome::Finished(Val::Bool(true));
                            }
                        }
                        EvalOutcome::Finished(other) => {
                            return EvalOutcome::Refused(format!(
                                "quantifier body returned non-Bool: {}",
                                val_to_json(&other)
                            ));
                        }
                        other => return other,
                    }
                }
                EvalOutcome::Finished(Val::Bool(*universal))
            }
            Expr::Call {
                generic_args,
                builtin,
                target,
                callee,
                args,
                result_ty,
            } => {
                let mut local = env.clone();
                let mut new_args = Vec::with_capacity(args.len());
                for a in args {
                    let v = match self.eval_expr(a, env) {
                        EvalOutcome::Finished(v) => v,
                        other => return other,
                    };
                    let tv = self.alloc_tmp_var();
                    local.insert(tv.id, (core_ty_to_type_expr(a.ty()), v));
                    new_args.push(Expr::Var(tv, a.ty().clone()));
                }
                let synth = Expr::Call {
                    generic_args: generic_args.clone(),
                    builtin: *builtin,
                    target: target.clone(),
                    callee: callee.clone(),
                    args: new_args,
                    result_ty: result_ty.clone(),
                };
                self.eval_pure_expr(&synth, &local)
            }
            Expr::QualCall {
                ns,
                owner,
                op,
                builtin,
                target,
                args,
                result_ty,
            } => {
                let mut local = env.clone();
                let new_args = match args {
                    Some(arg_exprs) => {
                        let mut vars = Vec::with_capacity(arg_exprs.len());
                        for a in arg_exprs {
                            let v = match self.eval_expr(a, env) {
                                EvalOutcome::Finished(v) => v,
                                other => return other,
                            };
                            let tv = self.alloc_tmp_var();
                            local.insert(tv.id, (core_ty_to_type_expr(a.ty()), v));
                            vars.push(Expr::Var(tv, a.ty().clone()));
                        }
                        Some(vars)
                    }
                    None => None,
                };
                let synth = Expr::QualCall {
                    ns: ns.clone(),
                    owner: *owner,
                    op: op.clone(),
                    builtin: *builtin,
                    target: target.clone(),
                    args: new_args,
                    result_ty: result_ty.clone(),
                };
                self.eval_pure_expr(&synth, &local)
            }
            Expr::Field {
                base,
                field,
                result_ty,
            } => {
                let bv = match self.eval_expr(base, env) {
                    EvalOutcome::Finished(v) => v,
                    other => return other,
                };
                let tb = self.alloc_tmp_var();
                let mut local = env.clone();
                local.insert(tb.id, (core_ty_to_type_expr(base.ty()), bv));
                let synth = Expr::Field {
                    base: Box::new(Expr::Var(tb, base.ty().clone())),
                    field: field.clone(),
                    result_ty: result_ty.clone(),
                };
                self.eval_pure_expr(&synth, &local)
            }
            Expr::IsPat {
                expr: inner,
                pat,
                result_ty,
            } => {
                let iv = match self.eval_expr(inner, env) {
                    EvalOutcome::Finished(v) => v,
                    other => return other,
                };
                let ti = self.alloc_tmp_var();
                let mut local = env.clone();
                local.insert(ti.id, (core_ty_to_type_expr(inner.ty()), iv));
                let synth = Expr::IsPat {
                    expr: Box::new(Expr::Var(ti, inner.ty().clone())),
                    pat: pat.clone(),
                    result_ty: result_ty.clone(),
                };
                self.eval_pure_expr(&synth, &local)
            }
            Expr::Some(inner, result_ty) => {
                let iv = match self.eval_expr(inner, env) {
                    EvalOutcome::Finished(v) => v,
                    other => return other,
                };
                let _ = result_ty;
                EvalOutcome::Finished(Val::Some(Box::new(iv)))
            }
            Expr::Ok(inner, _) => {
                let iv = match self.eval_expr(inner, env) {
                    EvalOutcome::Finished(v) => v,
                    other => return other,
                };
                EvalOutcome::Finished(Val::Ok(Box::new(iv)))
            }
            Expr::Err(inner, _) => {
                let iv = match self.eval_expr(inner, env) {
                    EvalOutcome::Finished(v) => v,
                    other => return other,
                };
                EvalOutcome::Finished(Val::Err(Box::new(iv)))
            }
            Expr::Tuple(a, b, _) => {
                let av = match self.eval_expr(a, env) {
                    EvalOutcome::Finished(v) => v,
                    other => return other,
                };
                let bv = match self.eval_expr(b, env) {
                    EvalOutcome::Finished(v) => v,
                    other => return other,
                };
                EvalOutcome::Finished(Val::Tuple(Box::new(av), Box::new(bv)))
            }
            Expr::List(items, _) => {
                let mut vals = Vec::with_capacity(items.len());
                for item in items {
                    match self.eval_expr(item, env) {
                        EvalOutcome::Finished(v) => vals.push(v),
                        other => return other,
                    }
                }
                EvalOutcome::Finished(Val::List(vals.into()))
            }
            _ => EvalOutcome::Incomplete {
                reason: "unsupported expression form wrapping stateful effect call".to_owned(),
            },
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn substitute_core_ty(ty: &mut CoreTy, map: &BTreeMap<String, CoreTy>) {
    use kayo_lang_core::lang::core_ir::CoreGenericArg;
    if map.is_empty() {
        return;
    }
    match ty {
        CoreTy::TypeParam(name) => {
            if let Some(replacement) = map.get(name) {
                *ty = replacement.clone();
            }
        }
        CoreTy::Struct(name, args) if args.is_empty() => {
            if let Some(replacement) = map.get(name) {
                *ty = replacement.clone();
            }
        }
        CoreTy::Struct(_, args) | CoreTy::Enum(_, args) => {
            for a in args {
                substitute_core_ty(a, map);
            }
        }
        CoreTy::List(inner) | CoreTy::Option(inner) | CoreTy::Set(inner) => {
            substitute_core_ty(inner, map);
        }
        CoreTy::Pair(a, b) | CoreTy::Result(a, b) | CoreTy::Map(a, b) => {
            substitute_core_ty(a, map);
            substitute_core_ty(b, map);
        }
        CoreTy::MachineState(mref)
        | CoreTy::Trace(mref)
        | CoreTy::Step(mref)
        | CoreTy::Tapes(mref) => {
            for a in &mut mref.args {
                if let CoreGenericArg::Type(t) = a {
                    substitute_core_ty(t, map);
                }
            }
        }
        CoreTy::Unit
        | CoreTy::Bool
        | CoreTy::Str
        | CoreTy::Bytes
        | CoreTy::Int(_)
        | CoreTy::Float(_)
        | CoreTy::Nat(_) => {}
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive CoreExpr generic type substitution across all expression variants"
)]
#[deny(clippy::wildcard_enum_match_arm)]
fn substitute_expr_types(
    expr: &mut Expr,
    ty_params: &[String],
    ty_args: &[TypeExpr],
    core_ty_map: &BTreeMap<String, CoreTy>,
) -> Result<(), LangError> {
    use kayo_lang_core::lang::core_ir::{CoreGenericArg, QueryClause};
    match expr {
        Expr::Unit(ty)
        | Expr::Int(_, ty)
        | Expr::BigInt(_, ty)
        | Expr::Float(_, _, ty)
        | Expr::Bool(_, ty)
        | Expr::Str(_, ty)
        | Expr::Var(_, ty)
        | Expr::Const(_, ty)
        | Expr::ConstParam { ty, .. }
        | Expr::None(ty) => substitute_core_ty(ty, core_ty_map),
        Expr::Coerce {
            value, result_ty, ..
        } => {
            substitute_expr_types(value, ty_params, ty_args, core_ty_map)?;
            substitute_core_ty(result_ty, core_ty_map);
        }
        Expr::Tuple(a, b, ty) => {
            substitute_expr_types(a, ty_params, ty_args, core_ty_map)?;
            substitute_expr_types(b, ty_params, ty_args, core_ty_map)?;
            substitute_core_ty(ty, core_ty_map);
        }
        Expr::Quantifier {
            pred, result_ty, ..
        } => {
            substitute_expr_types(pred, ty_params, ty_args, core_ty_map)?;
            substitute_core_ty(result_ty, core_ty_map);
        }
        Expr::Some(inner, ty)
        | Expr::Ok(inner, ty)
        | Expr::Err(inner, ty)
        | Expr::Try(inner, _, ty)
        | Expr::Field {
            base: inner,
            result_ty: ty,
            ..
        }
        | Expr::Unary {
            expr: inner,
            result_ty: ty,
            ..
        }
        | Expr::IsPat {
            expr: inner,
            result_ty: ty,
            ..
        } => {
            substitute_expr_types(inner, ty_params, ty_args, core_ty_map)?;
            substitute_core_ty(ty, core_ty_map);
        }
        Expr::MachineInit {
            generic_args,
            fields,
            hook_binds,
            result_ty,
            ..
        } => {
            for a in generic_args {
                if let CoreGenericArg::Type(t) = a {
                    substitute_core_ty(t, core_ty_map);
                }
            }
            for (_, v) in fields {
                substitute_expr_types(v, ty_params, ty_args, core_ty_map)?;
            }
            for hb in hook_binds {
                for a in &mut hb.args {
                    substitute_expr_types(a, ty_params, ty_args, core_ty_map)?;
                }
                substitute_expr_types(&mut hb.result, ty_params, ty_args, core_ty_map)?;
            }
            substitute_core_ty(result_ty, core_ty_map);
        }
        Expr::MachineRun {
            generic_args,
            fields,
            handle_arms,
            hook_binds,
            result_ty,
            ..
        } => {
            for a in generic_args {
                if let CoreGenericArg::Type(t) = a {
                    substitute_core_ty(t, core_ty_map);
                }
            }
            for (_, v) in fields {
                substitute_expr_types(v, ty_params, ty_args, core_ty_map)?;
            }
            for arm in handle_arms {
                substitute_expr_types(&mut arm.arg, ty_params, ty_args, core_ty_map)?;
            }
            for hb in hook_binds {
                for a in &mut hb.args {
                    substitute_expr_types(a, ty_params, ty_args, core_ty_map)?;
                }
                substitute_expr_types(&mut hb.result, ty_params, ty_args, core_ty_map)?;
            }
            substitute_core_ty(result_ty, core_ty_map);
        }
        Expr::ListFold {
            list,
            init,
            body,
            result_ty,
            ..
        } => {
            substitute_expr_types(list, ty_params, ty_args, core_ty_map)?;
            substitute_expr_types(init, ty_params, ty_args, core_ty_map)?;
            substitute_expr_types(body, ty_params, ty_args, core_ty_map)?;
            substitute_core_ty(result_ty, core_ty_map);
        }
        Expr::QualCall {
            args, result_ty, ..
        } => {
            if let Some(arg_list) = args.as_mut() {
                for a in arg_list {
                    substitute_expr_types(a, ty_params, ty_args, core_ty_map)?;
                }
            }
            substitute_core_ty(result_ty, core_ty_map);
        }
        Expr::CtorStruct {
            fields, result_ty, ..
        } => {
            for (_, v) in fields {
                substitute_expr_types(v, ty_params, ty_args, core_ty_map)?;
            }
            substitute_core_ty(result_ty, core_ty_map);
        }
        Expr::StructLit {
            base,
            fields,
            result_ty,
            ..
        } => {
            if let Some(b) = base {
                substitute_expr_types(b, ty_params, ty_args, core_ty_map)?;
            }
            for (_, v) in fields {
                substitute_expr_types(v, ty_params, ty_args, core_ty_map)?;
            }
            substitute_core_ty(result_ty, core_ty_map);
        }
        Expr::List(items, ty) => {
            for item in items {
                substitute_expr_types(item, ty_params, ty_args, core_ty_map)?;
            }
            substitute_core_ty(ty, core_ty_map);
        }
        Expr::ListCons {
            head,
            tail,
            result_ty,
        } => {
            substitute_expr_types(head, ty_params, ty_args, core_ty_map)?;
            substitute_expr_types(tail, ty_params, ty_args, core_ty_map)?;
            substitute_core_ty(result_ty, core_ty_map);
        }
        Expr::Call {
            generic_args,
            args,
            result_ty,
            ..
        } => {
            for a in generic_args {
                if let CoreGenericArg::Type(t) = a {
                    substitute_core_ty(t, core_ty_map);
                }
            }
            for a in args {
                substitute_expr_types(a, ty_params, ty_args, core_ty_map)?;
            }
            substitute_core_ty(result_ty, core_ty_map);
        }
        Expr::MethodCall {
            base,
            args,
            result_ty,
            ..
        } => {
            substitute_expr_types(base, ty_params, ty_args, core_ty_map)?;
            for a in args {
                substitute_expr_types(a, ty_params, ty_args, core_ty_map)?;
            }
            substitute_core_ty(result_ty, core_ty_map);
        }
        Expr::Assert {
            cond,
            rest,
            result_ty,
        } => {
            substitute_expr_types(cond, ty_params, ty_args, core_ty_map)?;
            if let Some(r) = rest {
                substitute_expr_types(r, ty_params, ty_args, core_ty_map)?;
            }
            substitute_core_ty(result_ty, core_ty_map);
        }
        Expr::Let {
            ty,
            value,
            body,
            result_ty,
            ..
        } => {
            if let Some(ann) = ty
                && !ty_params.is_empty()
            {
                kayo_lang_core::lang::resolve::substitute(ann, ty_params, ty_args)
                    .map_err(|e| e.at(Span::default()))?;
            }
            substitute_expr_types(value, ty_params, ty_args, core_ty_map)?;
            substitute_expr_types(body, ty_params, ty_args, core_ty_map)?;
            substitute_core_ty(result_ty, core_ty_map);
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            result_ty,
            ..
        } => {
            substitute_expr_types(cond, ty_params, ty_args, core_ty_map)?;
            substitute_expr_types(then_br, ty_params, ty_args, core_ty_map)?;
            substitute_expr_types(else_br, ty_params, ty_args, core_ty_map)?;
            substitute_core_ty(result_ty, core_ty_map);
        }
        Expr::Match {
            scrutinee,
            arms,
            result_ty,
            ..
        } => {
            substitute_expr_types(scrutinee, ty_params, ty_args, core_ty_map)?;
            for (_, arm_body) in arms {
                substitute_expr_types(arm_body, ty_params, ty_args, core_ty_map)?;
            }
            substitute_core_ty(result_ty, core_ty_map);
        }
        Expr::TemporalMatch {
            trace,
            clauses,
            then_br,
            else_br,
            result_ty,
            ..
        } => {
            substitute_expr_types(trace, ty_params, ty_args, core_ty_map)?;
            for clause in clauses {
                match clause {
                    QueryClause::Requires(e) | QueryClause::Let(_, e) => {
                        substitute_expr_types(e, ty_params, ty_args, core_ty_map)?;
                    }
                    QueryClause::RequiresForall { pred, .. } => {
                        substitute_expr_types(pred, ty_params, ty_args, core_ty_map)?;
                    }
                }
            }
            substitute_expr_types(then_br, ty_params, ty_args, core_ty_map)?;
            substitute_expr_types(else_br, ty_params, ty_args, core_ty_map)?;
            substitute_core_ty(result_ty, core_ty_map);
        }
        Expr::Binary {
            lhs,
            rhs,
            result_ty,
            ..
        } => {
            substitute_expr_types(lhs, ty_params, ty_args, core_ty_map)?;
            substitute_expr_types(rhs, ty_params, ty_args, core_ty_map)?;
            substitute_core_ty(result_ty, core_ty_map);
        }
    }
    Ok(())
}

struct StatefulLawCtx<'a> {
    handler: &'a DiscoveredToolHandler,
    implemented_effects: &'a BTreeSet<String>,
    grammar_strings: &'a [String],
    config: &'a ToolVerifyConfig,
}

fn format_stateful_counterexample(
    prefix_calls: &[String],
    params: &[Param],
    args: &[Val],
) -> String {
    let args_str = format_args_counterexample(params, args);
    if prefix_calls.is_empty() {
        args_str
    } else {
        format!("after [{}]: {args_str}", prefix_calls.join("; "))
    }
}

fn drive_stateful_prefix(
    ctx: &StatefulLawCtx<'_>,
    evaluator: &mut StatefulLawEvaluator<'_>,
    callable_rules: &[(&str, Vec<TypeExpr>)],
    prefix_len: usize,
    case_idx: usize,
    prefix_rng: &mut SplitMix64,
    prefix_type_gen: &mut TypeGen<'_>,
) -> Vec<String> {
    let mut prefix_calls = Vec::new();
    if prefix_len == 0 || callable_rules.is_empty() {
        return prefix_calls;
    }
    for step in 0..prefix_len {
        let start = prefix_rng.next_usize(callable_rules.len());
        let mut fired = false;
        for offset in 0..callable_rules.len() {
            let (rule_name, param_tys) = &callable_rules[(start + offset) % callable_rules.len()];
            let rule_args: Vec<Val> = param_tys
                .iter()
                .enumerate()
                .map(|(pidx, pty)| {
                    prefix_type_gen.gen_val(pty, case_idx.wrapping_add(step).wrapping_add(pidx), 0)
                })
                .collect();
            if let Ok(res) = call_stateful_tool_rule_core(
                &ctx.handler.core,
                &ctx.handler.info,
                rule_name,
                &rule_args,
                evaluator.cur_tapes.clone(),
                evaluator.cur_state.clone(),
                ctx.config.limits,
            ) {
                evaluator.cur_tapes = Some(res.next_tapes);
                evaluator.cur_state = Some(res.next_state);
                let rendered_args = rule_args
                    .iter()
                    .map(|v| val_to_json(v).to_string())
                    .collect::<Vec<_>>()
                    .join(", ");
                prefix_calls.push(format!("{rule_name}({rendered_args})"));
                fired = true;
                break;
            }
        }
        if !fired {
            break;
        }
    }
    prefix_calls
}

fn collect_callable_handler_rules<'a>(
    core: &'a CoreProgram,
    handler_name: &str,
) -> Vec<(&'a str, Vec<TypeExpr>)> {
    core.machines
        .iter()
        .find(|m| m.name == handler_name)
        .map(|m| {
            m.rules
                .iter()
                .filter(|r| r.else_of.is_none() && !r.is_autonomous())
                .map(|r| {
                    let tys = r
                        .input
                        .iter()
                        .chain(&r.extra_inputs)
                        .map(|(_, ty)| ty.clone())
                        .collect();
                    (r.name.as_str(), tys)
                })
                .collect()
        })
        .unwrap_or_default()
}

fn instantiate_stateful_law_body(
    core: &CoreProgram,
    law: &LawDecl,
    ty_params: &[String],
    ty_args: &[TypeExpr],
) -> Result<(Vec<Param>, Expr), String> {
    let (mut params, mut body) = match &law.body {
        LawBody::Expr(body) => (Vec::new(), body.clone()),
        LawBody::ForallVal { params, body } => (params.clone(), body.clone()),
        LawBody::Steps { .. } | LawBody::Runs { .. } => {
            return Err("stateful handler step/run law is not supported by tool verify".to_owned());
        }
    };
    if !ty_params.is_empty() && ty_params.len() == ty_args.len() {
        for p in &mut params {
            kayo_lang_core::lang::resolve::substitute(&mut p.ty, ty_params, ty_args)
                .map_err(|err| format!("effect generic substitution failed: {err:?}"))?;
        }
        let core_ty_map: BTreeMap<String, CoreTy> = ty_params
            .iter()
            .zip(ty_args)
            .map(|(p, a)| (p.clone(), type_expr_to_core_ty(a, core)))
            .collect();
        substitute_expr_types(&mut body, ty_params, ty_args, &core_ty_map)
            .map_err(|err| format!("effect generic body substitution failed: {err}"))?;
    }
    Ok((params, body))
}

fn eval_stateful_law_core(
    ctx: &StatefulLawCtx<'_>,
    law: &LawDecl,
    ty_params: &[String],
    ty_args: &[TypeExpr],
    seed: u64,
) -> ToolEvidenceBadge {
    let (params, body) = match instantiate_stateful_law_body(
        &ctx.handler.core,
        law,
        ty_params,
        ty_args,
    ) {
        Ok(pair) => pair,
        Err(reason) => return ToolEvidenceBadge::Unknown { reason },
    };

    let (base_cases, _) = generate_law_cases(
        &ctx.handler.core,
        ctx.grammar_strings,
        &params,
        ctx.config.cases,
        seed,
    );
    let callable_rules = collect_callable_handler_rules(&ctx.handler.core, &ctx.handler.info.handler);

    let total_cases = ctx.config.cases.max(base_cases.len()).max(1);
    let mut prefix_rng = SplitMix64::new(seed ^ 0x51a7_e001_u64);
    let mut prefix_type_gen =
        TypeGen::new(&ctx.handler.core, ctx.grammar_strings, seed ^ 0x9e37_79b9_u64);
    let mut evaluator =
        StatefulLawEvaluator::new(ctx.handler, ctx.implemented_effects, ctx.config.limits);
    let mut evaluated = 0_usize;
    let mut first_unknown: Option<String> = None;

    for case_idx in 0..total_cases {
        let args = &base_cases[case_idx % base_cases.len()];
        evaluated += 1;
        evaluator.reset_state();
        let prefix_len = match case_idx {
            0 => 0,
            1 => 1,
            2 => 2,
            3 => 3,
            _ => prefix_rng.next_usize(4),
        };
        let prefix_calls = drive_stateful_prefix(
            ctx,
            &mut evaluator,
            &callable_rules,
            prefix_len,
            case_idx,
            &mut prefix_rng,
            &mut prefix_type_gen,
        );
        let mut env = BTreeMap::new();
        for (p, v) in params.iter().zip(args) {
            env.insert(p.id, (p.ty.clone(), v.clone()));
        }
        match evaluator.eval_expr(&body, &env) {
            EvalOutcome::Finished(Val::Bool(true)) => {}
            EvalOutcome::Finished(Val::Bool(false)) => {
                return ToolEvidenceBadge::Refuted {
                    counterexample: format_stateful_counterexample(&prefix_calls, &params, args),
                };
            }
            EvalOutcome::Finished(other) => {
                return ToolEvidenceBadge::Unknown {
                    reason: format!("law body returned non-Bool value: {}", val_to_json(&other)),
                };
            }
            EvalOutcome::Refused(code) => {
                return ToolEvidenceBadge::Refuted {
                    counterexample: format!(
                        "refused({code}) at {}",
                        format_stateful_counterexample(&prefix_calls, &params, args)
                    ),
                };
            }
            EvalOutcome::Incomplete { reason } => {
                first_unknown.get_or_insert(format!("incomplete: {reason}"));
            }
            EvalOutcome::SoundnessFault { reason } => {
                return ToolEvidenceBadge::Refuted {
                    counterexample: format!(
                        "soundness fault: {reason} ({})",
                        format_stateful_counterexample(&prefix_calls, &params, args)
                    ),
                };
            }
        }
    }

    if let Some(reason) = first_unknown {
        return ToolEvidenceBadge::Unknown { reason };
    }
    ToolEvidenceBadge::Fuzzed { cases: evaluated }
}

fn verify_stateful_handler_laws(
    handler: &DiscoveredToolHandler,
    config: &ToolVerifyConfig,
) -> ToolHandlerVerifyReport {
    let mut rows = Vec::new();
    let grammar_strings = collect_grammar_strings(&handler.core);
    if let Some(m) = handler
        .core
        .machines
        .iter()
        .find(|m| m.name == handler.info.handler)
    {
        let implemented_effects: BTreeSet<String> = m
            .effect_ifaces(&handler.core)
            .filter_map(|iface_ty| match iface_ty {
                TypeExpr::Named(eff, _) => Some(eff.clone()),
                _ => None,
            })
            .collect();
        let mut law_idx: u64 = 0;
        for iface_ty in m.effect_ifaces(&handler.core) {
            let TypeExpr::Named(eff_name, ty_args) = iface_ty else {
                continue;
            };
            let Some(hook) = handler
                .core
                .hooks
                .iter()
                .find(|h| h.name == *eff_name && h.kind == IfaceKind::Effect)
            else {
                continue;
            };
            let ty_params: Vec<String> = hook
                .generic_params
                .iter()
                .map(|g| g.name().to_owned())
                .collect();
            let eff_display = handler
                .core
                .decl_modules
                .source_name(&hook.name)
                .into_owned();
            for law in hook.laws.iter().filter(|l| !l.is_premise) {
                let seed = 0x57a7_ef01_u64 ^ law_idx.wrapping_mul(0x9e37_79b9_7f4a_7c15);
                law_idx = law_idx.saturating_add(1);
                let mut backends = BTreeMap::new();
                let law_ctx = StatefulLawCtx {
                    handler,
                    implemented_effects: &implemented_effects,
                    grammar_strings: &grammar_strings,
                    config,
                };
                for backend in &config.backends {
                    let badge = match backend {
                        ToolVerifyBackend::Core => {
                            eval_stateful_law_core(&law_ctx, law, &ty_params, ty_args, seed)
                        }
                        ToolVerifyBackend::Native | ToolVerifyBackend::Wasm => {
                            ToolEvidenceBadge::NotRun {
                                reason: "stateful handler".to_owned(),
                            }
                        }
                    };
                    backends.insert(backend.as_str().to_owned(), badge);
                }
                let counterexample = backends.values().find_map(|b| match b {
                    ToolEvidenceBadge::Refuted { counterexample } => Some(counterexample.clone()),
                    _ => None,
                });
                let passed =
                    counterexample.is_none() && backends.values().any(ToolEvidenceBadge::is_passing);
                rows.push(ToolLawVerifyRow {
                    tool: handler.info.tool.clone(),
                    handler: handler.info.handler.clone(),
                    effect: eff_display.clone(),
                    law: law.name.clone(),
                    backends,
                    passed,
                    counterexample,
                });
            }
        }
    }
    ToolHandlerVerifyReport {
        tool: handler.info.tool.clone(),
        handler: handler.info.handler.clone(),
        stateless: false,
        laws: rows,
        vacuity_mutants_killed: 0,
        vacuity_mutants_total: 0,
        surviving_mutants: Vec::new(),
        mutants: Vec::new(),
    }
}

/// Evaluates an existential (`exists`) predicate function `fn_name` in `core` over grammar-derived
/// + `TypeGen` inputs on `CoreEval`.
///
/// Returns [`ToolEvidenceBadge::Fuzzed`] as soon as any witness evaluates to `true`, or
/// [`ToolEvidenceBadge::Refuted`] if no witness satisfies the predicate across `cases` inputs.
///
/// # Errors
///
/// Returns [`LangError`] if `fn_name` is not found in `core.fns`.
pub fn verify_existential_fn_core(
    core: &CoreProgram,
    fn_name: &str,
    cases: usize,
    limits: NormativeLimits,
) -> Result<ToolEvidenceBadge, LangError> {
    let f = core
        .fns
        .iter()
        .find(|f| f.name == fn_name)
        .ok_or_else(|| {
            LangError::refusal(
                "unknown-verify-fn",
                Span::default(),
                format!("function `{fn_name}` not found in CoreProgram"),
            )
        })?;
    let grammar_strings = collect_grammar_strings(core);
    let (inputs, exhaustive) =
        generate_law_cases(core, &grammar_strings, &f.params, cases, 0x5eed_cafe_1234);
    let prepared = PreparedProgram::new(core);
    Ok(eval_cases_core(
        &prepared,
        fn_name,
        &f.params,
        &inputs,
        LawQuantifier::Exists,
        exhaustive,
        limits,
    ))
}

fn generic_handler_not_run_report(
    handler: &DiscoveredToolHandler,
    config: &ToolVerifyConfig,
) -> ToolHandlerVerifyReport {
    let mut rows = Vec::new();
    let reason = "generic handler machine requires concrete instantiation".to_owned();
    if let Some(m) = handler
        .core
        .machines
        .iter()
        .find(|m| m.name == handler.info.handler)
    {
        for iface_ty in m.effect_ifaces(&handler.core) {
            let TypeExpr::Named(eff_name, _) = iface_ty else {
                continue;
            };
            let Some(hook) = handler
                .core
                .hooks
                .iter()
                .find(|h| h.name == *eff_name && h.kind == IfaceKind::Effect)
            else {
                continue;
            };
            let eff_display = handler
                .core
                .decl_modules
                .source_name(&hook.name)
                .into_owned();
            for law in hook.laws.iter().filter(|l| !l.is_premise) {
                let mut backends = BTreeMap::new();
                for backend in &config.backends {
                    backends.insert(
                        backend.as_str().to_owned(),
                        ToolEvidenceBadge::NotRun {
                            reason: reason.clone(),
                        },
                    );
                }
                rows.push(ToolLawVerifyRow {
                    tool: handler.info.tool.clone(),
                    handler: handler.info.handler.clone(),
                    effect: eff_display.clone(),
                    law: law.name.clone(),
                    backends,
                    passed: false,
                    counterexample: None,
                });
            }
        }
    }
    ToolHandlerVerifyReport {
        tool: handler.info.tool.clone(),
        handler: handler.info.handler.clone(),
        stateless: handler.info.stateless,
        laws: rows,
        vacuity_mutants_killed: 0,
        vacuity_mutants_total: 0,
        surviving_mutants: Vec::new(),
        mutants: Vec::new(),
    }
}

/// Verifies all effect contract laws and automatic vacuity mutants for one discovered handler.
///
/// # Errors
///
/// Returns [`LangError`] if hoisting effect laws or resealing the verification scratch program
/// fails.
#[expect(
    clippy::too_many_lines,
    reason = "orchestrates Z3 proving, multi-backend fuzzing, and vacuity mutation testing"
)]
pub fn verify_discovered_handler(
    handler: &DiscoveredToolHandler,
    config: &ToolVerifyConfig,
) -> Result<ToolHandlerVerifyReport, LangError> {
    if handler
        .core
        .machines
        .iter()
        .find(|m| m.name == handler.info.handler)
        .is_some_and(|m| !m.generic_params.is_empty())
    {
        return Ok(generic_handler_not_run_report(handler, config));
    }

    if !handler.info.stateless {
        return Ok(verify_stateful_handler_laws(handler, config));
    }

    let hoisted = hoist_effect_handler_laws(&handler.core, &handler.info.handler)?;
    let grammar_strings = collect_grammar_strings(&handler.core);

    let mut extra_fns = Vec::with_capacity(hoisted.len());
    let mut prepared_meta: Vec<(String, String, String, String, Vec<Param>, LawQuantifier)> =
        Vec::with_capacity(hoisted.len());

    for (idx, (canonical_eff, law)) in hoisted.iter().enumerate() {
        let fn_name = format!("__kayo_tool_verify_law__{idx}");
        let Some((decl, params)) = law_fn_decl(fn_name.clone(), law) else {
            continue;
        };
        let eff_display = handler
            .core
            .decl_modules
            .source_name(canonical_eff)
            .into_owned();
        let law_short = law
            .name
            .rsplit("::")
            .next()
            .unwrap_or(law.name.as_str())
            .to_owned();
        extra_fns.push(decl);
        prepared_meta.push((
            eff_display,
            law_short,
            law.name.clone(),
            fn_name,
            params,
            LawQuantifier::Forall,
        ));
    }

    let verify_core = build_verify_core(&handler.core, extra_fns)?;
    let mut prepared_laws = Vec::with_capacity(prepared_meta.len());
    for (idx, (eff_display, law_short, hoisted_name, fn_name, params, quantifier)) in
        prepared_meta.into_iter().enumerate()
    {
        let uses_span_of = fn_uses_span_of(&verify_core, &fn_name);
        let seed = 0x7001_5eed_u64 ^ ((idx as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let (cases, exhaustive_domain) =
            generate_law_cases(&verify_core, &grammar_strings, &params, config.cases, seed);
        prepared_laws.push(PreparedLaw {
            effect_display: eff_display,
            law_name: law_short,
            hoisted_name,
            fn_name,
            params,
            quantifier,
            uses_span_of,
            cases,
            exhaustive_domain,
        });
    }

    let want_core = config.backends.contains(&ToolVerifyBackend::Core);
    let want_native = config.backends.contains(&ToolVerifyBackend::Native);
    let want_wasm = config.backends.contains(&ToolVerifyBackend::Wasm);

    let z3_map: BTreeMap<String, LawProofEntry> =
        if want_core && !prepared_laws.is_empty() && z3_available() {
            match prove_handler_effect_laws_with_z3(&handler.core, &handler.info.handler) {
                Ok(report) => report
                    .laws
                    .into_iter()
                    .map(|e| (e.name.clone(), e))
                    .collect(),
                Err(_) => BTreeMap::new(),
            }
        } else {
            BTreeMap::new()
        };

    let native_or_wasm_eligible: Vec<&str> = prepared_laws
        .iter()
        .filter(|l| !l.uses_span_of && supports_native_json_fn(&verify_core, &l.fn_name))
        .map(|l| l.fn_name.as_str())
        .collect();

    let native_target_core: Option<Result<Arc<CoreProgram>, String>> =
        if (want_native || want_wasm) && !native_or_wasm_eligible.is_empty() {
            Some(prepare_native_target_core(
                &verify_core,
                &native_or_wasm_eligible,
            ))
        } else {
            None
        };

    let native_session: Option<Result<NativeJsonSession, String>> = if want_native {
        native_target_core.as_ref().map(|res| match res {
            Ok(target) => NativeJsonSession::compile(target),
            Err(err) => Err(err.clone()),
        })
    } else {
        None
    };

    let core_prepared = PreparedProgram::new(&verify_core);
    let mut rows = Vec::with_capacity(prepared_laws.len());

    for law in &prepared_laws {
        let mut backends = BTreeMap::new();
        for backend in &config.backends {
            let badge = match backend {
                ToolVerifyBackend::Core => match z3_map.get(&law.hoisted_name) {
                    Some(entry) if entry.status == LawProofStatus::Proved => {
                        ToolEvidenceBadge::Proved
                    }
                    Some(entry) if entry.status == LawProofStatus::Refuted => {
                        ToolEvidenceBadge::Refuted {
                            counterexample: entry
                                .detail
                                .clone()
                                .unwrap_or_else(|| "refuted by Z3".to_owned()),
                        }
                    }
                    _ => eval_cases_core(
                        &core_prepared,
                        &law.fn_name,
                        &law.params,
                        &law.cases,
                        law.quantifier,
                        law.exhaustive_domain,
                        config.limits,
                    ),
                },
                ToolVerifyBackend::Native => {
                    if law.uses_span_of {
                        ToolEvidenceBadge::NotRun {
                            reason: "rule transitively uses `span_of` (requires CoreEval CST spans)"
                                .to_owned(),
                        }
                    } else if !supports_native_json_fn(&verify_core, &law.fn_name) {
                        ToolEvidenceBadge::NotRun {
                            reason: "law parameter types or grammar unsupported on native backend"
                                .to_owned(),
                        }
                    } else {
                        match native_session.as_ref() {
                            Some(Ok(session)) => eval_cases_native(session, law, config.limits),
                            Some(Err(err)) => ToolEvidenceBadge::NotRun {
                                reason: format!("native compilation unavailable: {err}"),
                            },
                            None => ToolEvidenceBadge::NotRun {
                                reason: "native backend session not initialized".to_owned(),
                            },
                        }
                    }
                }
                ToolVerifyBackend::Wasm => {
                    if law.uses_span_of {
                        ToolEvidenceBadge::NotRun {
                            reason: "rule transitively uses `span_of` (requires CoreEval CST spans)"
                                .to_owned(),
                        }
                    } else if !cfg!(feature = "wasm-hooks") {
                        ToolEvidenceBadge::NotRun {
                            reason: "wasm backend requires building with --features wasm-hooks"
                                .to_owned(),
                        }
                    } else if !supports_native_json_fn(&verify_core, &law.fn_name) {
                        ToolEvidenceBadge::NotRun {
                            reason: "law parameter types or grammar unsupported on wasm backend"
                                .to_owned(),
                        }
                    } else {
                        match native_target_core.as_ref() {
                            Some(Ok(target)) => {
                                eval_cases_wasm(target, &handler.info.handler, law, config.limits)
                            }
                            Some(Err(err)) => ToolEvidenceBadge::NotRun {
                                reason: format!("wasm target preparation unavailable: {err}"),
                            },
                            None => ToolEvidenceBadge::NotRun {
                                reason: "wasm target not initialized".to_owned(),
                            },
                        }
                    }
                }
            };
            backends.insert(backend.as_str().to_owned(), badge);
        }

        let counterexample = backends.values().find_map(|b| match b {
            ToolEvidenceBadge::Refuted { counterexample } => Some(counterexample.clone()),
            _ => None,
        });
        let passed =
            counterexample.is_none() && backends.values().any(ToolEvidenceBadge::is_passing);
        rows.push(ToolLawVerifyRow {
            tool: handler.info.tool.clone(),
            handler: handler.info.handler.clone(),
            effect: law.effect_display.clone(),
            law: law.law_name.clone(),
            backends,
            passed,
            counterexample,
        });
    }

    let mutants = if config.run_vacuity_mutants {
        let mut passing_laws = Vec::new();
        let mut passing_hoisted_names = BTreeSet::new();
        for (law, row) in prepared_laws.iter().zip(&rows) {
            if !row.passed {
                continue;
            }
            let core_passes = match row.backends.get("core") {
                Some(badge) => badge.is_passing(),
                None => eval_cases_core(
                    &core_prepared,
                    &law.fn_name,
                    &law.params,
                    &law.cases,
                    law.quantifier,
                    law.exhaustive_domain,
                    config.limits,
                )
                .is_passing(),
            };
            if core_passes {
                passing_laws.push(law);
                passing_hoisted_names.insert(law.hoisted_name.as_str());
            }
        }
        run_vacuity_mutations(
            &verify_core,
            handler,
            &passing_laws,
            &passing_hoisted_names,
            config.limits,
        )
    } else {
        Vec::new()
    };
    let vacuity_mutants_total = mutants.len();
    let vacuity_mutants_killed = mutants.iter().filter(|m| m.killed).count();
    let surviving_mutants: Vec<String> = mutants
        .iter()
        .filter(|m| !m.killed)
        .map(|m| m.name.clone())
        .collect();

    Ok(ToolHandlerVerifyReport {
        tool: handler.info.tool.clone(),
        handler: handler.info.handler.clone(),
        stateless: true,
        laws: rows,
        vacuity_mutants_killed,
        vacuity_mutants_total,
        surviving_mutants,
        mutants,
    })
}

/// Discovers `[tools]` handlers in `spec_path` (optionally narrowed by `only_tool` and/or
/// `only_handler`) and verifies all effect laws + vacuity mutants under `config`.
///
/// # Errors
///
/// Returns [`LangError`] if project discovery fails, `only_handler` matches no discovered handler,
/// or law hoisting/verification setup fails.
pub fn verify_project_tools(
    spec_path: &Path,
    only_tool: Option<&str>,
    only_handler: Option<&str>,
    config: &ToolVerifyConfig,
) -> Result<ToolVerifyReport, LangError> {
    let discovered = discover_project_tools(spec_path, only_tool)?;
    let selected: Vec<&DiscoveredToolHandler> = if let Some(filter) = only_handler {
        let matched: Vec<&DiscoveredToolHandler> = discovered
            .iter()
            .filter(|h| {
                let source = h.core.decl_modules.source_name(&h.info.handler);
                h.info.handler == filter
                    || source == filter
                    || h.qualified_name() == filter
                    || format!("{}::{source}", h.info.tool) == filter
            })
            .collect();
        if matched.is_empty() {
            let available: Vec<String> = discovered
                .iter()
                .map(DiscoveredToolHandler::qualified_name)
                .collect();
            let suffix = if available.is_empty() {
                " (no tool handlers discovered)".to_owned()
            } else {
                format!("; available handlers: {}", available.join(", "))
            };
            return Err(LangError::refusal(
                "unknown-tool-handler",
                Span::default(),
                format!("no tool handler `{filter}` was found{suffix}"),
            ));
        }
        matched
    } else {
        discovered.iter().collect()
    };

    let mut handler_reports = Vec::with_capacity(selected.len());
    let mut any_generic_handler = false;
    for h in &selected {
        if h.core
            .machines
            .iter()
            .find(|m| m.name == h.info.handler)
            .is_some_and(|m| !m.generic_params.is_empty())
        {
            any_generic_handler = true;
        }
        handler_reports.push(verify_discovered_handler(h, config)?);
    }

    let total_laws: usize = handler_reports.iter().map(|h| h.laws.len()).sum();
    let refuted_laws: usize = handler_reports
        .iter()
        .flat_map(|h| &h.laws)
        .filter(|l| l.backends.values().any(ToolEvidenceBadge::is_refuted))
        .count();
    let passed_laws: usize = handler_reports
        .iter()
        .flat_map(|h| &h.laws)
        .filter(|l| l.passed)
        .count();
    let vacuity_mutants_killed: usize = handler_reports
        .iter()
        .map(|h| h.vacuity_mutants_killed)
        .sum();
    let vacuity_mutants_total: usize = handler_reports
        .iter()
        .map(|h| h.vacuity_mutants_total)
        .sum();

    Ok(ToolVerifyReport {
        spec: spec_path.display().to_string(),
        handlers: handler_reports,
        total_laws,
        passed_laws,
        refuted_laws,
        vacuity_mutants_killed,
        vacuity_mutants_total,
        passed: refuted_laws == 0 && passed_laws == total_laws && !any_generic_handler,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn write_tool_project(tool_name: &str, tool_src: &str) -> tempfile::TempDir {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::create_dir_all(dir.path().join("src")).expect("mkdir src");
        std::fs::create_dir_all(dir.path().join("tools")).expect("mkdir tools");
        std::fs::write(
            dir.path().join("kayo.toml"),
            format!(
                "[package]\nname = \"tool-verify-demo\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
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

    #[test]
    fn z3_proves_pure_security_audit_effect_laws_and_badges_core_proved() {
        let src = r"
pub effect SecurityAudit {
    fn risk_score(depth: U64) -> U64;
    fn is_safe(depth: U64) -> Bool;
    law det_score: forall d: U64. risk_score(d) == risk_score(d);
    law monotone_bonus: forall d: U64. (d < 100) ==> (risk_score(d) >= d);
    law safe_iff_low: forall d: U64. is_safe(d) == (risk_score(d) < 50);
}

fn compute_risk(depth: U64) -> U64 {
    if depth < 100 { depth + 1 } else { depth }
}

fn check_safe(depth: U64) -> Bool {
    compute_risk(depth) < 50
}

pub machine ToySecurityAudit : SecurityAudit {
    rule risk_score = compute_risk;
    rule is_safe = check_safe;
}
";
        let dir = write_tool_project("audit", src);
        let cfg = ToolVerifyConfig {
            backends: vec![ToolVerifyBackend::Core, ToolVerifyBackend::Native],
            cases: 16,
            ..ToolVerifyConfig::default()
        };
        let report =
            verify_project_tools(dir.path(), None, None, &cfg).expect("verify_project_tools");
        assert!(report.passed, "{report:?}");
        assert_eq!(report.total_laws, 3);
        assert_eq!(report.refuted_laws, 0);

        let handler = &report.handlers[0];
        if z3_available() {
            for row in &handler.laws {
                assert_eq!(
                    row.backends.get("core"),
                    Some(&ToolEvidenceBadge::Proved),
                    "expected Z3 Proved badge for {}: {:?}",
                    row.law,
                    row.backends
                );
            }
        }
        for row in &handler.laws {
            assert!(
                matches!(
                    row.backends.get("native"),
                    Some(ToolEvidenceBadge::Fuzzed { cases }) if *cases == 16
                ),
                "expected Native Fuzzed(16) badge for {}: {:?}",
                row.law,
                row.backends
            );
        }
        // `is_safe` has const_true and const_false vacuity mutants; both must be killed by `safe_iff_low`.
        assert_eq!(handler.vacuity_mutants_total, 2, "{handler:?}");
        assert_eq!(handler.vacuity_mutants_killed, 2, "{handler:?}");
        assert!(handler.surviving_mutants.is_empty(), "{handler:?}");
    }

    #[test]
    fn formatter_passes_grammar_derived_fuzzing_and_kills_identity_vacuity_mutant() {
        let src = r#"
pub enum Expr {
    Num(Int),
    Add(Expr, Expr),
    Mul(Expr, Expr),
}

tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}

grammar ExprG: Lex <-> Expr {
    Expr {
        Num(n) <-> Expr::Num(n);
        a:Expr "*" b:Expr <-> Expr::Mul(a, b);
        a:Expr "+" b:Expr <-> Expr::Add(a, b);
        "(" e:Expr ")" <-> e;
        precedence {
            left Expr::Mul;
            left Expr::Add;
        }
    }
}

pub effect Formatter {
    fn parse(s: Str) -> Option<Expr>;
    fn fmt(s: Str) -> Str;
    law roundtrip: forall s: Str. match parse(s) {
        Option::Some(a) => parse(fmt(s)) == Option::Some(a),
        Option::None => true,
    };
    law idempotent: forall s: Str. fmt(fmt(s)) == fmt(s);
    law normalizes: {
        let samples = ["1   +   2", "  42  "];
        (exists s in samples. (parse(s) is Option::Some(_)) && fmt(s) != s)
    };
}

fn do_parse(s: Str) -> Option<Expr> {
    ExprG_parse_str(s)
}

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

fn normalizes_witness(s: Str) -> Bool {
    (do_parse(s) is Option::Some(_)) && do_fmt(s) != s
}

fn broken_id_witness(s: Str) -> Bool {
    (do_parse(s) is Option::Some(_)) && s != s
}
"#;
        let dir = write_tool_project("fmt", src);
        let cfg = ToolVerifyConfig {
            backends: vec![ToolVerifyBackend::Core, ToolVerifyBackend::Native],
            cases: 20,
            ..ToolVerifyConfig::default()
        };
        let report = verify_project_tools(dir.path(), None, None, &cfg).expect("verify formatter");
        assert!(report.passed, "{report:?}");
        assert_eq!(report.total_laws, 3);
        assert_eq!(report.passed_laws, 3);

        let handler = &report.handlers[0];
        let rt = handler
            .laws
            .iter()
            .find(|l| l.law == "roundtrip")
            .expect("roundtrip");
        assert!(
            matches!(
                rt.backends.get("core"),
                Some(ToolEvidenceBadge::Fuzzed { cases }) if *cases >= 10
            ),
            "expected grammar-derived fuzzed badge for roundtrip: {rt:?}"
        );
        // Automatic vacuity mutation testing MUST kill `fmt::identity` (`|s| s`) and `parse::none`!
        let fmt_id_mutant = handler
            .mutants
            .iter()
            .find(|m| m.name == "fmt::identity")
            .expect("fmt::identity vacuity mutant generated");
        assert!(
            fmt_id_mutant.killed,
            "fmt::identity mutant MUST be killed by Formatter::normalizes: {handler:?}"
        );
        assert_eq!(
            handler.vacuity_mutants_killed, handler.vacuity_mutants_total,
            "all Formatter vacuity mutants should be killed: {handler:?}"
        );

        // Also verify standalone existential (`exists`) property fuzzing over grammar-derived strings!
        let discovered = discover_project_tools(dir.path(), None).expect("discover");
        let core = &discovered[0].core;
        let exists_pass =
            verify_existential_fn_core(core, "normalizes_witness", 24, NormativeLimits::DEFAULT)
                .expect("exists pass");
        assert!(
            matches!(exists_pass, ToolEvidenceBadge::Fuzzed { cases } if cases >= 1),
            "grammar-derived existential fuzzing should find whitespace-perturbed witness: {exists_pass:?}"
        );
        let exists_fail =
            verify_existential_fn_core(core, "broken_id_witness", 24, NormativeLimits::DEFAULT)
                .expect("exists fail");
        assert!(
            matches!(exists_fail, ToolEvidenceBadge::Refuted { .. }),
            "identity formatter has no normalizing witness: {exists_fail:?}"
        );
    }

    #[test]
    fn broken_ide_core_handler_is_refuted_with_concrete_counterexample() {
        let src = r#"
pub struct Sym { name: Str, def_off: U64 }
pub struct RefHit { use_off: U64, def_off: U64 }

pub effect IdeCore {
    fn symbols(files: List<(Str, Str)>) -> List<Sym>;
    fn refs(files: List<(Str, Str)>) -> List<RefHit>;
    law refs_hit_defs: forall fs: List<(Str, Str)>. (
        let syms = symbols(fs);
        let rs = refs(fs);
        (forall r in rs. (exists s in syms. s.def_off == r.def_off))
    );
}

fn broken_symbols(files: List<(Str, Str)>) -> List<Sym> {
    if List::len(files) == 0 {
        []
    } else {
        [new Sym { name: "x", def_off: 10 }]
    }
}

fn broken_refs(files: List<(Str, Str)>) -> List<RefHit> {
    if List::len(files) == 0 {
        []
    } else {
        // Bug: points to def_off 999 instead of 10!
        [new RefHit { use_off: 20, def_off: 999 }]
    }
}

pub machine BrokenIde : IdeCore {
    rule symbols = broken_symbols;
    rule refs = broken_refs;
}
"#;
        let dir = write_tool_project("ide", src);
        let cfg = ToolVerifyConfig {
            backends: vec![ToolVerifyBackend::Core, ToolVerifyBackend::Native],
            cases: 12,
            ..ToolVerifyConfig::default()
        };
        let report = verify_project_tools(dir.path(), None, None, &cfg).expect("verify ide");
        assert!(!report.passed, "broken IdeCore MUST fail verification");
        assert_eq!(report.refuted_laws, 1);

        let row = &report.handlers[0].laws[0];
        assert_eq!(row.law, "refs_hit_defs");
        assert!(!row.passed);
        assert!(
            matches!(
                row.backends.get("core"),
                Some(ToolEvidenceBadge::Refuted { counterexample }) if counterexample.contains("fs =")
            ),
            "expected concrete counterexample on core: {row:?}"
        );
        assert!(
            matches!(
                row.backends.get("native"),
                Some(ToolEvidenceBadge::Refuted { counterexample }) if counterexample.contains("fs =")
            ),
            "expected concrete counterexample on native: {row:?}"
        );
    }

    #[test]
    fn span_of_rule_reports_honest_not_run_for_native_and_wasm_never_faking_pass() {
        let src = r#"
pub effect SpanInspector {
    fn start_of(src: Str) -> U64;
    law det_span: forall s: Str. start_of(s) == start_of(s);
}

fn do_start_of(src: Str) -> U64 {
    let sp = span_of(src);
    sp.start
}

pub machine SpanTool : SpanInspector {
    rule start_of = do_start_of;
}
"#;
        let dir = write_tool_project("span_tool", src);
        let cfg = ToolVerifyConfig {
            backends: vec![
                ToolVerifyBackend::Core,
                ToolVerifyBackend::Native,
                ToolVerifyBackend::Wasm,
            ],
            cases: 8,
            ..ToolVerifyConfig::default()
        };
        let report = verify_project_tools(dir.path(), None, None, &cfg).expect("verify span_tool");
        assert!(report.passed, "{report:?}");
        let row = &report.handlers[0].laws[0];
        assert!(
            matches!(
                row.backends.get("core"),
                Some(ToolEvidenceBadge::Fuzzed { cases }) if *cases >= 1
            ),
            "expected CoreEval fuzzing on core: {row:?}"
        );
        assert!(
            matches!(
                row.backends.get("native"),
                Some(ToolEvidenceBadge::NotRun { reason }) if reason.contains("span_of")
            ),
            "Native MUST report honest NotRun mentioning span_of: {row:?}"
        );
        assert!(
            matches!(
                row.backends.get("wasm"),
                Some(ToolEvidenceBadge::NotRun { reason }) if reason.contains("span_of")
            ),
            "Wasm MUST report honest NotRun mentioning span_of: {row:?}"
        );
    }

    #[test]
    fn stateful_handler_contract_laws_fuzz_refute_and_report_not_run_on_native_and_wasm() {
        let src = r"
pub effect Counter {
    fn bump(delta: U64) -> U64;
    law accumulates: forall d: U64. (d < 1000) ==> { let a = bump(d); let b = bump(d); b == a + d };
    law monotone: forall d: U64. bump(d) >= d;
}

pub machine GoodCounter : Counter {
    tapes { count: U64 }
    rule bump(delta: U64) -> U64 { count: c => c + delta } where { c + delta }
}
";
        let dir = write_tool_project("counter", src);
        let cfg = ToolVerifyConfig {
            backends: vec![
                ToolVerifyBackend::Core,
                ToolVerifyBackend::Native,
                ToolVerifyBackend::Wasm,
            ],
            cases: 12,
            ..ToolVerifyConfig::default()
        };
        let report =
            verify_project_tools(dir.path(), None, None, &cfg).expect("verify stateful good");
        assert!(report.passed, "{report:?}");
        assert_eq!(report.total_laws, 2);
        assert_eq!(report.passed_laws, 2);
        assert_eq!(report.refuted_laws, 0);
        let handler = &report.handlers[0];
        assert!(!handler.stateless);
        for row in &handler.laws {
            assert!(
                matches!(
                    row.backends.get("core"),
                    Some(ToolEvidenceBadge::Fuzzed { cases }) if *cases == 12
                ),
                "stateful law `{}` should report Fuzzed(12) on core: {:?}",
                row.law,
                row.backends
            );
            assert_eq!(
                row.backends.get("native"),
                Some(&ToolEvidenceBadge::NotRun {
                    reason: "stateful handler".to_owned(),
                }),
                "stateful law `{}` must report NotRun on native: {:?}",
                row.law,
                row.backends
            );
            assert_eq!(
                row.backends.get("wasm"),
                Some(&ToolEvidenceBadge::NotRun {
                    reason: "stateful handler".to_owned(),
                }),
                "stateful law `{}` must report NotRun on wasm: {:?}",
                row.law,
                row.backends
            );
        }

        let broken_src = r"
pub effect Counter {
    fn bump(delta: U64) -> U64;
    law strictly_greater: forall d: U64. bump(d) > d;
}

pub machine BrokenCounter : Counter {
    tapes { count: U64 }
    rule bump(delta: U64) -> U64 { count: c => c + delta } where { c + delta }
}
";
        let broken_dir = write_tool_project("broken_counter", broken_src);
        let broken_report = verify_project_tools(broken_dir.path(), None, None, &cfg)
            .expect("verify stateful broken");
        assert!(!broken_report.passed, "broken stateful law must fail: {broken_report:?}");
        assert_eq!(broken_report.refuted_laws, 1);
        let broken_row = &broken_report.handlers[0].laws[0];
        assert!(!broken_row.passed);
        assert!(
            matches!(
                broken_row.backends.get("core"),
                Some(ToolEvidenceBadge::Refuted { counterexample }) if counterexample.contains("d =")
            ),
            "expected concrete counterexample for broken stateful law: {broken_row:?}"
        );
        assert_eq!(
            broken_row.backends.get("native"),
            Some(&ToolEvidenceBadge::NotRun {
                reason: "stateful handler".to_owned(),
            })
        );
        assert_eq!(
            broken_row.backends.get("wasm"),
            Some(&ToolEvidenceBadge::NotRun {
                reason: "stateful handler".to_owned(),
            })
        );
    }

    #[test]
    fn multi_param_false_laws_are_refuted_off_diagonal_for_enums_and_options() {
        let enum_src = r"
pub enum E { A, B, C }

pub effect EqCheck {
    fn same(a: E, b: E) -> Bool;
    law always_same: forall a: E, b: E. same(a, b);
}

fn do_same(a: E, b: E) -> Bool { a == b }

pub machine CheckE : EqCheck {
    rule same = do_same;
}
";
        let dir = write_tool_project("enum_diag", enum_src);
        let cfg = ToolVerifyConfig {
            backends: vec![ToolVerifyBackend::Core, ToolVerifyBackend::Native],
            cases: 16,
            run_vacuity_mutants: false,
            ..ToolVerifyConfig::default()
        };
        let rep = verify_project_tools(dir.path(), None, None, &cfg).expect("verify enum_diag");
        assert!(!rep.passed, "false law forall a: E, b: E. same(a, b) MUST be refuted: {rep:?}");
        assert_eq!(rep.refuted_laws, 1);
        assert!(rep.handlers[0].laws[0].backends["core"].is_refuted());
        assert!(rep.handlers[0].laws[0].backends["native"].is_refuted());

        let opt_src = r"
pub effect OptCheck {
    fn same_tag(a: Option<Str>, b: Option<Str>) -> Bool;
    law always_same_tag: forall a: Option<Str>, b: Option<Str>. same_tag(a, b);
}

fn do_same_tag(a: Option<Str>, b: Option<Str>) -> Bool {
    match (a, b) {
        (Option::None, Option::None) => true,
        (Option::Some(_), Option::Some(_)) => true,
        _ => false,
    }
}

pub machine CheckOpt : OptCheck {
    rule same_tag = do_same_tag;
}
";
        let dir2 = write_tool_project("opt_diag", opt_src);
        let rep2 = verify_project_tools(dir2.path(), None, None, &cfg).expect("verify opt_diag");
        assert!(!rep2.passed, "false law over two Option<Str> params MUST be refuted: {rep2:?}");
        assert_eq!(rep2.refuted_laws, 1);
        assert!(rep2.handlers[0].laws[0].backends["core"].is_refuted());
    }

    #[test]
    fn stateful_law_threads_tapes_across_sequential_effect_calls() {
        let bad_law_src = r"
pub effect Cell {
    fn set(x: U64) -> U64;
    fn get() -> U64;
    law bogus_zero: forall x: U64. { let _ = set(x); get() == 0 };
}

pub machine MemCell : Cell {
    tapes { v: U64 }
    rule set(x: U64) -> U64 { v: _ => x } where { x }
    rule get() -> U64 { v: cur => cur } where { cur }
}
";
        let dir = write_tool_project("cell_bad", bad_law_src);
        let cfg = ToolVerifyConfig {
            backends: vec![ToolVerifyBackend::Core],
            cases: 16,
            ..ToolVerifyConfig::default()
        };
        let rep = verify_project_tools(dir.path(), None, None, &cfg).expect("verify cell_bad");
        assert!(
            !rep.passed,
            "false stateful law `set(x); get() == 0` MUST be refuted: {rep:?}"
        );
        assert!(rep.handlers[0].laws[0].backends["core"].is_refuted());

        let good_law_src = r"
pub effect Cell {
    fn set(x: U64) -> U64;
    fn get() -> U64;
    law read_after_write: forall x: U64. { let _ = set(x); get() == x };
}

pub machine MemCell : Cell {
    tapes { v: U64 }
    rule set(x: U64) -> U64 { v: _ => x } where { x }
    rule get() -> U64 { v: cur => cur } where { cur }
}
";
        let dir2 = write_tool_project("cell_good", good_law_src);
        let rep2 = verify_project_tools(dir2.path(), None, None, &cfg).expect("verify cell_good");
        assert!(
            rep2.passed,
            "true stateful law `set(x); get() == x` MUST pass: {rep2:?}"
        );
    }

    #[test]
    fn generic_stateful_handler_substitutes_type_args_in_law_body_and_passes() {
        let src = r"
pub effect Put<T> {
    fn put(v: T) -> T;
    law echo: forall v: T. put(v) == v;
}

pub machine BoxU64 : Put<U64> {
    tapes { last: U64 }
    rule put(v: U64) -> U64 { last: _ => v } where { v }
}
";
        let dir = write_tool_project("generic_stateful", src);
        let cfg = ToolVerifyConfig {
            backends: vec![ToolVerifyBackend::Core],
            cases: 12,
            ..ToolVerifyConfig::default()
        };
        let rep = verify_project_tools(dir.path(), None, None, &cfg).expect("verify BoxU64");
        assert!(
            rep.passed,
            "correct stateful generic handler Put<U64> MUST pass: {rep:?}"
        );
        assert_eq!(rep.passed_laws, 1);
        assert_eq!(rep.refuted_laws, 0);
    }

    #[test]
    fn vacuity_mutants_are_not_credited_to_already_failing_laws() {
        let src = r"
pub effect P {
    fn ok(x: U64) -> Bool;
    law bad: forall x: U64. false;
}

fn do_ok(x: U64) -> Bool { x == 0 }

pub machine BadHandler : P {
    rule ok = do_ok;
}
";
        let dir = write_tool_project("vacuity_fail_law", src);
        let cfg = ToolVerifyConfig {
            backends: vec![ToolVerifyBackend::Core],
            cases: 8,
            run_vacuity_mutants: true,
            ..ToolVerifyConfig::default()
        };
        let rep =
            verify_project_tools(dir.path(), None, None, &cfg).expect("verify vacuity_fail_law");
        assert!(!rep.passed);
        let h = &rep.handlers[0];
        assert!(h.vacuity_mutants_total >= 2, "expected const_true/const_false mutants: {h:?}");
        assert_eq!(
            h.vacuity_mutants_killed, 0,
            "failing law P::bad MUST NOT credit mutant kills: {h:?}"
        );
    }

    #[test]
    fn generic_handler_machine_reports_not_run_never_zero_of_zero_pass() {
        let src = r"
pub effect Echo<T> {
    fn echo(x: T) -> T;
    law id_law: forall x: T. echo(x) == x;
}

pub machine GenericEcho<T> : Echo<T> {
    rule echo(x: T) -> T {} where { x }
}
";
        let dir = write_tool_project("generic_handler", src);
        let cfg = ToolVerifyConfig {
            backends: vec![ToolVerifyBackend::Core, ToolVerifyBackend::Native],
            cases: 8,
            ..ToolVerifyConfig::default()
        };
        let rep =
            verify_project_tools(dir.path(), None, None, &cfg).expect("verify generic_handler");
        assert!(!rep.passed, "generic handler MUST NOT report 0/0 PASS: {rep:?}");
        assert_eq!(rep.total_laws, 1, "expected 1 NotRun law row: {rep:?}");
        assert_eq!(rep.passed_laws, 0);
        assert_eq!(rep.refuted_laws, 0);
        let row = &rep.handlers[0].laws[0];
        assert!(!row.passed);
        assert!(
            matches!(
                row.backends.get("core"),
                Some(ToolEvidenceBadge::NotRun { reason }) if reason.contains("concrete instantiation")
            ),
            "expected NotRun badge for generic handler: {row:?}"
        );
    }

    #[test]
    fn stateful_match_list_and_struct_variant_patterns_match_accurately() {
        let false_list_src = r"
pub effect ListOps {
    fn xs(x: U64) -> List<U64>;
    fn id(x: U64) -> U64;
    law bad_list_match: forall x: U64. match xs(x) {
        [h, ..] => id(h) == h + 1,
        _ => true,
    };
}
pub machine M : ListOps {
    tapes { n: U64 }
    rule xs(x: U64) -> List<U64> { n: v => v + 1 } where { [x] }
    rule id(x: U64) -> U64 { n: v => v } where { x }
}
";
        let cfg = ToolVerifyConfig {
            backends: vec![ToolVerifyBackend::Core],
            cases: 12,
            ..ToolVerifyConfig::default()
        };
        let d1 = write_tool_project("listpat_false", false_list_src);
        let r1 = verify_project_tools(d1.path(), None, None, &cfg).expect("verify listpat false");
        assert!(
            !r1.passed && r1.refuted_laws == 1,
            "false list-cons stateful law MUST be refuted, got: {r1:?}"
        );

        let true_list_src = r"
pub effect ListOps {
    fn xs(x: U64) -> List<U64>;
    fn id(x: U64) -> U64;
    law good_list_match: forall x: U64. match xs(x) {
        [h, ..] => id(h) == h,
        _ => false,
    };
}
pub machine M : ListOps {
    tapes { n: U64 }
    rule xs(x: U64) -> List<U64> { n: v => v + 1 } where { [x] }
    rule id(x: U64) -> U64 { n: v => v } where { x }
}
";
        let d2 = write_tool_project("listpat_true", true_list_src);
        let r2 = verify_project_tools(d2.path(), None, None, &cfg).expect("verify listpat true");
        assert!(
            r2.passed && r2.passed_laws == 1,
            "true list-cons stateful law MUST pass as Fuzzed, got: {r2:?}"
        );
        assert!(
            matches!(
                r2.handlers[0].laws[0].backends.get("core"),
                Some(ToolEvidenceBadge::Fuzzed { .. })
            ),
            "expected Fuzzed badge: {:?}",
            r2.handlers[0].laws[0].backends
        );

        let struct_variant_src = r"
pub enum K {
    A { v: U64 },
    B,
}
pub effect KOps {
    fn wrap(x: U64) -> K;
    fn id(x: U64) -> U64;
    law good_sv: forall x: U64. match wrap(x) {
        K::A { v } => id(v) == x,
        K::B => false,
    };
    law bad_sv: forall x: U64. match wrap(x) {
        K::A { v } => id(v) == x + 1,
        _ => true,
    };
}
pub machine KM : KOps {
    tapes { c: U64 }
    rule wrap(x: U64) -> K { c: n => n + 1 } where { K::A { v: x } }
    rule id(x: U64) -> U64 { c: n => n } where { x }
}
";
        let d3 = write_tool_project("structpat", struct_variant_src);
        let r3 = verify_project_tools(d3.path(), None, None, &cfg).expect("verify structpat");
        assert!(!r3.passed);
        let good_row = r3.handlers[0]
            .laws
            .iter()
            .find(|l| l.law == "good_sv")
            .expect("good_sv");
        let bad_row = r3.handlers[0]
            .laws
            .iter()
            .find(|l| l.law == "bad_sv")
            .expect("bad_sv");
        assert!(good_row.passed, "good_sv must pass: {good_row:?}");
        assert!(
            !bad_row.passed
                && matches!(
                    bad_row.backends.get("core"),
                    Some(ToolEvidenceBadge::Refuted { .. })
                ),
            "bad_sv must be refuted: {bad_row:?}"
        );
    }

    #[test]
    fn stateful_laws_never_emit_bounded_and_refute_late_state_bugs_via_prefix_calls() {
        let late_src = r"
pub effect Echo {
    fn echo(b: Bool) -> Bool;
    law id_bool: forall b: Bool. echo(b) == b;
}
pub machine LateFlip : Echo {
    tapes { n: U64 }
    rule echo(b: Bool) -> Bool { n: v => v + 1 } where { if v >= 1 { !b } else { b } }
}
";
        let cfg = ToolVerifyConfig {
            backends: vec![ToolVerifyBackend::Core],
            cases: 12,
            ..ToolVerifyConfig::default()
        };
        let d_late = write_tool_project("latestate", late_src);
        let r_late = verify_project_tools(d_late.path(), None, None, &cfg).expect("verify late");
        assert!(
            !r_late.passed && r_late.refuted_laws == 1,
            "late-state bug after n >= 1 MUST be refuted: {r_late:?}"
        );
        let row = &r_late.handlers[0].laws[0];
        assert!(
            matches!(
                row.backends.get("core"),
                Some(ToolEvidenceBadge::Refuted { counterexample })
                    if counterexample.contains("after [") && counterexample.contains("echo(")
            ),
            "counterexample must include prefix transition calls: {row:?}"
        );

        let good_bool_src = r"
pub effect Echo {
    fn echo(b: Bool) -> Bool;
    law id_bool: forall b: Bool. echo(b) == b;
}
pub machine GoodEcho : Echo {
    tapes { n: U64 }
    rule echo(b: Bool) -> Bool { n: v => v + 1 } where { b }
}
";
        let d_good = write_tool_project("good_bool_stateful", good_bool_src);
        let r_good = verify_project_tools(d_good.path(), None, None, &cfg).expect("verify good");
        assert!(r_good.passed, "good stateful echo must pass: {r_good:?}");
        assert!(
            matches!(
                r_good.handlers[0].laws[0].backends.get("core"),
                Some(ToolEvidenceBadge::Fuzzed { cases }) if *cases == 12
            ),
            "stateful handler MUST emit Fuzzed (never Bounded): {:?}",
            r_good.handlers[0].laws[0].backends
        );
    }

    #[test]
    fn two_struct_parameters_vary_fields_independently_on_core_and_native() {
        let corr_src = r"
pub struct Pair { a: U64, b: U64 }
pub effect PairEq {
    fn eq(p: Pair, q: Pair) -> Bool;
    law exact_eq: forall p: Pair, q: Pair. eq(p, q) == (p.a == q.a && p.b == q.b);
}
fn bad_eq(p: Pair, q: Pair) -> Bool { p.a == q.a }
pub machine BadPairEq : PairEq {
    rule eq = bad_eq;
}
";
        let dir = write_tool_project("corr", corr_src);
        let cfg = ToolVerifyConfig {
            backends: vec![ToolVerifyBackend::Core, ToolVerifyBackend::Native],
            cases: 32,
            run_vacuity_mutants: false,
            ..ToolVerifyConfig::default()
        };
        let rep = verify_project_tools(dir.path(), None, None, &cfg).expect("verify corr");
        assert!(!rep.passed, "bad(p, q) = (p.a == q.a) MUST be refuted: {rep:?}");
        let row = &rep.handlers[0].laws[0];
        assert!(
            matches!(row.backends.get("core"), Some(ToolEvidenceBadge::Refuted { .. })),
            "corr must be refuted on Core: {row:?}"
        );
        assert!(
            matches!(row.backends.get("native"), Some(ToolEvidenceBadge::Refuted { .. })),
            "corr must be refuted on Native: {row:?}"
        );
    }
}
