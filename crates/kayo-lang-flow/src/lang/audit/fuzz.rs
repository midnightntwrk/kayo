#![forbid(unsafe_code)]
//! Deterministic seeded Generated Differential Fuzzing axis for `kayo hillclimb`.
//!
//! Generates 1,024 deterministic Kayo programs (well-typed across all core language families,
//! mutation-corrupted static/runtime refusals, and alpha-renamed pairs) and cross-checks:
//! 1. Rust `core-eval` (type soundness, zero panics, zero runtime `type-mismatch*`/`unbound-var*`),
//! 2. Self-hosted `[spec]` compiled with `Native` (`eval_kayo_source` batch),
//! 3. Rust `Native` backend (batched over generated well-typed programs),
//! 4. Rust `Lean` backend (batched over generated well-typed programs),
//! 5. Alpha-renaming invariance of both `CoreProgram::semantic_digest` and observed outcomes.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::sync::Arc;

use kayo_hooks::WasmHookRuntime;
use serde::{Deserialize, Serialize};

use crate::lang::LangError;
use crate::lang::cache::{
    CacheKey, FuzzRustChunkKey, FuzzRustLeg, FuzzSpecVectorSharedKey, FuzzSummaryKey,
    OutcomeBatchKey, OutcomeVectorSharedKey, ToolchainId, compute_hooks_digest,
};
use crate::lang::check::check_and_elaborate;
use crate::lang::compare::{
    CanonicalOutcome, CompareLeg, RefusalPhase, canonicalize_val, check_val_against_ty,
    evaluate_core_leg_batch_with_hooks,
};
use crate::lang::core_eval::{EvalOutcome, eval_program};
use crate::lang::core_ir::{CoreProgram, TestDecl};
use crate::lang::flow::artifacts::Outcomes;
use crate::lang::parser::parse_program;

/// Default deterministic seed for the hillclimb generated differential fuzzer.
pub const DEFAULT_FUZZ_SEED: u64 = 0x4B41_594F_0001_2026;

const WELL_TYPED_COUNT: usize = 700;
const CORRUPTED_COUNT: usize = 200;
const ALPHA_PAIR_COUNT: usize = 62; // 62 * 2 = 124 programs -> 1,024 total

/// Summary of the Generated Differential Fuzzing axis recorded in [`super::AuditReport`].
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FuzzAuditSummary {
    /// Deterministic seed used to generate the fuzz corpus.
    pub seed: u64,
    /// Total generated programs executed (`well_typed + corrupted + alpha_pairs * 2`).
    pub total_programs: usize,
    /// Number of well-typed generated programs.
    pub well_typed_programs: usize,
    /// Number of mutation-corrupted programs (testing clean refusal & panic freedom).
    pub corrupted_programs: usize,
    /// Number of alpha-renamed program pairs verified for digest & outcome invariance.
    pub alpha_pairs: usize,
    /// Number of generated cases that satisfied every differential and soundness invariant.
    pub passed: usize,
    /// Number of generated cases that failed any check.
    pub failed: usize,
    /// Legs cross-checked during this fuzz run.
    pub legs_checked: Vec<String>,
    /// Detailed failure diagnostics (capped at 32 entries for readability).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub failures: Vec<String>,
}

struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn range(&mut self, upper: usize) -> usize {
        if upper == 0 {
            return 0;
        }
        usize::try_from(self.next_u64() % (upper as u64)).unwrap_or(0)
    }

    fn i64_small(&mut self) -> i64 {
        let v = self.next_u64() % 201;
        i64::try_from(v).unwrap_or(0) - 100
    }
}

#[derive(Clone)]
struct FuzzCase {
    id: String,
    src: String,
    kind: FuzzKind,
    /// Self-contained declarations + test expression that can be bundled into a combined
    /// `CoreProgram` for batched Rust `Native` + `Lean` cross-checking.
    bundle_decls: Option<String>,
    bundle_test_expr: Option<String>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FuzzKind {
    WellTyped,
    Corrupted,
    AlphaBase(usize),
    AlphaRenamed(usize),
}

fn active_seed() -> u64 {
    std::env::var("KAYO_FUZZ_SEED")
        .ok()
        .and_then(|s| {
            s.strip_prefix("0x")
                .map_or_else(|| s.parse::<u64>().ok(), |h| u64::from_str_radix(h, 16).ok())
        })
        .unwrap_or(DEFAULT_FUZZ_SEED)
}

#[expect(clippy::too_many_lines, reason = "generates 7 diverse well-typed Kayo program families")]
fn gen_well_typed(rng: &mut Rng, idx: usize, alpha_suffix: Option<&str>) -> FuzzCase {
    let prefix = format!("F{idx}");
    let var = |name: &str| match alpha_suffix {
        Some(suf) => format!("{name}_{suf}"),
        None => name.to_owned(),
    };
    let family = idx % 7;
    let (decls, test_expr, can_bundle) = match family {
        // Family 0: Fixed-width arithmetic (U8, U16, U32, U64, I64) + casts + wrapping/saturating
        0 => {
            let lhs = rng.range(250);
            let rhs = rng.range(250);
            let s_lhs = rng.i64_small();
            let s_rhs = rng.i64_small();
            let vx = var("x");
            let vy = var("y");
            let s1 = var("s1");
            let s2 = var("s2");
            let decls = format!(
                "fn {prefix}_arith({vx}: U8, {vy}: U8) -> (U8, (U8, (U64, I64))) {{\n\
                    let {s1}: U8 = U8::wrapping_add({vx}, {vy});\n\
                    let {s2}: U8 = U8::saturating_sub({vx}, {vy});\n\
                    let w64: U64 = U8::to_u64({s1}) + U8::to_u64({s2});\n\
                    let si: I64 = I64::wrapping_add({s_lhs}, {s_rhs});\n\
                    ({s1}, ({s2}, (w64, si)))\n\
                }}\n"
            );
            let test_expr = format!("{prefix}_arith({lhs}, {rhs})");
            (decls, test_expr, true)
        }
        // Family 1: U256 & unbounded Int arithmetic + checked div/rem + comparisons
        1 => {
            let lhs = rng.range(1000) + 1;
            let rhs = rng.range(500) + 1;
            let exact_n = rng.i64_small();
            let vx = var("x");
            let vy = var("y");
            let big = var("big");
            let decls = format!(
                "fn {prefix}_big({vx}: U256, {vy}: U256, {big}: Int) -> (U256, (Option<U256>, (Int, Bool))) {{\n\
                    let sum: U256 = U256::wrapping_add({vx}, {vy});\n\
                    let q: Option<U256> = U256::checked_div(sum, {vy});\n\
                    let neg_v: Int = -({big} * 3 - 7);\n\
                    (sum, (q, (neg_v, sum >= {vx})))\n\
                }}\n"
            );
            let test_expr = format!("{prefix}_big({lhs}, {rhs}, {exact_n})");
            (decls, test_expr, true)
        }
        // Family 2: Lexical let shadowing, if/else, Option/Result + `?` propagation
        2 => {
            let lhs = rng.range(40);
            let rhs = rng.range(40);
            let step = rng.range(20);
            let vx = var("x");
            let vy = var("y");
            let tmp = var("tmp");
            let decls = format!(
                "fn {prefix}_sub({vx}: U64, {vy}: U64) -> Result<U64, Str> {{\n\
                    if ({vx} >= {vy}) {{ Result::Ok({vx} - {vy}) }} else {{ Result::Err(\"underflow\") }}\n\
                }}\n\
                fn {prefix}_chain({vx}: U64, {vy}: U64) -> Result<U64, Str> {{\n\
                    let {tmp} = {prefix}_sub({vx}, {vy})?;\n\
                    let {tmp} = {tmp} + 1;\n\
                    {prefix}_sub({tmp}, {step})\n\
                }}\n"
            );
            let test_expr = format!("{prefix}_chain({lhs}, {rhs})");
            (decls, test_expr, true)
        }
        // Family 3: Enum + Struct + struct update + exhaustive match with @-alias & non-linear pat
        3 => {
            let lhs = rng.range(30);
            let rhs = rng.range(30);
            let tag = rng.range(3);
            let rec = var("r");
            let item = var("e");
            let k1 = var("k1");
            let k2 = var("k2");
            let decls = format!(
                "struct {prefix}_Rec {{ a: U64, b: U64 }}\n\
                enum {prefix}_Tag {{ Zero, Pair(U64, U64), Wrap({prefix}_Rec) }}\n\
                fn {prefix}_eval({item}: {prefix}_Tag) -> U64 {{\n\
                    match {item} {{\n\
                        {prefix}_Tag::Zero => 0,\n\
                        {prefix}_Tag::Pair({k1}, {k1}) => {k1} * 3,\n\
                        {prefix}_Tag::Pair({k1}, {k2}) => {k1} + {k2},\n\
                        {prefix}_Tag::Wrap({rec}) => {{\n\
                            let upd = new {prefix}_Rec {{ ..{rec}, a: {rec}.a + 1 }};\n\
                            upd.a + upd.b\n\
                        }},\n\
                    }}\n\
                }}\n"
            );
            let test_expr = match tag {
                0 => format!("{prefix}_eval({prefix}_Tag::Zero)"),
                1 => format!("{prefix}_eval({prefix}_Tag::Pair({lhs}, {rhs}))"),
                _ => format!("{prefix}_eval({prefix}_Tag::Wrap(new {prefix}_Rec {{ a: {lhs}, b: {rhs} }}))"),
            };
            (decls, test_expr, true)
        }
        // Family 4: Collections (List, Map, Set, Str) + fold + pipe
        4 => {
            let v1 = rng.range(50);
            let v2 = rng.range(50);
            let v3 = rng.range(50);
            let xs = var("xs");
            let acc = var("acc");
            let it = var("it");
            let map_v = var("m");
            let decls = format!(
                "fn {prefix}_col({xs}: List<U64>) -> (U64, (Option<U64>, Bool)) {{\n\
                    let total: U64 = {xs} |> List::fold(0, |{acc}, {it}| {acc} + {it});\n\
                    let {map_v}: Map<U64, U64> = Map::insert(Map::insert(Map::empty(), {v1}, total), {v2}, {v3});\n\
                    let s: Set<U64> = Set::insert(Set::insert(Set::empty(), {v1}), {v2});\n\
                    (total, (Map::get({map_v}, {v1}), Set::contains(s, {v2})))\n\
                }}\n"
            );
            let test_expr = format!("{prefix}_col([{v1}, {v2}, {v3}])");
            (decls, test_expr, true)
        }
        // Family 5: Decreases recursion + requires precondition (mostly valid, ~10% runtime refusal)
        5 => {
            let count = rng.range(14);
            let extra = rng.range(10);
            let force_req_fail = rng.range(10) == 0;
            let vk = var("k");
            let acc = var("acc");
            let decls = format!(
                "#[decreases({vk})]\n\
                fn {prefix}_sum({vk}: U64, {acc}: U64) -> U64 requires {vk} <= 20 {{\n\
                    if ({vk} == 0) {{ {acc} }} else {{ {prefix}_sum({vk} - 1, {acc} + {vk}) }}\n\
                }}\n"
            );
            let arg = if force_req_fail { 25 } else { count };
            let test_expr = format!("{prefix}_sum({arg}, {extra})");
            (decls, test_expr, !force_req_fail)
        }
        // Family 6: Stateful machine + tapes + guards + query observer
        _ => {
            let limit = rng.range(8) + 1;
            let step = rng.range(4) + 1;
            let cur = var("cur");
            let rem = var("rem");
            let tr = var("tr");
            let decls = format!(
                "machine {prefix}_Mach {{\n\
                    tapes {{ acc: U64, rem: U64 }}\n\
                    rule tick {{\n\
                        acc: {cur} => {cur} + {step},\n\
                        rem: {rem} => {rem} - 1,\n\
                    }} where {{\n\
                        requires {rem} > 0;\n\
                    }}\n\
                }}\n\
                query {prefix}_final({tr}: Trace<{prefix}_Mach>) -> U64 {{\n\
                    {tr}.last.tapes.acc\n\
                }}\n"
            );
            let test_expr = format!("{prefix}_final({prefix}_Mach::run({{ acc: 0, rem: {limit} }}))");
            (decls, test_expr, false)
        }
    };

    let src = format!("{decls}test {prefix}_main {{ {test_expr} }}\n");
    FuzzCase {
        id: format!("fuzz_{idx:04}"),
        src,
        kind: FuzzKind::WellTyped,
        bundle_decls: can_bundle.then_some(decls),
        bundle_test_expr: can_bundle.then_some(test_expr),
    }
}

fn gen_corrupted(rng: &mut Rng, idx: usize) -> FuzzCase {
    let p = format!("C{idx}");
    let variant = idx % 8;
    let a = rng.range(100) + 1;
    let src = match variant {
        // 0: Readonly tape mutation (static refusal)
        0 => format!(
            "machine {p}_M {{\n\
                tapes {{ readonly ro: U64, x: U64 }}\n\
                rule bad {{ ro: v => v + {a}, }}\n\
            }}\n\
            test t {{ {p}_M::run({{ ro: 1, x: 0 }}).last.tapes.ro }}\n"
        ),
        // 1: Duplicate tape declaration (static refusal)
        1 => format!(
            "machine {p}_M {{\n\
                tapes {{ x: U64, x: U64 }}\n\
                rule r {{ x: v => v + {a}, }}\n\
            }}\n\
            test t {{ {p}_M::run({{ x: 0 }}).last.tapes.x }}\n"
        ),
        // 2: Non-exhaustive match (static refusal)
        2 => format!(
            "enum {p}_E {{ A(U64), B(U64) }}\n\
            fn {p}_f(e: {p}_E) -> U64 {{ match e {{ {p}_E::A(x) => x + {a}, }} }}\n\
            test t {{ {p}_f({p}_E::A(1)) }}\n"
        ),
        // 3: Emit without event tape (static refusal)
        3 => format!(
            "machine {p}_M {{\n\
                tapes {{ x: U64 }}\n\
                rule r {{ x: v => v + {a}, }} where {{ emit v; }}\n\
            }}\n\
            test t {{ {p}_M::run({{ x: 0 }}).last.tapes.x }}\n"
        ),
        // 4: Checked U8 overflow (runtime refusal)
        4 => format!(
            "fn {p}_ov(x: U8) -> U8 {{ x + 200 }}\n\
            test t {{ {p}_ov({}) }}\n",
            60 + (a % 150)
        ),
        // 5: Division by zero (runtime refusal)
        5 => format!(
            "fn {p}_dz(x: U64, y: U64) -> U64 {{ x / y }}\n\
            test t {{ {p}_dz({a}, 0) }}\n"
        ),
        // 6: Unknown tape in rule (static refusal)
        6 => format!(
            "machine {p}_M {{\n\
                tapes {{ x: U64 }}\n\
                rule r {{ missing_tape: v => v + {a}, }}\n\
            }}\n\
            test t {{ {p}_M::run({{ x: 0 }}).last.tapes.x }}\n"
        ),
        // 7: Checked U64 underflow (runtime refusal)
        _ => format!(
            "fn {p}_uf(x: U64) -> U64 {{ x - {a} }}\n\
            test t {{ {p}_uf(0) }}\n"
        ),
    };
    FuzzCase {
        id: format!("fuzz_corrupt_{idx:04}"),
        src,
        kind: FuzzKind::Corrupted,
        bundle_decls: None,
        bundle_test_expr: None,
    }
}

fn is_forbidden_runtime_bug(code: &str) -> bool {
    code.starts_with("type-mismatch")
        || code.starts_with("unbound-var")
        || code.starts_with("unknown-var")
        || code.starts_with("unknown-fn")
        || code == "invalid-dispatch"
}

fn eval_rust_core_safe(src: &str) -> Result<(String, Option<RefusalPhase>, Option<CoreProgram>), String> {
    let owned = src.to_owned();
    let caught = std::panic::catch_unwind(move || {
        let prog = match parse_program(&owned) {
            Ok(p) => p,
            Err(LangError::Refusal { code, .. }) => {
                return Ok((format!("refused:{code}"), Some(RefusalPhase::Static), None));
            }
            Err(err) => {
                return Ok((
                    format!("refused:parse-error:{err}"),
                    Some(RefusalPhase::Static),
                    None,
                ));
            }
        };
        let core = match check_and_elaborate(&prog) {
            Ok(c) => c,
            Err(LangError::Refusal { code, .. }) => {
                return Ok((format!("refused:{code}"), Some(RefusalPhase::Static), None));
            }
            Err(err) => {
                return Ok((
                    format!("refused:check-error:{err}"),
                    Some(RefusalPhase::Static),
                    None,
                ));
            }
        };
        match eval_program(&core) {
            EvalOutcome::Finished(v) => {
                if let Some(test) = core.tests.first()
                    && let Err(why) = check_val_against_ty(&v, test.body.ty())
                {
                    return Err(format!("output-type-mismatch(core-eval): {why}"));
                }
                Ok((format!("ok:{}", canonicalize_val(&v)), None, Some(core)))
            }
            EvalOutcome::Refused(refusal) => {
                if is_forbidden_runtime_bug(&refusal) {
                    return Err(format!(
                        "typechecked program hit forbidden runtime bug: `{refusal}`"
                    ));
                }
                Ok((
                    format!("refused:{refusal}"),
                    Some(RefusalPhase::Runtime),
                    Some(core),
                ))
            }
            EvalOutcome::Incomplete { reason } => Ok((format!("incomplete:{reason}"), None, Some(core))),
        }
    });
    match caught {
        Ok(res) => res,
        Err(_) => Err("panic inside Rust parse/check/core-eval".to_owned()),
    }
}

fn project_spec_source_outcome(out: &CanonicalOutcome) -> String {
    match out {
        CanonicalOutcome::Refused { code, .. } => format!("refused:{code}"),
        CanonicalOutcome::Error { message } => format!("error:{message}"),
        CanonicalOutcome::Incomplete { reason } => format!("incomplete:{reason}"),
        CanonicalOutcome::NotRun { reason } => format!("not-run:{reason}"),
        CanonicalOutcome::NotApplicable => "not-applicable".to_owned(),
        CanonicalOutcome::Finished { value } => {
            if let Some(inner) = unwrap_result_str(value, "ok") {
                format!("ok:{inner}")
            } else if let Some(code) = unwrap_result_str(value, "err") {
                format!("refused:{code}")
            } else {
                value.clone()
            }
        }
    }
}

fn unwrap_result_str(value: &str, ctor: &str) -> Option<String> {
    let inner = value.strip_prefix(ctor)?.strip_prefix('(')?.strip_suffix(')')?;
    let quoted = inner.strip_prefix("str(\"")?.strip_suffix("\")")?;
    Some(unescape_rust_debug_str(quoted))
}

fn unescape_rust_debug_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('"') => out.push('"'),
                Some('\\') | None => out.push('\\'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
            }
        } else {
            out.push(c);
        }
    }
    out
}

fn build_spec_fuzz_test(eval_fn: &str, idx: usize, src: &str) -> TestDecl {
    let call_expr = crate::lang::core_ir::Expr::Call {
        builtin: None,
        target: crate::lang::core_ir::CalleeTarget::Fn(eval_fn.to_owned()),
        callee: eval_fn.to_owned(),
        args: vec![crate::lang::core_ir::Expr::Str(
            src.to_owned(),
            crate::lang::core_ir::CoreTy::Str,
        )],
        result_ty: crate::lang::core_ir::CoreTy::Result(
            Box::new(crate::lang::core_ir::CoreTy::Str),
            Box::new(crate::lang::core_ir::CoreTy::Str),
        ),
    };
    TestDecl {
        name: format!("__fuzz_{idx}"),
        hook_binds: Vec::new(),
        body: call_expr,
    }
}

fn push_failure(failures: &mut Vec<String>, msg: String) {
    if failures.len() < 32 {
        failures.push(msg);
    }
}

/// Exercises `kayo fmt` (5-part CST oracle + dynamic CRLF synthesis on every 8th valid program)
/// across all 824 valid generated programs AND derives 5 syntax-corrupted twins from the 200
/// corrupted programs to verify `format_source_resilient` panic-freedom, comment preservation,
/// and pass-2 idempotence (`FMT-16`).
fn run_fmt_fuzz_checks(cases: &[FuzzCase], case_failed: &mut [bool], failures: &mut Vec<String>) {
    for (i, case) in cases.iter().enumerate() {
        match case.kind {
            FuzzKind::WellTyped | FuzzKind::AlphaBase(_) | FuzzKind::AlphaRenamed(_) => {
                match crate::lang::fmt::format_source(&case.src) {
                    Ok(formatted) => {
                        if i % 8 == 0 {
                            let crlf = crate::lang::fmt::synthesize_crlf(&case.src);
                            match crate::lang::fmt::format_source(&crlf) {
                                Ok(crlf_fmt) if crlf_fmt == formatted && !crlf_fmt.contains('\r') => {}
                                Ok(_) => {
                                    case_failed[i] = true;
                                    push_failure(
                                        failures,
                                        format!("{}: CRLF twin diverged from LF format", case.id),
                                    );
                                }
                                Err(err) => {
                                    case_failed[i] = true;
                                    push_failure(
                                        failures,
                                        format!("{}: CRLF twin failed format: {err}", case.id),
                                    );
                                }
                            }
                        }
                    }
                    Err(err) => {
                        case_failed[i] = true;
                        push_failure(
                            failures,
                            format!("{}: CST formatter oracle failed: {err}", case.id),
                        );
                    }
                }
            }
            FuzzKind::Corrupted => {
                let broken = make_syntax_corrupted_twin(&case.src, i);
                if let Err(err) = crate::lang::fmt::verify_kayo_resilient_invariants(&broken) {
                    case_failed[i] = true;
                    push_failure(
                        failures,
                        format!("{}: resilient formatter invariant failed: {err}", case.id),
                    );
                }
            }
        }
    }
}

fn make_syntax_corrupted_twin(src: &str, idx: usize) -> String {
    match idx % 5 {
        0 => {
            let mut cut = (src.len() * 3) / 5;
            while cut > 0 && !src.is_char_boundary(cut) {
                cut -= 1;
            }
            format!("// keep-comment\n{}", &src[..cut])
        }
        1 => format!("// keep-comment\n{src}\nfn broken( -> {{\n"),
        2 => format!("// keep-comment\n@@@\n{src}\n"),
        3 => format!("// keep-comment\n{src}\nfn bad_str() -> Str {{ \"unterminated\n"),
        _ => format!(
            "// keep-comment\n{src}\nfn zero_err_node( x : U8 ) -> U8 {{  let  =  1;  }}\n"
        ),
    }
}

fn summary_error(err: impl std::fmt::Display) -> LangError {
    LangError::Backend {
        backend: "fuzz",
        detail: format!("fuzz summary cache failure: {err}"),
    }
}

fn check_batch_length(leg: &str, expected: usize, actual: usize) -> Result<(), LangError> {
    if expected != actual {
        return Err(LangError::Backend {
            backend: "fuzz",
            detail: format!("{leg} batch length mismatch (expected {expected}, got {actual})"),
        });
    }
    Ok(())
}

fn read_summary(
    cache: &dyn crate::lang::cache::ArtifactCache,
    key: &crate::lang::cache::CacheKey,
) -> Result<Option<FuzzAuditSummary>, LangError> {
    use crate::lang::cache::CacheError;
    let miss_on_corruption = |err: CacheError| match err {
        CacheError::Integrity(_) | CacheError::Serialization(_) => Ok(None),
        other => Err(summary_error(other)),
    };
    let digest = match cache.get_ref(key.domain, key) {
        Ok(Some(digest)) => digest,
        Ok(None) => return Ok(None),
        Err(err) => return miss_on_corruption(err),
    };
    let blob = match cache.get_blob(&digest) {
        Ok(Some(blob)) => blob,
        Ok(None) => return Ok(None),
        Err(err) => return miss_on_corruption(err),
    };
    if blob.kind != crate::lang::cache::CacheArtifactKind::OutcomeRecord
        || blob.schema != key.schema_version
    {
        return Ok(None);
    }
    let Ok(cached) = serde_json::from_slice::<FuzzAuditSummary>(&blob.payload) else {
        return Ok(None);
    };
    if cached.total_programs != WELL_TYPED_COUNT + CORRUPTED_COUNT + ALPHA_PAIR_COUNT * 2 {
        return Ok(None);
    }
    Ok(Some(cached))
}

fn store_summary(
    cache: &dyn crate::lang::cache::ArtifactCache,
    key: &crate::lang::cache::CacheKey,
    summary: &FuzzAuditSummary,
) -> Result<(), LangError> {
    let bytes = serde_json::to_vec(summary).map_err(summary_error)?;
    let lease = cache.acquire_lease(key.domain).map_err(summary_error)?;
    let digest = cache
        .put_blob(
            crate::lang::cache::CacheArtifactKind::OutcomeRecord,
            key.schema_version,
            &[],
            &bytes,
        )
        .map_err(summary_error)?;
    cache
        .put_ref(key.domain, key, digest)
        .map_err(summary_error)?;
    drop(lease);
    Ok(())
}

/// Fuzz summary key over every input that determines the summary, including the hook providers
/// and the effective fuzz legs.
fn summary_key(
    toolchain: ToolchainId,
    semantic_digest: &str,
    eval_fn: &str,
    seed: u64,
    hooks_digest: &str,
    lean: bool,
) -> CacheKey {
    FuzzSummaryKey {
        base_digest: semantic_digest,
        eval_fn,
        seed,
        tables_digest: crate::lang::fmt::kayo_lang_tables_digest(),
        lean_leg: lean,
        hooks_digest,
    }
    .to_cache_key(toolchain)
}

/// Inputs shared by every per-vector `hillclimb-fuzz-spec` key.
const fn spec_shared_key<'a>(
    semantic_digest: &'a str,
    eval_fn: &'a str,
    hooks_digest: &'a str,
) -> OutcomeVectorSharedKey<'a> {
    OutcomeVectorSharedKey::FuzzSpec(FuzzSpecVectorSharedKey {
        base_digest: semantic_digest,
        eval_fn,
        hooks_digest,
    })
}

/// Run the 1,024-program deterministic Generated Differential Fuzzing axis against the
/// self-hosted `[spec]` (`base_core`) and Rust `{core-eval, native, lean}`.
///
/// # Errors
/// Returns [`LangError`] if artifact caching fails unexpectedly.
#[expect(
    clippy::too_many_lines,
    reason = "orchestrates deterministic generation, CAS summary lookup, spec-Native batch, and Rust core/native/lean cross-checking"
)]
pub(super) fn run_generated_differential_fuzz(
    base_core: &CoreProgram,
    eval_fn: &str,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    outcomes_cache: &Outcomes<'_>,
    artifact_cache: Option<&dyn crate::lang::cache::ArtifactCache>,
    include_lean: bool,
) -> Result<FuzzAuditSummary, LangError> {
    let seed = active_seed();
    let lean = include_lean && crate::lang::compare::unavailable_reason(CompareLeg::Lean).is_none();
    let hooks_digest = compute_hooks_digest(wasm_hooks);
    let toolchain = artifact_cache.map(|_| crate::lang::cache::detect_external_tools());
    let artifact_cache = artifact_cache.filter(|cache| {
        !cache.is_persistent() || toolchain.as_ref().is_some_and(ToolchainId::is_persistable)
    });
    let summary_cache_key = toolchain.filter(|_| artifact_cache.is_some()).map(|tc| {
        summary_key(
            tc,
            &base_core.semantic_digest,
            eval_fn,
            seed,
            &hooks_digest,
            lean,
        )
    });

    if let (Some(cache), Some(key)) = (artifact_cache, summary_cache_key.as_ref())
        && let Some(cached) = read_summary(cache, key)?
    {
        return Ok(cached);
    }

    let timer = crate::lang::Profile::start("fuzz.gen");
    let mut rng = Rng::new(seed);

    let mut cases = Vec::with_capacity(WELL_TYPED_COUNT + CORRUPTED_COUNT + ALPHA_PAIR_COUNT * 2);
    for i in 0..WELL_TYPED_COUNT {
        cases.push(gen_well_typed(&mut rng, i, None));
    }
    for i in 0..CORRUPTED_COUNT {
        cases.push(gen_corrupted(&mut rng, i));
    }
    let mut alpha_pair_indices: Vec<(usize, usize)> = Vec::with_capacity(ALPHA_PAIR_COUNT);
    for pair_idx in 0..ALPHA_PAIR_COUNT {
        let base_idx = cases.len();
        let seed_snapshot = rng.state;
        let mut base = gen_well_typed(&mut rng, WELL_TYPED_COUNT + pair_idx, None);
        base.id = format!("fuzz_alpha_base_{pair_idx:03}");
        base.kind = FuzzKind::AlphaBase(pair_idx);

        let mut rng_alpha = Rng::new(seed_snapshot);
        let mut renamed =
            gen_well_typed(&mut rng_alpha, WELL_TYPED_COUNT + pair_idx, Some("alpha"));
        renamed.id = format!("fuzz_alpha_ren_{pair_idx:03}");
        renamed.kind = FuzzKind::AlphaRenamed(pair_idx);

        let ren_idx = base_idx + 1;
        cases.push(base);
        cases.push(renamed);
        alpha_pair_indices.push((base_idx, ren_idx));
    }

    drop(timer);
    let total_programs = cases.len();
    let mut failures = Vec::new();
    let mut case_failed = vec![false; total_programs];

    // 1. Rust `core-eval` + type soundness + panic check across all 1,024 programs.
    let timer = crate::lang::Profile::start("fuzz.core");
    let mut rust_outcomes: Vec<Option<String>> = Vec::with_capacity(total_programs);
    let mut rust_digests: Vec<Option<String>> = Vec::with_capacity(total_programs);
    for (i, case) in cases.iter().enumerate() {
        match eval_rust_core_safe(&case.src) {
            Ok((out, _, core_opt)) => {
                if case.kind == FuzzKind::WellTyped && core_opt.is_none() {
                    case_failed[i] = true;
                    push_failure(
                        &mut failures,
                        format!("{}: well-typed generator emitted static refusal `{out}`", case.id),
                    );
                }
                rust_digests.push(core_opt.map(|c| c.semantic_digest.clone()));
                rust_outcomes.push(Some(out));
            }
            Err(why) => {
                case_failed[i] = true;
                push_failure(&mut failures, format!("{}: {why}", case.id));
                rust_digests.push(None);
                rust_outcomes.push(None);
            }
        }
    }

    // 1b. CST formatter & dynamic CRLF + resilient syntax-corruption fuzz check (`FMT-16`).
    run_fmt_fuzz_checks(&cases, &mut case_failed, &mut failures);

    // 2. Self-hosted `[spec]` compiled via `Native` in ONE single batch for all 1,024 programs!
    drop(timer);
    let mut legs_checked = vec!["rust-core-eval".to_owned(), "spec-native".to_owned()];
    let spec_tests: Vec<TestDecl> = cases
        .iter()
        .enumerate()
        .map(|(i, c)| build_spec_fuzz_test(eval_fn, i, &c.src))
        .collect();
    let spec_test_refs: Vec<&TestDecl> = spec_tests.iter().collect();
    let spec_sources: Vec<&[u8]> = cases.iter().map(|c| c.src.as_bytes()).collect();
    let timer = crate::lang::Profile::start("fuzz.spec");
    let spec_outcomes = outcomes_cache.per_vector(
        spec_shared_key(&base_core.semantic_digest, eval_fn, &hooks_digest),
        &spec_sources,
        |miss| {
            let subset: Vec<&TestDecl> = miss.iter().map(|&i| spec_test_refs[i]).collect();
            if let Some(rows) = crate::lang::flow::native_coverage_or_fallback(
                base_core,
                &subset,
                wasm_hooks,
                "ordinary Native fuzz execution",
            ) {
                return rows.into_iter().map(|(out, _)| out).collect();
            }
            evaluate_core_leg_batch_with_hooks(CompareLeg::Native, base_core, &subset, wasm_hooks)
        },
    )?;

    drop(timer);
    check_batch_length("spec-native", cases.len(), spec_outcomes.len())?;
    for (i, (case, spec_raw)) in cases.iter().zip(&spec_outcomes).enumerate() {
        let spec_proj = project_spec_source_outcome(spec_raw);
        if let Some(rust_out) = &rust_outcomes[i]
            && spec_proj != *rust_out
        {
            case_failed[i] = true;
            push_failure(
                &mut failures,
                format!(
                    "{}: spec-native disagreed with rust-core-eval (rust=`{rust_out}`, spec=`{spec_proj}`)",
                    case.id
                ),
            );
        }
    }

    // 3. Alpha-renaming invariance across both Core-IR semantic digest AND outcomes.
    for &(b_idx, r_idx) in &alpha_pair_indices {
        if rust_digests[b_idx] != rust_digests[r_idx] {
            case_failed[b_idx] = true;
            case_failed[r_idx] = true;
            push_failure(
                &mut failures,
                format!(
                    "{} vs {}: alpha-renaming perturbed CoreProgram::semantic_digest",
                    cases[b_idx].id, cases[r_idx].id
                ),
            );
        }
        if rust_outcomes[b_idx] != rust_outcomes[r_idx] {
            case_failed[b_idx] = true;
            case_failed[r_idx] = true;
            push_failure(
                &mut failures,
                format!(
                    "{} vs {}: alpha-renaming perturbed rust-core-eval outcome",
                    cases[b_idx].id, cases[r_idx].id
                ),
            );
        }
        if spec_outcomes.get(b_idx) != spec_outcomes.get(r_idx) {
            case_failed[b_idx] = true;
            case_failed[r_idx] = true;
            push_failure(
                &mut failures,
                format!(
                    "{} vs {}: alpha-renaming perturbed spec-native outcome",
                    cases[b_idx].id, cases[r_idx].id
                ),
            );
        }
    }

    // 4. Batched Rust `Native` and `Lean` differential cross-check on well-typed bundleable cases.
    let bundle_indices: Vec<usize> = cases
        .iter()
        .enumerate()
        .filter_map(|(i, c)| {
            (c.bundle_decls.is_some()
                && c.bundle_test_expr.is_some()
                && !matches!(c.kind, FuzzKind::AlphaRenamed(_)))
            .then_some(i)
        })
        .collect();

    if !bundle_indices.is_empty() {
        let chunk_size = 100;
        let chunks: Vec<_> = bundle_indices.chunks(chunk_size).collect();
        let results = crate::lang::compare::ordered_workers(chunks.len(), 8, |chunk_id| {
            let chunk = chunks[chunk_id];
            let mut combined_src = String::new();
            for &idx in chunk {
                if let Some(decls) = &cases[idx].bundle_decls {
                    combined_src.push_str(decls);
                }
            }
            for &idx in chunk {
                if let Some(expr) = &cases[idx].bundle_test_expr {
                    let _ = writeln!(combined_src, "test t_{idx} {{ {expr} }}");
                }
            }
            let parsed = parse_program(&combined_src)?;
            let bundled_core = check_and_elaborate(&parsed)?;
            let test_refs: Vec<&TestDecl> = bundled_core.tests.iter().collect();

            let run = |leg: FuzzRustLeg, label| {
                let _timer = crate::lang::Profile::start(label);
                outcomes_cache.batch(
                    OutcomeBatchKey::FuzzRust(FuzzRustChunkKey {
                        leg,
                        bundle_digest: &bundled_core.semantic_digest,
                        seed,
                        chunk_index: chunk_id as u64,
                    }),
                    || {
                        evaluate_core_leg_batch_with_hooks(
                            leg.leg(),
                            &bundled_core,
                            &test_refs,
                            &BTreeMap::new(),
                        )
                    },
                )
            };
            let native = run(FuzzRustLeg::Native, "fuzz.native")?;
            let compiled = lean
                .then(|| run(FuzzRustLeg::Lean, "fuzz.lean"))
                .transpose()?;
            Ok::<_, LangError>((native, compiled))
        });
        for (chunk, result) in chunks.into_iter().zip(results) {
            let (native, compiled) = result?;
            for (leg, outputs) in [("rust-native", Some(native)), ("rust-lean", compiled)] {
                let Some(outputs) = outputs else { continue };
                check_batch_length(leg, chunk.len(), outputs.len())?;
                for (&idx, out) in chunk.iter().zip(&outputs) {
                    let got = canonical_outcome_to_oracle_str(out);
                    if let Some(expected) = &rust_outcomes[idx]
                        && got != *expected
                    {
                        case_failed[idx] = true;
                        push_failure(
                            &mut failures,
                            format!(
                                "{}: {leg} disagreed with rust-core-eval (core=`{expected}`, {leg}=`{got}`)",
                                cases[idx].id
                            ),
                        );
                    }
                }
            }
        }
        legs_checked.push("rust-native".to_owned());
        if lean {
            legs_checked.push("rust-lean".to_owned());
        }
    }

    let failed = case_failed.iter().filter(|&&f| f).count();
    let passed = total_programs - failed;

    let summary = FuzzAuditSummary {
        seed,
        total_programs,
        well_typed_programs: WELL_TYPED_COUNT,
        corrupted_programs: CORRUPTED_COUNT,
        alpha_pairs: ALPHA_PAIR_COUNT,
        passed,
        failed,
        legs_checked,
        failures,
    };

    if summary.failed == 0
        && let (Some(cache), Some(key)) = (artifact_cache, summary_cache_key.as_ref())
    {
        store_summary(cache, key, &summary)?;
    }

    Ok(summary)
}

fn canonical_outcome_to_oracle_str(out: &CanonicalOutcome) -> String {
    match out {
        CanonicalOutcome::Finished { value } => format!("ok:{value}"),
        CanonicalOutcome::Refused { code, .. } => format!("refused:{code}"),
        CanonicalOutcome::Error { message } => format!("error:{message}"),
        CanonicalOutcome::Incomplete { reason } => format!("incomplete:{reason}"),
        CanonicalOutcome::NotRun { reason } => format!("not-run:{reason}"),
        CanonicalOutcome::NotApplicable => "not-applicable".to_owned(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spec_batch_rejects_short_and_extra_responses() {
        for actual in [1, 3] {
            let err = check_batch_length("spec-native", 2, actual).expect_err("mismatched batch");
            assert!(
                err.to_string()
                    .contains("spec-native batch length mismatch")
            );
        }
        check_batch_length("spec-native", 2, 2).expect("exact batch");
    }

    #[test]
    fn fuzz_keys_fold_hooks_digest_and_effective_legs() {
        let empty_hooks = compute_hooks_digest(&BTreeMap::new());
        let other_hooks = "f".repeat(64);
        let key = |hooks: &str, lean: bool| {
            summary_key(ToolchainId::ephemeral(), "spec", "eval", 7, hooks, lean).digest()
        };
        assert_eq!(key(&empty_hooks, false), key(&empty_hooks, false));
        assert_ne!(key(&empty_hooks, false), key(&other_hooks, false));
        assert_ne!(key(&empty_hooks, false), key(&empty_hooks, true));
        assert_eq!(FuzzSummaryKey::SCHEMA, 3);

        let vector: &[u8] = b"fn a() -> U8 { 1 }";
        let vector_key = |hooks: &str| {
            spec_shared_key("spec", "eval", hooks).vector_keys(&ToolchainId::ephemeral(), &[vector])
        };
        assert_eq!(vector_key(&empty_hooks), vector_key(&empty_hooks));
        assert_ne!(vector_key(&empty_hooks), vector_key(&other_hooks));
    }

    #[test]
    fn spec_fuzz_vectors_are_cached_per_hooks_digest() {
        use crate::lang::cache::MemoryCache;
        let cache = MemoryCache::new();
        let sources: [&[u8]; 2] = [b"fn a() -> U8 { 1 }", b"fn bb() -> U8 { 2 }"];
        let runs = std::cell::Cell::new(0_usize);
        let run = |hooks: &str| {
            Outcomes::new(Some(&cache))
                .per_vector(spec_shared_key("spec", "eval", hooks), &sources, |miss| {
                    runs.set(runs.get() + miss.len());
                    miss.iter()
                        .map(|&i| CanonicalOutcome::Finished {
                            value: format!("v{i}"),
                        })
                        .collect()
                })
                .expect("per-vector");
        };
        let empty_hooks = compute_hooks_digest(&BTreeMap::new());
        run(&empty_hooks);
        run(&empty_hooks);
        assert_eq!(runs.get(), 2);
        run(&"0".repeat(64));
        assert_eq!(runs.get(), 4, "a different hook provider must miss");
    }

    #[test]
    fn cached_fuzz_summary_must_account_for_the_entire_batch() {
        use crate::lang::cache::MemoryCache;
        let cache = MemoryCache::new();
        let key = FuzzSummaryKey {
            base_digest: "test",
            eval_fn: "eval",
            seed: DEFAULT_FUZZ_SEED,
            tables_digest: [0; 32],
            lean_leg: false,
            hooks_digest: "",
        }
        .to_cache_key(ToolchainId::ephemeral());
        assert!(read_summary(&cache, &key).expect("miss").is_none());
        store_summary(&cache, &key, &FuzzAuditSummary::default()).expect("write");
        assert!(
            read_summary(&cache, &key)
                .expect("a partial summary is a miss, not a failure")
                .is_none()
        );
        let full = FuzzAuditSummary {
            total_programs: WELL_TYPED_COUNT + CORRUPTED_COUNT + ALPHA_PAIR_COUNT * 2,
            ..FuzzAuditSummary::default()
        };
        store_summary(&cache, &key, &full).expect("rewrite");
        assert_eq!(
            read_summary(&cache, &key).expect("hit").map(|s| s.total_programs),
            Some(full.total_programs)
        );
    }

    #[test]
    fn generated_fuzz_corpus_elaborates_and_evaluates_soundly_in_rust() {
        let mut rng = Rng::new(DEFAULT_FUZZ_SEED);
        let mut bundle_src = String::new();
        for i in 0..70 {
            let c = gen_well_typed(&mut rng, i, None);
            let (out, _, core_opt) = eval_rust_core_safe(&c.src).expect("must not fail or panic");
            assert!(
                core_opt.is_some(),
                "well-typed case {} refused statically: {out}\nsrc:\n{}",
                c.id,
                c.src
            );
            if let (Some(d), Some(e)) = (&c.bundle_decls, &c.bundle_test_expr) {
                bundle_src.push_str(d);
                let _ = writeln!(bundle_src, "test b_{i} {{ {e} }}");
            }
        }
        let parsed = parse_program(&bundle_src).expect("bundle must parse");
        let _ = check_and_elaborate(&parsed).expect("bundle must elaborate");

        for i in 0..24 {
            let c = gen_corrupted(&mut rng, i);
            let (out, _, _) = eval_rust_core_safe(&c.src).expect("corrupted must not panic");
            assert!(
                out.starts_with("refused:"),
                "corrupted case {} should refuse, got `{out}`",
                c.id
            );
        }
    }
}
