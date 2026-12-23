//! Pure builtin hook evaluation for strictly-symbolic simplification (`INT.*`, `BOOL.*`,
//! `STRING.*`, `BYTES.*`, `KEQUAL.*`, `LIST.*`, `SET.*`, `MAP.*`, `MINT.*`, and `FLOAT.*`).

use std::cmp::Ordering;
use std::sync::Arc;

use smallvec::SmallVec;

use kayo_hooks::bytes_string::{
    MAX_BYTES_RESULT_LEN, bool_and, bool_eq, bool_implies, bool_ne, bool_not, bool_or, bool_xor,
    bytes_concat, bytes_get, bytes_length, bytes_memset, bytes_replace_at, bytes_reverse,
    bytes_substr, bytes_to_hex, bytes_to_int, bytes_to_string_latin1, bytes_update,
    decode_bytes_by_name, encode_string_by_name, int_to_bytes, pad_left, pad_right, string_chr,
    string_concat, string_count_all_occurrences, string_find, string_find_char, string_length,
    string_ord, string_replace, string_replace_all, string_replace_first, string_rfind,
    string_rfind_char, string_substr, string_to_bytes_latin1,
};
use kayo_hooks::{
    Endianness, ExactFloat, ExactFloatError, ExactResult, FloatFormat, FloatLiteral,
    FloatValueKind, HookDomain, HookError, HookId, MAX_EXACT_EXPONENT_BITS, MAX_EXACT_PRECISION,
    MIntValue, Signedness, SmallInt, descriptor,
};

use crate::native::definedness::{
    Apartness, DefinednessResult, FloatValueClass, check_term_definedness_with_table,
    check_terms_apart_with_table, contains_held_invalid_domain_value, infer_float_class,
};
use crate::native::hooks_extra::{
    eval_buffer_hook, eval_id_hook, eval_json_hook, eval_kreflection_hook, eval_rangemap_hook,
    eval_rat_hook, eval_string_float_format,
};
use crate::native::collections::{PersistentMap, PersistentSet};
use crate::native::matcher::conjoin_predicates;
use crate::native::predicate::{Predicate, PredicateKind};
use crate::native::simplify::PollTracker;
use crate::native::symbol::{SortId, Symbol, SymbolTable};
use crate::native::term::{Term, TermFlags, TermKind, cmp_term};
use crate::native::tls::ExecutionTls;
use crate::request::ReadingPolicy;

const MAX_LIST_MAKE_LEN: usize = 10_000_000;

/// Number of collection elements (`List`, `Set`, `Map`, `RangeMap`) covered by one extra poll.
pub(crate) const COLLECTION_POLL_UNIT: u64 = 16;

/// Number of string or byte characters covered by one extra poll.
pub(crate) const BYTES_POLL_UNIT: u64 = 64;

/// Bit-length threshold above which arbitrary-precision integer hooks incur extra polls.
pub(crate) const BIGINT_POLL_THRESHOLD_BITS: u64 = 1024;

/// Number of integer bits covered by one extra poll once [`BIGINT_POLL_THRESHOLD_BITS`] is
/// exceeded.
pub(crate) const BIGINT_POLL_UNIT_BITS: u64 = 256;

fn usize_to_u64(len: usize) -> u64 {
    u64::try_from(len).unwrap_or(u64::MAX)
}

fn collection_arg_len(term: &Term) -> u64 {
    match term.kind() {
        TermKind::BuiltinList { items, .. } => usize_to_u64(items.len()),
        TermKind::BuiltinSet { elements, .. } => usize_to_u64(elements.len()),
        TermKind::BuiltinMap { entries, .. } => usize_to_u64(entries.len()),
        _ => 0,
    }
}

fn sum_collection_lens(args: &[Term]) -> u64 {
    args.iter()
        .fold(0_u64, |acc, arg| acc.saturating_add(collection_arg_len(arg)))
}

fn string_or_bytes_arg_len(term: &Term) -> u64 {
    match term.kind() {
        TermKind::String(s) => usize_to_u64(s.len()),
        TermKind::Bytes(b) => usize_to_u64(b.len()),
        _ => 0,
    }
}

fn sum_string_or_bytes_lens(args: &[Term]) -> u64 {
    args.iter().fold(0_u64, |acc, arg| {
        acc.saturating_add(string_or_bytes_arg_len(arg))
    })
}

fn nonneg_bounded_count(term: &Term, max_valid: usize) -> u64 {
    match term.kind() {
        TermKind::Int(n) if !n.is_negative() => n
            .to_usize()
            .filter(|&len| len <= max_valid)
            .map_or(0, usize_to_u64),
        _ => 0,
    }
}

fn mint_bounded_count(term: &Term, max_valid: usize) -> u64 {
    parse_mint_term(term)
        .and_then(|mv| mv.uvalue().to_usize())
        .filter(|&len| len <= max_valid)
        .map_or(0, usize_to_u64)
}

fn is_hook_canonical(symbol: &Symbol, expected: &str) -> bool {
    symbol
        .hook()
        .and_then(descriptor)
        .is_some_and(|d| d.canonical_name == expected)
}

fn buffer_work_bytes(hook_name: &str, args: &[Term]) -> u64 {
    match (hook_name, args) {
        ("BUFFER.concat", [buf, chunk]) => {
            let mut total = string_or_bytes_arg_len(chunk);
            if let TermKind::Application {
                symbol,
                args: inner,
            } = buf.kind()
                && inner.len() == 2
                && is_hook_canonical(symbol, "BUFFER.concat")
            {
                total = total.saturating_add(string_or_bytes_arg_len(&inner[1]));
            }
            total
        }
        ("BUFFER.toString", [buf]) => {
            let mut total = 0_u64;
            let mut cur = buf;
            loop {
                match cur.kind() {
                    TermKind::Application {
                        symbol,
                        args: inner,
                    } if inner.len() == 2 && is_hook_canonical(symbol, "BUFFER.concat") => {
                        total = total.saturating_add(string_or_bytes_arg_len(&inner[1]));
                        cur = &inner[0];
                    }
                    TermKind::String(s) => {
                        total = total.saturating_add(usize_to_u64(s.len()));
                        break;
                    }
                    _ => break,
                }
            }
            total
        }
        _ => 0,
    }
}

fn rangemap_arg_len(term: &Term) -> u64 {
    let mut total = 0_u64;
    let mut stack = vec![term];
    while let Some(node) = stack.pop() {
        match node.kind() {
            TermKind::BuiltinSet { elements, .. } => {
                total = total.saturating_add(usize_to_u64(elements.len()));
            }
            TermKind::Application { symbol, args } => {
                if args.len() == 2 && is_hook_canonical(symbol, "RANGEMAP.concat") {
                    stack.push(&args[1]);
                    stack.push(&args[0]);
                } else if args.len() == 2 && is_hook_canonical(symbol, "RANGEMAP.elementRng") {
                    total = total.saturating_add(1);
                }
            }
            _ => {}
        }
    }
    total
}

fn bigint_work_polls(args: &[Term]) -> u64 {
    let max_bits = args
        .iter()
        .filter_map(|arg| match arg.kind() {
            TermKind::Int(n) => Some(n.bit_len()),
            _ => None,
        })
        .max()
        .unwrap_or(0);
    if max_bits > BIGINT_POLL_THRESHOLD_BITS {
        max_bits / BIGINT_POLL_UNIT_BITS
    } else {
        0
    }
}

fn collection_hook_work_cost(hook_name: &str, args: &[Term]) -> Option<u64> {
    let cost = match hook_name {
        "SET.in"
        | "SET.size"
        | "SET.choice"
        | "MAP.in_keys"
        | "MAP.lookup"
        | "MAP.lookupOrDefault"
        | "MAP.choice"
        | "MAP.size"
        | "LIST.get"
        | "LIST.getMInt"
        | "LIST.size"
        | "LIST.sizeMInt"
        | "RANGEMAP.in_keys"
        | "RANGEMAP.lookup"
        | "RANGEMAP.lookupOrDefault"
        | "RANGEMAP.find_range"
        | "RANGEMAP.size"
        | "RANGEMAP.choice" => 0,
        "SET.concat"
        | "SET.union"
        | "SET.difference"
        | "SET.intersection"
        | "SET.inclusion"
        | "SET.set2list"
        | "SET.list2set"
        | "MAP.concat"
        | "MAP.difference"
        | "MAP.inclusion"
        | "MAP.update"
        | "MAP.updateAll"
        | "MAP.remove"
        | "MAP.removeAll"
        | "MAP.keys"
        | "MAP.keys_list"
        | "MAP.values"
        | "LIST.concat"
        | "LIST.push"
        | "LIST.in"
        | "LIST.range"
        | "LIST.updateAll"
        | "LIST.update"
        | "LIST.updateMInt" => sum_collection_lens(args) / COLLECTION_POLL_UNIT,
        "LIST.make" => match args {
            [count, _] => nonneg_bounded_count(count, MAX_LIST_MAKE_LEN) / COLLECTION_POLL_UNIT,
            _ => 0,
        },
        "LIST.fill" => match args {
            [dest, _, count, _] => {
                let dest_len = match dest.kind() {
                    TermKind::BuiltinList { items, .. } => items.len(),
                    _ => 0,
                };
                let requested = nonneg_bounded_count(count, dest_len);
                usize_to_u64(dest_len).saturating_add(requested) / COLLECTION_POLL_UNIT
            }
            _ => 0,
        },
        "RANGEMAP.concat"
        | "RANGEMAP.difference"
        | "RANGEMAP.inclusion"
        | "RANGEMAP.keys"
        | "RANGEMAP.keys_list"
        | "RANGEMAP.values"
        | "RANGEMAP.updateRng"
        | "RANGEMAP.removeRng"
        | "RANGEMAP.removeAll"
        | "RANGEMAP.updateAll" => {
            let total = args
                .iter()
                .fold(0_u64, |acc, arg| acc.saturating_add(rangemap_arg_len(arg)));
            total / COLLECTION_POLL_UNIT
        }
        _ => return None,
    };
    Some(cost)
}

fn bytes_string_hook_work_cost(hook_name: &str, args: &[Term]) -> Option<u64> {
    let cost = match hook_name {
        "STRING.concat"
        | "STRING.substr"
        | "STRING.find"
        | "STRING.rfind"
        | "STRING.findChar"
        | "STRING.rfindChar"
        | "STRING.replace"
        | "STRING.replaceAll"
        | "STRING.replaceFirst"
        | "STRING.countAllOccurrences"
        | "STRING.string2int"
        | "STRING.string2base"
        | "STRING.string2float"
        | "STRING.string2token"
        | "STRING.length"
        | "STRING.eq"
        | "STRING.ne"
        | "STRING.lt"
        | "STRING.le"
        | "STRING.gt"
        | "STRING.ge"
        | "BYTES.concat"
        | "BYTES.substr"
        | "BYTES.substrMInt"
        | "BYTES.reverse"
        | "BYTES.bytes2int"
        | "BYTES.bytes2string"
        | "BYTES.string2bytes"
        | "BYTES.bytes2hex"
        | "BYTES.encodeBytes"
        | "BYTES.decodeBytes"
        | "BYTES.update"
        | "BYTES.updateMInt"
        | "BYTES.replaceAt"
        | "BYTES.replaceAtMInt"
        | "MINT.bytes2MInt"
        | "JSON.isValid"
        | "JSON.parse"
        | "JSON.string2json"
        | "JSON.json2string"
        | "JSON.unparse"
        | "KRYPTO.keccak256"
        | "KRYPTO.keccak256raw"
        | "HASH.keccak256" => sum_string_or_bytes_lens(args) / BYTES_POLL_UNIT,
        "BYTES.padLeft" | "BYTES.padRight" => match args {
            [raw, target_len, _] => string_or_bytes_arg_len(raw)
                .saturating_add(nonneg_bounded_count(target_len, MAX_BYTES_RESULT_LEN))
                / BYTES_POLL_UNIT,
            _ => 0,
        },
        "BYTES.padLeftMInt" | "BYTES.padRightMInt" => match args {
            [raw, target_len, _] => string_or_bytes_arg_len(raw)
                .saturating_add(mint_bounded_count(target_len, MAX_BYTES_RESULT_LEN))
                / BYTES_POLL_UNIT,
            _ => 0,
        },
        "BYTES.int2bytes" => match args {
            [target_len, val, _] => {
                let target_polls =
                    nonneg_bounded_count(target_len, MAX_BYTES_RESULT_LEN) / BYTES_POLL_UNIT;
                target_polls.saturating_add(bigint_work_polls(std::slice::from_ref(val)))
            }
            _ => 0,
        },
        "BYTES.memset" => match args {
            [dest, _, count, _] => {
                let dest_len = match dest.kind() {
                    TermKind::Bytes(b) => b.len(),
                    _ => 0,
                };
                let fill_len = nonneg_bounded_count(count, dest_len);
                usize_to_u64(dest_len).saturating_add(fill_len) / BYTES_POLL_UNIT
            }
            _ => 0,
        },
        "BUFFER.concat" | "BUFFER.toString" => buffer_work_bytes(hook_name, args) / BYTES_POLL_UNIT,
        "STRING.int2string" | "STRING.base2string" => bigint_work_polls(args),
        _ => return None,
    };
    Some(cost)
}

/// Computes the extra poll cost (beyond the base `1` poll) for linear or superlinear pure
/// builtin hooks so that each poll bounds CPU work by a strict constant.
#[must_use]
pub(crate) fn hook_work_cost(hook_name: &str, args: &[Term]) -> u64 {
    if let Some(cost) = collection_hook_work_cost(hook_name, args) {
        return cost;
    }
    if let Some(cost) = bytes_string_hook_work_cost(hook_name, args) {
        return cost;
    }
    if hook_name.starts_with("INT.") {
        return bigint_work_polls(args);
    }
    0
}

/// Outcome of evaluating a pure builtin hook on simplified argument terms.
#[derive(Debug)]
pub(crate) enum HookEval {
    /// Hook evaluated soundly to a concrete or algebraically reduced [`Term`].
    Result(Term),
    /// Hook evaluated soundly to `term` conditioned on `guard` (e.g. `\ceil` of dropped partial
    /// function subterms).
    ResultWithGuard(Term, Predicate),
    /// Hook evaluated soundly to domain undefinedness (`\bottom{sort}()`).
    Bottom(SortId),
    /// Arguments were symbolic or unsupported; preserve the original application term.
    Symbolic,
    /// Concrete arguments exceeded a host capacity limit (for example `LIST.make` count or
    /// `INT.pow`/`BYTES.padLeft`/`JSON` nesting depth bound); execution must halt immediately.
    HostRefused(String),
    /// Allocation would exceed `ExecutionBudget::max_memory_bytes` or failed to reserve memory.
    MemoryLimit(String),
}

/// Typed hook evaluation result distinguishing concrete values, domain bottom, symbolic residuals,
/// and host refusals.
#[expect(
    dead_code,
    reason = "typed alias exported for internal hook result callers"
)]
pub(crate) type HookResult = HookEval;

pub(crate) fn charge_hook_memory(
    bytes: u64,
    polls: Option<&mut PollTracker>,
    context: &str,
) -> Result<(), HookEval> {
    if let Some(tracker) = polls
        && tracker.charge_memory(bytes, context).is_err()
    {
        let detail = tracker.stop_detail().map_or_else(
            || format!("{context}: allocation of {bytes} bytes exceeded memory limit"),
            str::to_owned,
        );
        return Err(HookEval::MemoryLimit(detail));
    }
    Ok(())
}

fn try_alloc_vec<T>(
    len: usize,
    polls: Option<&mut PollTracker>,
    context: &str,
) -> Result<Vec<T>, HookEval> {
    let Some(bytes_usize) = len.checked_mul(std::mem::size_of::<T>()) else {
        return Err(HookEval::HostRefused(format!(
            "{context}: requested length {len} overflows address space"
        )));
    };
    charge_hook_memory(usize_to_u64(bytes_usize), polls, context)?;
    let mut vec = Vec::new();
    if vec.try_reserve_exact(len).is_err() {
        return Err(HookEval::MemoryLimit(format!(
            "{context}: host failed to allocate {bytes_usize} bytes for {len} elements"
        )));
    }
    Ok(vec)
}

fn check_bytes_target_len(
    name: &str,
    len: &SmallInt,
    polls: Option<&mut PollTracker>,
) -> Result<(), HookEval> {
    if len.is_negative() {
        return Ok(());
    }
    let Some(target) = len.to_usize().filter(|&l| l <= MAX_BYTES_RESULT_LEN) else {
        return Err(HookEval::HostRefused(format!(
            "{name}: requested length {len} exceeds host limit {MAX_BYTES_RESULT_LEN}"
        )));
    };
    charge_hook_memory(usize_to_u64(target), polls, name)
}

/// Exact byte length of `haystack` after replacing its first `limit` occurrences of `needle`
/// (all of them when `limit` is `None`), computed without allocating; `None` on overflow.
///
/// Follows the `STRING.replace*` hooks: an empty `needle` occurs before every code point and
/// once at the end, and non-empty occurrences are counted left to right without overlap.
fn replaced_string_len(
    haystack: &str,
    needle: &str,
    replacement: &str,
    limit: Option<usize>,
) -> Option<usize> {
    let available = if needle.is_empty() {
        haystack.chars().count().checked_add(1)?
    } else {
        haystack.matches(needle).count()
    };
    let hits = limit.map_or(available, |limit| limit.min(available));
    haystack
        .len()
        .checked_sub(hits.checked_mul(needle.len())?)?
        .checked_add(hits.checked_mul(replacement.len())?)
}

/// Refuses string results longer than [`MAX_BYTES_RESULT_LEN`] and charges the rest against the
/// memory budget before the result is built.
fn reserve_string_output(
    len: Option<usize>,
    polls: Option<&mut PollTracker>,
    context: &str,
) -> Result<(), HookEval> {
    let Some(len) = len.filter(|&len| len <= MAX_BYTES_RESULT_LEN) else {
        return Err(HookEval::HostRefused(format!(
            "{context}: result length exceeds host limit {MAX_BYTES_RESULT_LEN}"
        )));
    };
    charge_hook_memory(usize_to_u64(len), polls, context)
}

fn is_partial_fn_term(term: &Term) -> bool {
    matches!(term.kind(), TermKind::Application { symbol, .. } if symbol.is_function())
}

fn dropped_terms_guard<'a>(terms: impl IntoIterator<Item = &'a Term>) -> Option<Predicate> {
    let mut ceils = Vec::new();
    for term in terms {
        if term.is_ceil_free() {
            continue;
        }
        if is_partial_fn_term(term) {
            ceils.push(Predicate::ceil(term.clone()));
        } else {
            return None;
        }
    }
    Some(Predicate::and(ceils))
}

fn hook_result_with_optional_guard(term: Term, guard: Predicate) -> HookEval {
    if guard.is_true() {
        HookEval::Result(term)
    } else {
        HookEval::ResultWithGuard(term, guard)
    }
}

/// Evaluates a pure builtin hook identified by `hook_id` on `args`, remaining strictly sound on
/// symbolic terms.
pub(crate) fn eval_pure_hook(
    hook_id: HookId,
    symbol: &Symbol,
    args: &[Term],
    table: &SymbolTable,
) -> HookEval {
    eval_pure_hook_with_budget(hook_id, symbol, args, table, None)
}

/// Evaluates a pure builtin hook identified by `hook_id` on `args`, enforcing `polls`'s memory
/// budget on heap allocations and returning [`HookEval::HostRefused`] when concrete arguments
/// exceed host capacity.
///
/// Every hooked symbol is strict (`t30-hooks-strict`): the result carries `\ceil` of every
/// possibly-undefined argument that it does not already contain.
pub(crate) fn eval_pure_hook_with_budget(
    hook_id: HookId,
    symbol: &Symbol,
    args: &[Term],
    table: &SymbolTable,
    polls: Option<&mut PollTracker>,
) -> HookEval {
    let eval = dispatch_pure_hook(hook_id, symbol, args, table, polls);
    let is_lazy_control_hook = descriptor(hook_id).is_some_and(|desc| {
        matches!(
            desc.canonical_name,
            "KEQUAL.ite" | "BOOL.andThen" | "BOOL.orElse"
        )
    });
    if is_lazy_control_hook {
        eval
    } else {
        enforce_strict_arguments(eval, symbol.result_sort(), args, table)
    }
}

/// Strengthens a hook result with the definedness side-condition of every argument it drops.
///
/// A hook application denotes a value only when all of its arguments do (`t30-hooks-strict`).
/// When the reduced term no longer mentions a possibly-undefined argument (a short-circuited
/// Boolean operand, a discarded `KEQUAL.ite` branch, or an argument of a decided `KEQUAL.eq`),
/// its residual definedness condition is conjoined to the result guard, unless the result's own
/// definedness or the existing guard already requires it. An argument that is provably `\bottom`
/// collapses the application to `\bottom`.
pub(crate) fn enforce_strict_arguments(
    eval: HookEval,
    result_sort: SortId,
    args: &[Term],
    table: &SymbolTable,
) -> HookEval {
    if args.iter().all(Term::is_ceil_free) {
        return eval;
    }
    let (result, guard) = match eval {
        HookEval::Result(term) => (term, Predicate::truth()),
        HookEval::ResultWithGuard(term, guard) => (term, guard),
        other => return other,
    };
    match strict_arguments_guard(&result, guard, args, table) {
        Some(guard) => hook_result_with_optional_guard(result, guard),
        None => HookEval::Bottom(result_sort),
    }
}

/// Returns `guard` strengthened with the residual definedness condition of every argument that
/// `result` drops, or `None` when a dropped argument is provably `\bottom`.
pub(crate) fn strict_arguments_guard(
    result: &Term,
    guard: Predicate,
    args: &[Term],
    table: &SymbolTable,
) -> Option<Predicate> {
    if args.iter().all(Term::is_ceil_free) || matches!(result.kind(), TermKind::Bottom { .. }) {
        return Some(guard);
    }
    let mut implied: Vec<Predicate> = Vec::new();
    flatten_conjuncts(&guard, &mut implied);
    let mut required: Vec<Predicate> = Vec::new();
    let mut examined: SmallVec<[&Term; 4]> = SmallVec::new();
    for arg in args {
        if arg.is_ceil_free()
            || examined.iter().any(|seen| seen.ptr_eq(arg) || *seen == arg)
        {
            continue;
        }
        examined.push(arg);
        if result.contains_subterm(arg) || implied.iter().any(|p| is_ceil_of(p, arg)) {
            continue;
        }
        match check_term_definedness_with_table(arg, table, ReadingPolicy::strict()) {
            DefinednessResult::Defined => {}
            DefinednessResult::Bottom => return None,
            DefinednessResult::Unknown(residual) => flatten_conjuncts(&residual, &mut required),
        }
    }
    if required.is_empty() {
        return Some(guard);
    }
    if !result.is_ceil_free()
        && let DefinednessResult::Unknown(result_residual) =
            check_term_definedness_with_table(result, table, ReadingPolicy::strict())
    {
        flatten_conjuncts(&result_residual, &mut implied);
    }
    let mut conjuncts = vec![guard];
    for condition in required {
        let already_required = implied.contains(&condition)
            || conjuncts.contains(&condition)
            || matches!(
                condition.kind(),
                PredicateKind::Ceil(sub) if result.contains_subterm(sub)
            );
        if !already_required {
            conjuncts.push(condition);
        }
    }
    Some(conjoin_predicates(conjuncts))
}

fn flatten_conjuncts(predicate: &Predicate, out: &mut Vec<Predicate>) {
    let mut stack = vec![predicate];
    while let Some(current) = stack.pop() {
        match current.kind() {
            PredicateKind::And(items) => stack.extend(items.iter().rev()),
            PredicateKind::True => {}
            _ => out.push(current.clone()),
        }
    }
}

fn is_ceil_of(predicate: &Predicate, term: &Term) -> bool {
    matches!(predicate.kind(), PredicateKind::Ceil(sub) if sub.ptr_eq(term) || sub == term)
}

fn dispatch_pure_hook(
    hook_id: HookId,
    symbol: &Symbol,
    args: &[Term],
    table: &SymbolTable,
    polls: Option<&mut PollTracker>,
) -> HookEval {
    let Some(desc) = descriptor(hook_id) else {
        return HookEval::Symbolic;
    };
    if !desc.is_pure() || usize::from(desc.arity) != args.len() {
        return HookEval::Symbolic;
    }
    let result_sort = symbol.result_sort();
    match desc.domain {
        HookDomain::Int => eval_int_hook(desc.canonical_name, result_sort, args, polls),
        HookDomain::Bool => eval_bool_hook(desc.canonical_name, result_sort, args),
        HookDomain::String => {
            eval_string_hook(desc.canonical_name, result_sort, args, symbol, table, polls)
        }
        HookDomain::Bytes => {
            eval_bytes_hook(desc.canonical_name, symbol, result_sort, args, table, polls)
        }
        HookDomain::Reflection => eval_reflection_hook(desc.canonical_name, result_sort, args, table),
        HookDomain::Collection => {
            eval_collection_hook(desc.canonical_name, result_sort, args, table, polls)
        }
        HookDomain::MInt => eval_mint_hook(desc.canonical_name, result_sort, args, table),
        HookDomain::Float => eval_float_hook(desc.canonical_name, symbol, result_sort, args),
        HookDomain::Id => eval_id_hook(desc.canonical_name, result_sort, args),
        HookDomain::Json => eval_json_hook(desc.canonical_name, result_sort, args, table),
        HookDomain::Rat => eval_rat_hook(desc.canonical_name, result_sort, args, table),
        HookDomain::Crypto => eval_crypto_hook(desc.canonical_name, result_sort, args),
        _ => HookEval::Symbolic,
    }
}

fn int_hook_result(
    result: Result<SmallInt, HookError>,
    result_sort: SortId,
    polls: Option<&mut PollTracker>,
) -> HookEval {
    match result {
        Ok(val) => {
            let bits = val.bit_len();
            if bits > 64
                && let Err(halt) = charge_hook_memory(bits.div_ceil(8), polls, "INT result")
            {
                return halt;
            }
            HookEval::Result(Term::int_literal(result_sort, val))
        }
        Err(HookError::DivisionByZero | HookError::DomainError(_)) => {
            HookEval::Result(Term::bottom(result_sort))
        }
        Err(HookError::ResultTooLarge { detail }) => HookEval::HostRefused(detail),
        Err(_) => HookEval::Symbolic,
    }
}

fn mint_hook_result(result: Result<MIntValue, HookError>, result_sort: SortId) -> HookEval {
    match result {
        Ok(val) => HookEval::Result(Term::valid_domain_value(result_sort, val.format_canonical())),
        Err(HookError::DivisionByZero | HookError::DomainError(_)) => {
            HookEval::Result(Term::bottom(result_sort))
        }
        Err(_) => HookEval::Symbolic,
    }
}

fn domain_err_or_symbolic(symbol: &Symbol, result_sort: SortId) -> HookEval {
    if symbol.is_total() || symbol.is_functional() {
        HookEval::Symbolic
    } else {
        HookEval::Result(Term::bottom(result_sort))
    }
}

fn is_canonical_key(term: &Term) -> bool {
    term.is_canonical_key()
}

fn all_defined_terms<'a>(terms: impl IntoIterator<Item = &'a Term>) -> bool {
    terms.into_iter().all(Term::is_ceil_free)
}

fn all_defined_except(terms: &[Term], keep_idx: usize) -> bool {
    terms
        .iter()
        .enumerate()
        .all(|(i, t)| i == keep_idx || t.is_ceil_free())
}

fn all_defined_map_entries(entries: &PersistentMap) -> bool {
    entries
        .iter()
        .all(|(k, v)| k.is_ceil_free() && v.is_ceil_free())
}

fn all_defined_map_except_key(entries: &PersistentMap, skip_key: &Term) -> bool {
    entries
        .iter()
        .all(|(k, v)| k.is_ceil_free() && (k == skip_key || v.is_ceil_free()))
}

fn all_canonical_keys<'a>(terms: impl IntoIterator<Item = &'a Term>) -> bool {
    terms.into_iter().all(is_canonical_key)
}

fn all_canonical_map_keys(entries: &PersistentMap) -> bool {
    entries.is_validated_distinct() || entries.iter().all(|(k, _)| is_canonical_key(k))
}

fn all_canonical_set_elems(elements: &PersistentSet) -> bool {
    elements.is_validated_distinct() || elements.iter().all(is_canonical_key)
}

/// Checks whether a raw (unvalidated) `PersistentMap` contains any duplicate canonical keys
/// (which collapses the map to `\bottom`), and collects apartness guards (`k != key`) for any
/// non-canonical/symbolic keys that might alias `key`.
enum MapKeyCheck {
    /// Duplicate key detected -> map collapses to `\bottom`.
    DuplicateBottom,
    /// Optional apartness guard needed against symbolic keys in an unvalidated map.
    Ok(Option<Predicate>),
}

fn check_raw_map_keys_against(entries: &PersistentMap, key: &Term) -> MapKeyCheck {
    if entries.is_validated_distinct() {
        return MapKeyCheck::Ok(None);
    }
    let mut seen_match = false;
    let mut guards = Vec::new();
    let mut canonical_keys: Vec<&Term> = Vec::new();
    for (k, _) in entries {
        if k == key {
            if seen_match {
                return MapKeyCheck::DuplicateBottom;
            }
            seen_match = true;
            continue;
        }
        if is_canonical_key(k) {
            canonical_keys.push(k);
        } else {
            guards.push(Predicate::not(Predicate::equals(k.clone(), key.clone())));
        }
    }
    if canonical_keys.len() > 1 {
        canonical_keys.sort_by(|a, b| cmp_term(a, b));
        for pair in canonical_keys.windows(2) {
            if pair[0] == pair[1] {
                return MapKeyCheck::DuplicateBottom;
            }
        }
    }
    if guards.is_empty() {
        MapKeyCheck::Ok(None)
    } else if guards.len() == 1 {
        MapKeyCheck::Ok(guards.pop())
    } else {
        MapKeyCheck::Ok(Some(Predicate::and(guards)))
    }
}

fn combine_guards(a: Option<Predicate>, b: Predicate) -> Predicate {
    match a {
        None => b,
        Some(g) if b.is_true() => g,
        Some(g) => Predicate::and(vec![g, b]),
    }
}

fn hook_result_with_opt_guard(term: Term, guard: Option<Predicate>) -> HookEval {
    match guard {
        None => HookEval::Result(term),
        Some(g) => hook_result_with_optional_guard(term, g),
    }
}

fn eval_crypto_hook(name: &str, result_sort: SortId, args: &[Term]) -> HookEval {
    let [arg] = args else {
        return HookEval::Symbolic;
    };
    let bytes: std::borrow::Cow<'_, [u8]> = match arg.kind() {
        TermKind::Bytes(b) => std::borrow::Cow::Borrowed(b.as_ref()),
        TermKind::String(s) => {
            let mut raw = Vec::with_capacity(s.len());
            for ch in s.chars() {
                let Ok(byte) = u8::try_from(u32::from(ch)) else {
                    return HookEval::Symbolic;
                };
                raw.push(byte);
            }
            std::borrow::Cow::Owned(raw)
        }
        _ => return HookEval::Symbolic,
    };
    match name {
        "KRYPTO.keccak256" | "HASH.keccak256" => {
            let digest = keccak256_bytes(&bytes);
            let mut hex = String::with_capacity(64);
            for byte in digest {
                let _ = std::fmt::Write::write_fmt(&mut hex, format_args!("{byte:02x}"));
            }
            HookEval::Result(Term::string_literal(result_sort, hex))
        }
        "KRYPTO.keccak256raw" => {
            let digest = keccak256_bytes(&bytes);
            HookEval::Result(Term::bytes_literal(result_sort, digest.to_vec()))
        }
        _ => HookEval::Symbolic,
    }
}

fn keccak256_bytes(message: &[u8]) -> [u8; 32] {
    const ROUND_CONSTANTS: [u64; 24] = [
        0x0000_0000_0000_0001,
        0x0000_0000_0000_8082,
        0x8000_0000_0000_808a,
        0x8000_0000_8000_8000,
        0x0000_0000_0000_808b,
        0x0000_0000_8000_0001,
        0x8000_0000_8000_8081,
        0x8000_0000_0000_8009,
        0x0000_0000_0000_008a,
        0x0000_0000_0000_0088,
        0x0000_0000_8000_8009,
        0x0000_0000_8000_000a,
        0x0000_0000_8000_808b,
        0x8000_0000_0000_008b,
        0x8000_0000_0000_8089,
        0x8000_0000_0000_8003,
        0x8000_0000_0000_8002,
        0x8000_0000_0000_0080,
        0x0000_0000_0000_800a,
        0x8000_0000_8000_000a,
        0x8000_0000_8000_8081,
        0x8000_0000_0000_8080,
        0x0000_0000_8000_0001,
        0x8000_0000_8000_8008,
    ];
    const ROTATIONS: [[u32; 5]; 5] = [
        [0, 36, 3, 41, 18],
        [1, 44, 10, 45, 2],
        [62, 6, 43, 15, 61],
        [28, 55, 25, 21, 56],
        [27, 20, 39, 8, 14],
    ];
    const RATE: usize = 136;

    let mut state = [0u64; 25];
    let (blocks, rem) = message.as_chunks::<RATE>();
    for block in blocks {
        let (words, _) = block.as_chunks::<8>();
        for (lane, word) in state.iter_mut().take(RATE / 8).zip(words) {
            *lane ^= u64::from_le_bytes(*word);
        }
        keccak_f1600(&mut state, &ROUND_CONSTANTS, &ROTATIONS);
    }
    let mut final_block = [0u8; RATE];
    final_block[..rem.len()].copy_from_slice(rem);
    final_block[rem.len()] ^= 0x01;
    final_block[RATE - 1] ^= 0x80;
    let (final_words, _) = final_block.as_chunks::<8>();
    for (lane, word) in state.iter_mut().take(RATE / 8).zip(final_words) {
        *lane ^= u64::from_le_bytes(*word);
    }
    keccak_f1600(&mut state, &ROUND_CONSTANTS, &ROTATIONS);

    let mut out = [0u8; 32];
    let (out_words, _) = out.as_chunks_mut::<8>();
    for (dst, &lane) in out_words.iter_mut().zip(state.iter().take(4)) {
        *dst = lane.to_le_bytes();
    }
    out
}

fn keccak_f1600(state: &mut [u64; 25], round_constants: &[u64; 24], rotations: &[[u32; 5]; 5]) {
    for &rc in round_constants {
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = state[x] ^ state[x + 5] ^ state[x + 10] ^ state[x + 15] ^ state[x + 20];
        }
        let mut d = [0u64; 5];
        for x in 0..5 {
            d[x] = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
        }
        let mut b = [0u64; 25];
        for x in 0..5 {
            for y in 0..5 {
                let v = (state[x + 5 * y] ^ d[x]).rotate_left(rotations[x][y]);
                b[y + 5 * ((2 * x + 3 * y) % 5)] = v;
            }
        }
        for x in 0..5 {
            for y in 0..5 {
                state[x + 5 * y] = b[x + 5 * y] ^ (!b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]);
            }
        }
        state[0] ^= rc;
    }
}

fn eval_int_hook(
    name: &str,
    result_sort: SortId,
    args: &[Term],
    polls: Option<&mut PollTracker>,
) -> HookEval {
    match (name, args) {
        ("INT.abs", [a]) => match a.kind() {
            TermKind::Int(v) => HookEval::Result(Term::int_literal(result_sort, v.abs())),
            _ => HookEval::Symbolic,
        },
        ("INT.not", [a]) => match a.kind() {
            TermKind::Int(v) => HookEval::Result(Term::int_literal(result_sort, v.bit_not())),
            _ => HookEval::Symbolic,
        },
        ("INT.log2", [a]) => match a.kind() {
            TermKind::Int(v) => int_hook_result(v.log2(), result_sort, polls),
            _ => HookEval::Symbolic,
        },
        (op, [a, b]) => match (a.kind(), b.kind()) {
            (TermKind::Int(x), TermKind::Int(y)) => eval_int_binary(op, result_sort, x, y, polls),
            _ => HookEval::Symbolic,
        },
        (op, [first, second, third]) => match (first.kind(), second.kind(), third.kind()) {
            (TermKind::Int(lhs), TermKind::Int(mid), TermKind::Int(rhs)) => match op {
                "INT.powmod" => {
                    if mid.is_negative() && !rhs.is_zero() {
                        if *lhs == SmallInt::ONE {
                            return int_hook_result(SmallInt::ONE.tmod(rhs), result_sort, polls);
                        }
                        if *lhs == SmallInt::from(-1_i64) {
                            let unit = if mid.bit_and(&SmallInt::ONE).is_zero() {
                                SmallInt::ONE
                            } else {
                                SmallInt::from(-1_i64)
                            };
                            return int_hook_result(unit.tmod(rhs), result_sort, polls);
                        }
                    }
                    int_hook_result(lhs.powmod(mid, rhs), result_sort, polls)
                }
                "INT.bitRange" => int_hook_result(lhs.bit_range(mid, rhs), result_sort, polls),
                "INT.signExtendBitRange" => {
                    int_hook_result(lhs.sign_extend_bit_range(mid, rhs), result_sort, polls)
                }
                _ => HookEval::Symbolic,
            },
            _ => HookEval::Symbolic,
        },
        _ => HookEval::Symbolic,
    }
}

fn eval_int_binary(
    op: &str,
    result_sort: SortId,
    x: &SmallInt,
    y: &SmallInt,
    polls: Option<&mut PollTracker>,
) -> HookEval {
    match op {
        "INT.add" => int_hook_result(Ok(x.add(y)), result_sort, polls),
        "INT.sub" => int_hook_result(Ok(x.sub(y)), result_sort, polls),
        "INT.mul" => int_hook_result(Ok(x.mul(y)), result_sort, polls),
        "INT.min" => HookEval::Result(Term::int_literal(result_sort, x.min(y))),
        "INT.max" => HookEval::Result(Term::int_literal(result_sort, x.max(y))),
        "INT.and" => HookEval::Result(Term::int_literal(result_sort, x.bit_and(y))),
        "INT.or" => HookEval::Result(Term::int_literal(result_sort, x.bit_or(y))),
        "INT.xor" => HookEval::Result(Term::int_literal(result_sort, x.bit_xor(y))),
        "INT.tdiv" => int_hook_result(x.tdiv(y), result_sort, polls),
        "INT.tmod" => int_hook_result(x.tmod(y), result_sort, polls),
        "INT.ediv" => int_hook_result(x.ediv(y), result_sort, polls),
        "INT.emod" => int_hook_result(x.emod(y), result_sort, polls),
        "INT.pow" => {
            if y.is_negative() {
                if *x == SmallInt::ONE {
                    return HookEval::Result(Term::int_literal(result_sort, SmallInt::ONE));
                }
                if *x == SmallInt::from(-1_i64) {
                    let unit = if y.bit_and(&SmallInt::ONE).is_zero() {
                        SmallInt::ONE
                    } else {
                        SmallInt::from(-1_i64)
                    };
                    return HookEval::Result(Term::int_literal(result_sort, unit));
                }
            }
            int_hook_result(x.pow(y), result_sort, polls)
        }
        "INT.shl" => int_hook_result(x.shl(y), result_sort, polls),
        "INT.shr" => int_hook_result(x.shr(y), result_sort, polls),
        "INT.eq" => HookEval::Result(Term::bool_literal(result_sort, x == y)),
        "INT.ne" => HookEval::Result(Term::bool_literal(result_sort, x != y)),
        "INT.lt" => HookEval::Result(Term::bool_literal(result_sort, x < y)),
        "INT.le" => HookEval::Result(Term::bool_literal(result_sort, x <= y)),
        "INT.gt" => HookEval::Result(Term::bool_literal(result_sort, x > y)),
        "INT.ge" => HookEval::Result(Term::bool_literal(result_sort, x >= y)),
        _ => HookEval::Symbolic,
    }
}

fn eval_bool_hook(name: &str, result_sort: SortId, args: &[Term]) -> HookEval {
    match (name, args) {
        ("BOOL.not", [a]) => match a.kind() {
            TermKind::Bool(v) => HookEval::Result(Term::bool_literal(result_sort, bool_not(*v))),
            _ => HookEval::Symbolic,
        },
        (op, [a, b]) => match (a.kind(), b.kind()) {
            (TermKind::Bool(x), TermKind::Bool(y)) => {
                let res = match op {
                    "BOOL.and" | "BOOL.andThen" => bool_and(*x, *y),
                    "BOOL.or" | "BOOL.orElse" => bool_or(*x, *y),
                    "BOOL.xor" => bool_xor(*x, *y),
                    "BOOL.implies" => bool_implies(*x, *y),
                    "BOOL.eq" => bool_eq(*x, *y),
                    "BOOL.ne" => bool_ne(*x, *y),
                    _ => return HookEval::Symbolic,
                };
                HookEval::Result(Term::bool_literal(result_sort, res))
            }
            (TermKind::Bool(false), _) if op == "BOOL.and" || op == "BOOL.andThen" => {
                HookEval::Result(Term::bool_literal(result_sort, false))
            }
            (TermKind::Bool(true), _) if op == "BOOL.and" || op == "BOOL.andThen" => {
                HookEval::Result(b.clone())
            }
            (TermKind::Bool(true), _) if op == "BOOL.or" || op == "BOOL.orElse" => {
                HookEval::Result(Term::bool_literal(result_sort, true))
            }
            (TermKind::Bool(false), _) if op == "BOOL.or" || op == "BOOL.orElse" => {
                HookEval::Result(b.clone())
            }
            (TermKind::Bool(false), _) if op == "BOOL.implies" => {
                HookEval::Result(Term::bool_literal(result_sort, true))
            }
            (TermKind::Bool(true), _) if op == "BOOL.implies" => HookEval::Result(b.clone()),
            _ => HookEval::Symbolic,
        },
        _ => HookEval::Symbolic,
    }
}

fn eval_string_hook(
    name: &str,
    result_sort: SortId,
    args: &[Term],
    symbol: &Symbol,
    table: &SymbolTable,
    polls: Option<&mut PollTracker>,
) -> HookEval {
    if name.starts_with("BUFFER.") {
        return eval_buffer_hook(name, result_sort, args, symbol, polls);
    }
    match args {
        [a] => eval_string_unary(name, symbol, result_sort, a, table, polls),
        [a, b] => eval_string_binary(name, result_sort, a, b, polls),
        [a, b, c] => eval_string_ternary(name, result_sort, a, b, c, polls),
        [a, b, c, d] => eval_string_quaternary(name, result_sort, a, b, c, d, polls),
        _ => HookEval::Symbolic,
    }
}

fn eval_string_unary(
    name: &str,
    symbol: &Symbol,
    result_sort: SortId,
    a: &Term,
    table: &SymbolTable,
    polls: Option<&mut PollTracker>,
) -> HookEval {
    match (name, a.kind()) {
        ("STRING.length", TermKind::String(s)) => {
            HookEval::Result(Term::int_literal(result_sort, string_length(s)))
        }
        ("STRING.chr", TermKind::Int(n)) => match string_chr(n) {
            Ok(ch) => HookEval::Result(Term::string_literal(result_sort, ch)),
            Err(_) => HookEval::Result(Term::bottom(result_sort)),
        },
        ("STRING.ord", TermKind::String(s)) => int_hook_result(string_ord(s), result_sort, polls),
        ("STRING.int2string", TermKind::Int(n)) => {
            let text = n.to_string();
            if let Err(halt) = charge_hook_memory(usize_to_u64(text.len()), polls, "STRING.int2string")
            {
                return halt;
            }
            HookEval::Result(Term::string_literal(result_sort, text))
        }
        ("STRING.string2int", TermKind::String(s)) => {
            int_hook_result(SmallInt::parse_radix(s, 10), result_sort, polls)
        }
        ("STRING.float2string", TermKind::DomainValue { value, .. }) => {
            HookEval::Result(Term::string_literal(result_sort, Arc::clone(value)))
        }
        ("STRING.token2string", TermKind::DomainValue { sort, value })
            if table.sort_hook_name(*sort).is_none() =>
        {
            HookEval::Result(Term::string_literal(result_sort, Arc::clone(value)))
        }
        ("STRING.string2token", TermKind::String(s)) => {
            let domain_tag = table.sort_hook_name(result_sort).or_else(|| {
                match table.sort(result_sort).map_or("", |sr| sr.name()) {
                    "SortInt" => Some("INT.Int"),
                    "SortBool" => Some("BOOL.Bool"),
                    "SortKVar" => Some("KVAR.KVar"),
                    _ => None,
                }
            });
            match domain_tag {
                Some("INT.Int") => match SmallInt::parse_radix(s, 10) {
                    Ok(n) => HookEval::Result(Term::int_literal(result_sort, n)),
                    Err(_) => HookEval::Symbolic,
                },
                Some("BOOL.Bool") => match s.as_ref() {
                    "true" => HookEval::Result(Term::bool_literal(result_sort, true)),
                    "false" => HookEval::Result(Term::bool_literal(result_sort, false)),
                    _ => HookEval::Symbolic,
                },
                Some("KVAR.KVar") => {
                    let mut chars = s.chars();
                    let valid = chars
                        .next()
                        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
                        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'');
                    if valid {
                        HookEval::Result(Term::valid_domain_value(result_sort, Arc::clone(s)))
                    } else {
                        HookEval::Symbolic
                    }
                }
                _ => HookEval::Result(Term::canonical_domain_value(result_sort, s, table)),
            }
        }
        ("STRING.string2float", TermKind::String(s)) => match FloatLiteral::parse(s) {
            Ok(lit) => HookEval::Result(Term::canonical_float_domain_value(result_sort, &lit, s)),
            Err(_) => domain_err_or_symbolic(symbol, result_sort),
        },
        _ => HookEval::Symbolic,
    }
}

fn eval_string_binary(
    name: &str,
    result_sort: SortId,
    a: &Term,
    b: &Term,
    polls: Option<&mut PollTracker>,
) -> HookEval {
    match (name, a.kind(), b.kind()) {
        ("STRING.concat", TermKind::String(x), TermKind::String(y)) => {
            let total = usize_to_u64(x.len()).saturating_add(usize_to_u64(y.len()));
            if let Err(halt) = charge_hook_memory(total, polls, "STRING.concat") {
                return halt;
            }
            HookEval::Result(Term::string_literal(result_sort, string_concat(x, y)))
        }
        ("STRING.countAllOccurrences", TermKind::String(x), TermKind::String(y)) => {
            HookEval::Result(Term::int_literal(
                result_sort,
                string_count_all_occurrences(x, y),
            ))
        }
        ("STRING.base2string", TermKind::Int(n), TermKind::Int(base)) => match base
            .to_u32()
            .ok_or_else(|| HookError::DomainError("invalid radix".into()))
            .and_then(|radix| n.to_radix_string(radix))
        {
            Ok(text) => {
                if let Err(halt) =
                    charge_hook_memory(usize_to_u64(text.len()), polls, "STRING.base2string")
                {
                    return halt;
                }
                HookEval::Result(Term::string_literal(result_sort, text))
            }
            Err(_) => HookEval::Result(Term::bottom(result_sort)),
        },
        ("STRING.string2base", TermKind::String(s), _) if s.is_empty() => {
            HookEval::Result(Term::bottom(result_sort))
        }
        ("STRING.string2base", TermKind::String(s), TermKind::Int(base)) => {
            let res = base
                .to_u32()
                .ok_or_else(|| HookError::DomainError("invalid radix".into()))
                .and_then(|radix| SmallInt::parse_radix(s, radix));
            int_hook_result(res, result_sort, polls)
        }
        ("STRING.eq", TermKind::String(x), TermKind::String(y)) => {
            HookEval::Result(Term::bool_literal(result_sort, x == y))
        }
        ("STRING.ne", TermKind::String(x), TermKind::String(y)) => {
            HookEval::Result(Term::bool_literal(result_sort, x != y))
        }
        ("STRING.lt", TermKind::String(x), TermKind::String(y)) => {
            HookEval::Result(Term::bool_literal(result_sort, x < y))
        }
        ("STRING.le", TermKind::String(x), TermKind::String(y)) => {
            HookEval::Result(Term::bool_literal(result_sort, x <= y))
        }
        ("STRING.gt", TermKind::String(x), TermKind::String(y)) => {
            HookEval::Result(Term::bool_literal(result_sort, x > y))
        }
        ("STRING.floatFormat", _, _) => eval_string_float_format(result_sort, a, b),
        ("STRING.ge", TermKind::String(x), TermKind::String(y)) => {
            HookEval::Result(Term::bool_literal(result_sort, x >= y))
        }
        _ => HookEval::Symbolic,
    }
}

fn eval_string_ternary(
    name: &str,
    result_sort: SortId,
    first: &Term,
    second: &Term,
    third: &Term,
    polls: Option<&mut PollTracker>,
) -> HookEval {
    match (name, first.kind(), second.kind(), third.kind()) {
        ("STRING.substr", TermKind::String(text), TermKind::Int(start), TermKind::Int(end)) => {
            let out = string_substr(text, start, end);
            if let Err(halt) = charge_hook_memory(usize_to_u64(out.len()), polls, "STRING.substr") {
                return halt;
            }
            HookEval::Result(Term::string_literal(result_sort, out))
        }
        (
            "STRING.find",
            TermKind::String(haystack),
            TermKind::String(needle),
            TermKind::Int(start),
        ) => HookEval::Result(Term::int_literal(
            result_sort,
            string_find(haystack, needle, start),
        )),
        (
            "STRING.rfind",
            TermKind::String(haystack),
            TermKind::String(needle),
            TermKind::Int(start),
        ) => HookEval::Result(Term::int_literal(
            result_sort,
            string_rfind(haystack, needle, start),
        )),
        (
            "STRING.findChar",
            TermKind::String(haystack),
            TermKind::String(chars),
            TermKind::Int(start),
        ) => HookEval::Result(Term::int_literal(
            result_sort,
            string_find_char(haystack, chars, start),
        )),
        (
            "STRING.rfindChar",
            TermKind::String(haystack),
            TermKind::String(chars),
            TermKind::Int(start),
        ) => HookEval::Result(Term::int_literal(
            result_sort,
            string_rfind_char(haystack, chars, start),
        )),
        (
            "STRING.replaceAll",
            TermKind::String(haystack),
            TermKind::String(needle),
            TermKind::String(replacement),
        ) => {
            let len = replaced_string_len(haystack, needle, replacement, None);
            if let Err(halt) = reserve_string_output(len, polls, "STRING.replaceAll") {
                return halt;
            }
            HookEval::Result(Term::string_literal(
                result_sort,
                string_replace_all(haystack, needle, replacement),
            ))
        }
        (
            "STRING.replaceFirst",
            TermKind::String(haystack),
            TermKind::String(needle),
            TermKind::String(replacement),
        ) => {
            let len = replaced_string_len(haystack, needle, replacement, Some(1));
            if let Err(halt) = reserve_string_output(len, polls, "STRING.replaceFirst") {
                return halt;
            }
            HookEval::Result(Term::string_literal(
                result_sort,
                string_replace_first(haystack, needle, replacement),
            ))
        }
        _ => HookEval::Symbolic,
    }
}

fn eval_string_quaternary(
    name: &str,
    result_sort: SortId,
    a: &Term,
    b: &Term,
    c: &Term,
    d: &Term,
    polls: Option<&mut PollTracker>,
) -> HookEval {
    match (name, a.kind(), b.kind(), c.kind(), d.kind()) {
        (
            "STRING.replace",
            TermKind::String(haystack),
            TermKind::String(needle),
            TermKind::String(replacement),
            TermKind::Int(count),
        ) => {
            if count.is_negative() {
                return HookEval::Result(Term::bottom(result_sort));
            }
            let len = replaced_string_len(haystack, needle, replacement, count.to_usize());
            if let Err(halt) = reserve_string_output(len, polls, "STRING.replace") {
                return halt;
            }
            match string_replace(haystack, needle, replacement, count) {
                Ok(out) => HookEval::Result(Term::string_literal(result_sort, out)),
                Err(_) => HookEval::Result(Term::bottom(result_sort)),
            }
        }
        _ => HookEval::Symbolic,
    }
}

fn parse_endianness(term: &Term, table: &SymbolTable) -> Option<Endianness> {
    match term.kind() {
        TermKind::Application { symbol, args } if args.is_empty() => {
            match symbol.name() {
                "LblbigEndianBytes" => return Some(Endianness::Big),
                "LbllittleEndianBytes" => return Some(Endianness::Little),
                _ => {}
            }
            if let Some(kw) = table.symbol_keyword(symbol.id()) {
                return match kw {
                    "bigEndianBytes" => Some(Endianness::Big),
                    "littleEndianBytes" => Some(Endianness::Little),
                    _ => None,
                };
            }
            None
        }
        _ => None,
    }
}

fn parse_signedness(term: &Term, table: &SymbolTable) -> Option<Signedness> {
    match term.kind() {
        TermKind::Application { symbol, args } if args.is_empty() => {
            match symbol.name() {
                "LblsignedBytes" => return Some(Signedness::Signed),
                "LblunsignedBytes" => return Some(Signedness::Unsigned),
                _ => {}
            }
            if let Some(kw) = table.symbol_keyword(symbol.id()) {
                return match kw {
                    "signedBytes" => Some(Signedness::Signed),
                    "unsignedBytes" => Some(Signedness::Unsigned),
                    _ => None,
                };
            }
            None
        }
        _ => None,
    }
}

fn parse_mint_term(term: &Term) -> Option<MIntValue> {
    match term.kind() {
        TermKind::DomainValue { value, .. } => MIntValue::parse_literal(value).ok(),
        _ => None,
    }
}

/// Native `MInt` of width `1..=64` with `value < 2^width`, denoting the same [`MIntValue`] that
/// [`parse_mint_term`] yields for its canonical `<unsigned>p<width>` spelling.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SmallMInt {
    width: u32,
    value: u64,
}

impl SmallMInt {
    const MAX_WIDTH: u32 = 64;

    const fn mask(width: u32) -> u64 {
        u64::MAX >> (Self::MAX_WIDTH - width)
    }

    /// Reduces `value` modulo `2^width`.
    const fn wrap(width: u32, value: u64) -> Self {
        Self {
            width,
            value: value & Self::mask(width),
        }
    }

    /// Reads a canonical spelling; every other spelling is left to [`parse_mint_term`].
    fn parse(term: &Term) -> Option<Self> {
        let TermKind::DomainValue { value, .. } = term.kind() else {
            return None;
        };
        let (digits, width) = value.rsplit_once(['p', 'P'])?;
        let width = width
            .parse::<u32>()
            .ok()
            .filter(|w| (1..=Self::MAX_WIDTH).contains(w))?;
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let value = digits.parse::<u64>().ok()?;
        (value <= Self::mask(width)).then_some(Self { width, value })
    }

    /// Two's-complement signed interpretation.
    const fn signed(self) -> i64 {
        let shift = Self::MAX_WIDTH - self.width;
        (self.value << shift).cast_signed() >> shift
    }

    fn term(self, sort: SortId) -> Term {
        Term::valid_domain_value(sort, format!("{}p{}", self.value, self.width))
    }

    /// `MINT.*` unary hooks; `None` defers to the [`MIntValue`] path.
    fn eval_unary(self, op: &str, result_sort: SortId) -> Option<HookEval> {
        let out = match op {
            "MINT.bitwidth" => Term::int_literal(result_sort, self.width),
            "MINT.uvalue" => Term::int_literal(result_sort, self.value),
            "MINT.svalue" => Term::int_literal(result_sort, self.signed()),
            "MINT.neg" => Self::wrap(self.width, self.value.wrapping_neg()).term(result_sort),
            "MINT.not" => Self::wrap(self.width, !self.value).term(result_sort),
            _ => return None,
        };
        Some(HookEval::Result(out))
    }

    /// `MINT.*` binary hooks over equal widths; `None` defers to the [`MIntValue`] path.
    fn eval_binary(self, op: &str, y: Self, result_sort: SortId) -> Option<HookEval> {
        debug_assert_eq!(self.width, y.width);
        let (x, w) = (self, self.width);
        let shift_out = y.value >= u64::from(w);
        let mint = |value: u64| Some(HookEval::Result(Self::wrap(w, value).term(result_sort)));
        let pick = |keep_x: bool| {
            let chosen = if keep_x { x } else { y };
            Some(HookEval::Result(chosen.term(result_sort)))
        };
        let flag = |b: bool| Some(HookEval::Result(Term::bool_literal(result_sort, b)));
        match op {
            "MINT.add" => mint(x.value.wrapping_add(y.value)),
            "MINT.sub" => mint(x.value.wrapping_sub(y.value)),
            "MINT.mul" => mint(x.value.wrapping_mul(y.value)),
            "MINT.and" => mint(x.value & y.value),
            "MINT.or" => mint(x.value | y.value),
            "MINT.xor" => mint(x.value ^ y.value),
            "MINT.shl" => mint(if shift_out { 0 } else { x.value << y.value }),
            "MINT.lshr" => mint(if shift_out { 0 } else { x.value >> y.value }),
            "MINT.ashr" => {
                let s = x.signed();
                let shifted = if shift_out { s >> 63 } else { s >> y.value };
                mint(shifted.cast_unsigned())
            }
            "MINT.udiv" if y.value != 0 => mint(x.value / y.value),
            "MINT.urem" if y.value != 0 => mint(x.value % y.value),
            "MINT.eq" => flag(x.value == y.value),
            "MINT.ne" => flag(x.value != y.value),
            "MINT.ult" => flag(x.value < y.value),
            "MINT.ule" => flag(x.value <= y.value),
            "MINT.ugt" => flag(x.value > y.value),
            "MINT.uge" => flag(x.value >= y.value),
            "MINT.slt" => flag(x.signed() < y.signed()),
            "MINT.sle" => flag(x.signed() <= y.signed()),
            "MINT.sgt" => flag(x.signed() > y.signed()),
            "MINT.sge" => flag(x.signed() >= y.signed()),
            "MINT.umax" => pick(x.value >= y.value),
            "MINT.umin" => pick(x.value <= y.value),
            "MINT.smax" => pick(x.signed() >= y.signed()),
            "MINT.smin" => pick(x.signed() <= y.signed()),
            _ => None,
        }
    }
}

fn eval_bytes_hook(
    name: &str,
    symbol: &Symbol,
    result_sort: SortId,
    args: &[Term],
    table: &SymbolTable,
    polls: Option<&mut PollTracker>,
) -> HookEval {
    match args {
        [] if name == "BYTES.empty" => {
            HookEval::Result(Term::bytes_literal(result_sort, Vec::new()))
        }
        [a] => eval_bytes_unary(name, symbol, result_sort, a, table, polls),
        [a, b] => eval_bytes_binary(name, symbol, result_sort, a, b, table, polls),
        [a, b, c] => eval_bytes_ternary(name, symbol, result_sort, (a, b, c), table, polls),
        [a, b, c, d] => eval_bytes_quaternary(name, symbol, result_sort, (a, b, c, d), polls),
        _ => HookEval::Symbolic,
    }
}

fn eval_bytes_unary(
    name: &str,
    symbol: &Symbol,
    result_sort: SortId,
    a: &Term,
    table: &SymbolTable,
    polls: Option<&mut PollTracker>,
) -> HookEval {
    match (name, a.kind()) {
        ("BYTES.length", TermKind::Bytes(b)) => {
            HookEval::Result(Term::int_literal(result_sort, bytes_length(b)))
        }
        ("BYTES.lengthMInt", TermKind::Bytes(b)) => {
            let Some(width) = table.mint_bitwidth(result_sort) else {
                return HookEval::Symbolic;
            };
            if width < 64 && b.len() >= (1usize << width) {
                return HookEval::Symbolic;
            }
            mint_hook_result(MIntValue::from_int(width, &bytes_length(b)), result_sort)
        }
        ("BYTES.reverse", TermKind::Bytes(b)) => {
            if let Err(halt) = charge_hook_memory(usize_to_u64(b.len()), polls, "BYTES.reverse") {
                return halt;
            }
            HookEval::Result(Term::bytes_literal(result_sort, bytes_reverse(b)))
        }
        ("BYTES.bytes2hex", TermKind::Bytes(b)) => {
            if b.iter().any(|&byte| (byte >> 4) >= 10 || (byte & 0x0f) >= 10) {
                HookEval::Symbolic
            } else {
                if let Err(halt) = charge_hook_memory(
                    usize_to_u64(b.len()).saturating_mul(2),
                    polls,
                    "BYTES.bytes2hex",
                ) {
                    return halt;
                }
                HookEval::Result(Term::string_literal(result_sort, bytes_to_hex(b)))
            }
        }
        ("BYTES.bytes2string", TermKind::Bytes(b)) => {
            if let Err(halt) = charge_hook_memory(usize_to_u64(b.len()), polls, "BYTES.bytes2string")
            {
                return halt;
            }
            HookEval::Result(Term::string_literal(
                result_sort,
                bytes_to_string_latin1(b),
            ))
        }
        ("BYTES.string2bytes", TermKind::String(s)) => {
            if let Err(halt) = charge_hook_memory(usize_to_u64(s.len()), polls, "BYTES.string2bytes")
            {
                return halt;
            }
            match string_to_bytes_latin1(s) {
                Ok(raw) => HookEval::Result(Term::bytes_literal(result_sort, raw)),
                Err(_) => domain_err_or_symbolic(symbol, result_sort),
            }
        }
        _ => HookEval::Symbolic,
    }
}

fn eval_bytes_binary(
    name: &str,
    symbol: &Symbol,
    result_sort: SortId,
    a: &Term,
    b: &Term,
    table: &SymbolTable,
    polls: Option<&mut PollTracker>,
) -> HookEval {
    match (name, a.kind(), b.kind()) {
        ("BYTES.concat", TermKind::Bytes(x), TermKind::Bytes(y)) => {
            let total = usize_to_u64(x.len()).saturating_add(usize_to_u64(y.len()));
            if let Err(halt) = charge_hook_memory(total, polls, "BYTES.concat") {
                return halt;
            }
            HookEval::Result(Term::bytes_literal(result_sort, bytes_concat(x, y)))
        }
        ("BYTES.get", TermKind::Bytes(raw), _) if raw.is_empty() => {
            domain_err_or_symbolic(symbol, result_sort)
        }
        ("BYTES.get", TermKind::Bytes(raw), TermKind::Int(idx)) => match bytes_get(raw, idx) {
            Ok(val) => HookEval::Result(Term::int_literal(result_sort, val)),
            Err(_) => domain_err_or_symbolic(symbol, result_sort),
        },
        ("BYTES.getMInt", TermKind::Bytes(raw), _) => {
            let Some(idx_m) = parse_mint_term(b) else {
                return HookEval::Symbolic;
            };
            let Some(width) = table.mint_bitwidth(result_sort) else {
                return HookEval::Symbolic;
            };
            match bytes_get(raw, &idx_m.uvalue()) {
                Ok(byte) => mint_hook_result(MIntValue::from_int(width, &byte), result_sort),
                Err(_) => domain_err_or_symbolic(symbol, result_sort),
            }
        }
        ("BYTES.encodeBytes", TermKind::String(enc), TermKind::String(text)) => {
            match encode_string_by_name(enc, text) {
                Ok(raw) => {
                    if let Err(halt) =
                        charge_hook_memory(usize_to_u64(raw.len()), polls, "BYTES.encodeBytes")
                    {
                        return halt;
                    }
                    HookEval::Result(Term::bytes_literal(result_sort, raw))
                }
                Err(_) => domain_err_or_symbolic(symbol, result_sort),
            }
        }
        ("BYTES.decodeBytes", TermKind::String(enc), TermKind::Bytes(raw)) => {
            match decode_bytes_by_name(enc, raw) {
                Ok(text) => {
                    if let Err(halt) =
                        charge_hook_memory(usize_to_u64(text.len()), polls, "BYTES.decodeBytes")
                    {
                        return halt;
                    }
                    HookEval::Result(Term::string_literal(result_sort, text))
                }
                Err(_) => domain_err_or_symbolic(symbol, result_sort),
            }
        }
        _ => HookEval::Symbolic,
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "complete ternary BYTES.* pure hook dispatch table"
)]
fn eval_bytes_ternary(
    name: &str,
    symbol: &Symbol,
    result_sort: SortId,
    (a, b, c): (&Term, &Term, &Term),
    table: &SymbolTable,
    polls: Option<&mut PollTracker>,
) -> HookEval {
    match (name, a.kind(), b.kind(), c.kind()) {
        ("BYTES.bytes2int", TermKind::Bytes(raw), _, _) => {
            let (Some(endian), Some(sign)) =
                (parse_endianness(b, table), parse_signedness(c, table))
            else {
                return HookEval::Symbolic;
            };
            int_hook_result(Ok(bytes_to_int(raw, endian, sign)), result_sort, polls)
        }
        ("BYTES.int2bytes", TermKind::Int(len), TermKind::Int(val), _) => {
            let Some(endian) = parse_endianness(c, table) else {
                return HookEval::Symbolic;
            };
            if let Err(halt) = check_bytes_target_len("BYTES.int2bytes", len, polls) {
                return halt;
            }
            match int_to_bytes(len, val, endian) {
                Ok(raw) => HookEval::Result(Term::bytes_literal(result_sort, raw)),
                Err(HookError::DomainError(_)) => domain_err_or_symbolic(symbol, result_sort),
                Err(HookError::ResultTooLarge { detail }) => HookEval::HostRefused(detail),
                Err(_) => HookEval::Symbolic,
            }
        }
        ("BYTES.update", TermKind::Bytes(raw), TermKind::Int(idx), TermKind::Int(val)) => {
            if let Err(halt) = charge_hook_memory(usize_to_u64(raw.len()), polls, "BYTES.update") {
                return halt;
            }
            match bytes_update(raw, idx, val) {
                Ok(updated) => HookEval::Result(Term::bytes_literal(result_sort, updated)),
                Err(_) => domain_err_or_symbolic(symbol, result_sort),
            }
        }
        ("BYTES.updateMInt", TermKind::Bytes(raw), _, _) => {
            let (Some(idx_m), Some(val_m)) = (parse_mint_term(b), parse_mint_term(c)) else {
                return HookEval::Symbolic;
            };
            if let Err(halt) = charge_hook_memory(usize_to_u64(raw.len()), polls, "BYTES.updateMInt")
            {
                return halt;
            }
            match bytes_update(raw, &idx_m.uvalue(), &val_m.uvalue()) {
                Ok(updated) => HookEval::Result(Term::bytes_literal(result_sort, updated)),
                Err(_) => domain_err_or_symbolic(symbol, result_sort),
            }
        }
        ("BYTES.replaceAt", TermKind::Bytes(dest), TermKind::Int(idx), TermKind::Bytes(src)) => {
            if let Err(halt) =
                charge_hook_memory(usize_to_u64(dest.len()), polls, "BYTES.replaceAt")
            {
                return halt;
            }
            match bytes_replace_at(dest, idx, src) {
                Ok(updated) => HookEval::Result(Term::bytes_literal(result_sort, updated)),
                Err(_) => domain_err_or_symbolic(symbol, result_sort),
            }
        }
        ("BYTES.replaceAtMInt", TermKind::Bytes(dest), _, TermKind::Bytes(src)) => {
            let Some(idx_m) = parse_mint_term(b) else {
                return HookEval::Symbolic;
            };
            if let Err(halt) =
                charge_hook_memory(usize_to_u64(dest.len()), polls, "BYTES.replaceAtMInt")
            {
                return halt;
            }
            match bytes_replace_at(dest, &idx_m.uvalue(), src) {
                Ok(updated) => HookEval::Result(Term::bytes_literal(result_sort, updated)),
                Err(_) => domain_err_or_symbolic(symbol, result_sort),
            }
        }
        ("BYTES.substr", TermKind::Bytes(raw), TermKind::Int(start), TermKind::Int(end)) => {
            match bytes_substr(raw, start, end) {
                Ok(sliced) => {
                    if let Err(halt) =
                        charge_hook_memory(usize_to_u64(sliced.len()), polls, "BYTES.substr")
                    {
                        return halt;
                    }
                    HookEval::Result(Term::bytes_literal(result_sort, sliced))
                }
                Err(_) => domain_err_or_symbolic(symbol, result_sort),
            }
        }
        ("BYTES.substrMInt", TermKind::Bytes(raw), _, _) => {
            let (Some(s_m), Some(e_m)) = (parse_mint_term(b), parse_mint_term(c)) else {
                return HookEval::Symbolic;
            };
            match bytes_substr(raw, &s_m.uvalue(), &e_m.uvalue()) {
                Ok(sliced) => {
                    if let Err(halt) =
                        charge_hook_memory(usize_to_u64(sliced.len()), polls, "BYTES.substrMInt")
                    {
                        return halt;
                    }
                    HookEval::Result(Term::bytes_literal(result_sort, sliced))
                }
                Err(_) => domain_err_or_symbolic(symbol, result_sort),
            }
        }
        ("BYTES.padLeft", TermKind::Bytes(raw), TermKind::Int(len), TermKind::Int(val)) => {
            if let Err(halt) = check_bytes_target_len("BYTES.padLeft", len, polls) {
                return halt;
            }
            match pad_left(raw, len, val) {
                Ok(padded) => HookEval::Result(Term::bytes_literal(result_sort, padded)),
                Err(HookError::DomainError(_)) => domain_err_or_symbolic(symbol, result_sort),
                Err(HookError::ResultTooLarge { detail }) => HookEval::HostRefused(detail),
                Err(_) => HookEval::Symbolic,
            }
        }
        ("BYTES.padLeftMInt", TermKind::Bytes(raw), _, _) => {
            let (Some(len_m), Some(val_m)) = (parse_mint_term(b), parse_mint_term(c)) else {
                return HookEval::Symbolic;
            };
            let len_u = len_m.uvalue();
            if let Err(halt) = check_bytes_target_len("BYTES.padLeftMInt", &len_u, polls) {
                return halt;
            }
            match pad_left(raw, &len_u, &val_m.uvalue()) {
                Ok(padded) => HookEval::Result(Term::bytes_literal(result_sort, padded)),
                Err(HookError::DomainError(_)) => domain_err_or_symbolic(symbol, result_sort),
                Err(HookError::ResultTooLarge { detail }) => HookEval::HostRefused(detail),
                Err(_) => HookEval::Symbolic,
            }
        }
        ("BYTES.padRight", TermKind::Bytes(raw), TermKind::Int(len), TermKind::Int(val)) => {
            if let Err(halt) = check_bytes_target_len("BYTES.padRight", len, polls) {
                return halt;
            }
            match pad_right(raw, len, val) {
                Ok(padded) => HookEval::Result(Term::bytes_literal(result_sort, padded)),
                Err(HookError::DomainError(_)) => domain_err_or_symbolic(symbol, result_sort),
                Err(HookError::ResultTooLarge { detail }) => HookEval::HostRefused(detail),
                Err(_) => HookEval::Symbolic,
            }
        }
        ("BYTES.padRightMInt", TermKind::Bytes(raw), _, _) => {
            let (Some(len_m), Some(val_m)) = (parse_mint_term(b), parse_mint_term(c)) else {
                return HookEval::Symbolic;
            };
            let len_u = len_m.uvalue();
            if let Err(halt) = check_bytes_target_len("BYTES.padRightMInt", &len_u, polls) {
                return halt;
            }
            match pad_right(raw, &len_u, &val_m.uvalue()) {
                Ok(padded) => HookEval::Result(Term::bytes_literal(result_sort, padded)),
                Err(HookError::DomainError(_)) => domain_err_or_symbolic(symbol, result_sort),
                Err(HookError::ResultTooLarge { detail }) => HookEval::HostRefused(detail),
                Err(_) => HookEval::Symbolic,
            }
        }
        _ => HookEval::Symbolic,
    }
}

fn eval_bytes_quaternary(
    name: &str,
    symbol: &Symbol,
    result_sort: SortId,
    (a, b, c, d): (&Term, &Term, &Term, &Term),
    polls: Option<&mut PollTracker>,
) -> HookEval {
    match (name, a.kind(), b.kind(), c.kind(), d.kind()) {
        (
            "BYTES.memset",
            TermKind::Bytes(dest),
            TermKind::Int(idx),
            TermKind::Int(count),
            TermKind::Int(val),
        ) => {
            if let Err(halt) = charge_hook_memory(usize_to_u64(dest.len()), polls, "BYTES.memset") {
                return halt;
            }
            match bytes_memset(dest, idx, count, val) {
                Ok(updated) => HookEval::Result(Term::bytes_literal(result_sort, updated)),
                Err(_) => domain_err_or_symbolic(symbol, result_sort),
            }
        }
        _ => HookEval::Symbolic,
    }
}

fn eval_reflection_hook(
    name: &str,
    result_sort: SortId,
    args: &[Term],
    table: &SymbolTable,
) -> HookEval {
    if name.starts_with("KREFLECTION.") {
        return eval_kreflection_hook(name, result_sort, args, table);
    }
    match (name, args) {
        ("KEQUAL.eq", [a, b]) => {
            if a.is_ceil_free() && (a.ptr_eq(b) || (a.cached_hash() == b.cached_hash() && a == b)) {
                return HookEval::Result(Term::bool_literal(result_sort, true));
            }
            if is_canonical_key(a) && is_canonical_key(b) {
                return HookEval::Result(Term::bool_literal(result_sort, a == b));
            }
            match check_terms_apart_with_table(a, b, table, ReadingPolicy::strict()) {
                Apartness::Apart => HookEval::Result(Term::bool_literal(result_sort, false)),
                Apartness::Equal => HookEval::Result(Term::bool_literal(result_sort, true)),
                Apartness::Unknown => HookEval::Symbolic,
            }
        }
        ("KEQUAL.ne", [a, b]) => {
            if a.is_ceil_free() && (a.ptr_eq(b) || (a.cached_hash() == b.cached_hash() && a == b)) {
                return HookEval::Result(Term::bool_literal(result_sort, false));
            }
            if is_canonical_key(a) && is_canonical_key(b) {
                return HookEval::Result(Term::bool_literal(result_sort, a != b));
            }
            match check_terms_apart_with_table(a, b, table, ReadingPolicy::strict()) {
                Apartness::Apart => HookEval::Result(Term::bool_literal(result_sort, true)),
                Apartness::Equal => HookEval::Result(Term::bool_literal(result_sort, false)),
                Apartness::Unknown => HookEval::Symbolic,
            }
        }
        ("KEQUAL.ite", [cond, then_branch, else_branch]) => match cond.kind() {
            TermKind::Bool(true) if !contains_held_invalid_domain_value(else_branch, table) => {
                if else_branch.is_ceil_free() {
                    HookEval::Result(then_branch.clone())
                } else {
                    HookEval::ResultWithGuard(
                        then_branch.clone(),
                        Predicate::ceil(else_branch.clone()),
                    )
                }
            }
            TermKind::Bool(false) if !contains_held_invalid_domain_value(then_branch, table) => {
                if then_branch.is_ceil_free() {
                    HookEval::Result(else_branch.clone())
                } else {
                    HookEval::ResultWithGuard(
                        else_branch.clone(),
                        Predicate::ceil(then_branch.clone()),
                    )
                }
            }
            _ => HookEval::Symbolic,
        },
        _ => HookEval::Symbolic,
    }
}

fn resolve_list_index(len: usize, idx: &SmallInt) -> Option<usize> {
    if idx.is_negative() {
        let len_int = SmallInt::from(len);
        let adjusted = len_int.add(idx);
        if adjusted.is_negative() {
            None
        } else {
            adjusted.to_usize().filter(|&i| i < len)
        }
    } else {
        idx.to_usize().filter(|&i| i < len)
    }
}

fn eval_collection_hook(
    name: &str,
    result_sort: SortId,
    args: &[Term],
    table: &SymbolTable,
    polls: Option<&mut PollTracker>,
) -> HookEval {
    if name.starts_with("LIST.") {
        return eval_list_hook(name, result_sort, args, table, polls);
    }
    let is_set = name.starts_with("SET.");
    if is_set || name.starts_with("MAP.") {
        let mut validity: SmallVec<[Validated; 3]> = SmallVec::with_capacity(args.len());
        for arg in args {
            match collapse_raw_duplicates(arg) {
                Ok(v) => validity.push(v),
                Err(Bottom) => return HookEval::Result(Term::bottom(result_sort)),
            }
        }
        return if is_set {
            eval_set_hook(name, result_sort, args, &validity, polls)
        } else {
            eval_map_hook(name, result_sort, args, &validity, polls)
        };
    }
    if name.starts_with("RANGEMAP.") {
        return eval_rangemap_hook(name, result_sort, args, table);
    }
    HookEval::Symbolic
}

#[expect(
    clippy::too_many_lines,
    reason = "complete LIST.* pure hook dispatch table"
)]
fn eval_list_hook(
    name: &str,
    result_sort: SortId,
    args: &[Term],
    table: &SymbolTable,
    polls: Option<&mut PollTracker>,
) -> HookEval {
    match (name, args) {
        ("LIST.unit", []) => HookEval::Result(Term::builtin_list(result_sort, [])),
        ("LIST.element", [a]) => HookEval::Result(Term::builtin_list(result_sort, [a.clone()])),
        ("LIST.concat", [a, b]) => match (a.kind(), b.kind()) {
            (TermKind::BuiltinList { items: la, .. }, _) if la.is_empty() => {
                HookEval::Result(b.clone())
            }
            (_, TermKind::BuiltinList { items: lb, .. }) if lb.is_empty() => {
                HookEval::Result(a.clone())
            }
            (TermKind::BuiltinList { items: la, .. }, TermKind::BuiltinList { items: lb, .. }) => {
                let Some(total) = la.len().checked_add(lb.len()) else {
                    return HookEval::HostRefused("LIST.concat length overflow".to_owned());
                };
                let mut combined = match try_alloc_vec::<Term>(total, polls, "LIST.concat") {
                    Ok(v) => v,
                    Err(halt) => return halt,
                };
                combined.extend(la.iter().cloned());
                combined.extend(lb.iter().cloned());
                HookEval::Result(Term::builtin_list(result_sort, combined))
            }
            _ => HookEval::Symbolic,
        },
        ("LIST.push", [elem, list]) => match list.kind() {
            TermKind::BuiltinList { items, .. } => {
                let Some(total) = items.len().checked_add(1) else {
                    return HookEval::HostRefused("LIST.push length overflow".to_owned());
                };
                let mut combined = match try_alloc_vec::<Term>(total, polls, "LIST.push") {
                    Ok(v) => v,
                    Err(halt) => return halt,
                };
                combined.push(elem.clone());
                combined.extend(items.iter().cloned());
                HookEval::Result(Term::builtin_list(result_sort, combined))
            }
            _ => HookEval::Symbolic,
        },
        ("LIST.size", [a]) => match a.kind() {
            TermKind::BuiltinList { items, .. } if a.is_ceil_free() || all_defined_terms(items) => {
                HookEval::Result(Term::int_literal(result_sort, items.len()))
            }
            _ => HookEval::Symbolic,
        },
        ("LIST.sizeMInt", [a]) => match a.kind() {
            TermKind::BuiltinList { items, .. } if a.is_ceil_free() || all_defined_terms(items) => {
                let Some(width) = table.mint_bitwidth(result_sort) else {
                    return HookEval::Symbolic;
                };
                if width < 64 && items.len() >= (1_usize << width) {
                    return HookEval::Result(Term::bottom(result_sort));
                }
                mint_hook_result(
                    MIntValue::from_int(width, &SmallInt::from(items.len())),
                    result_sort,
                )
            }
            _ => HookEval::Symbolic,
        },
        ("LIST.get", [list, idx]) => match (list.kind(), idx.kind()) {
            (TermKind::BuiltinList { items, .. }, TermKind::Int(i)) => {
                match resolve_list_index(items.len(), i) {
                    Some(pos) if list.is_ceil_free() || all_defined_except(items, pos) => {
                        HookEval::Result(items[pos].clone())
                    }
                    Some(_) => HookEval::Symbolic,
                    None => HookEval::Result(Term::bottom(result_sort)),
                }
            }
            _ => HookEval::Symbolic,
        },
        ("LIST.getMInt", [list, idx]) => match (list.kind(), parse_mint_term(idx)) {
            (TermKind::BuiltinList { items, .. }, Some(idx_m)) => {
                match resolve_list_index(items.len(), &idx_m.uvalue()) {
                    Some(pos) if list.is_ceil_free() || all_defined_except(items, pos) => {
                        HookEval::Result(items[pos].clone())
                    }
                    Some(_) => HookEval::Symbolic,
                    None => HookEval::Result(Term::bottom(result_sort)),
                }
            }
            _ => HookEval::Symbolic,
        },
        ("LIST.update", [list, idx, val]) => match (list.kind(), idx.kind()) {
            (TermKind::BuiltinList { items, .. }, TermKind::Int(i)) => {
                if i.is_negative() {
                    return HookEval::Result(Term::bottom(result_sort));
                }
                match i.to_usize().filter(|&p| p < items.len()) {
                    Some(pos) if items[pos].is_ceil_free() => {
                        let mut next = match try_alloc_vec::<Term>(items.len(), polls, "LIST.update")
                        {
                            Ok(v) => v,
                            Err(halt) => return halt,
                        };
                        next.extend(items.iter().cloned());
                        next[pos] = val.clone();
                        HookEval::Result(Term::builtin_list(result_sort, next))
                    }
                    Some(_) => HookEval::Symbolic,
                    None => HookEval::Result(Term::bottom(result_sort)),
                }
            }
            _ => HookEval::Symbolic,
        },
        ("LIST.updateMInt", [list, idx, val]) => match (list.kind(), parse_mint_term(idx)) {
            (TermKind::BuiltinList { items, .. }, Some(idx_m)) => {
                match idx_m.uvalue().to_usize().filter(|&p| p < items.len()) {
                    Some(pos) if items[pos].is_ceil_free() => {
                        let mut next =
                            match try_alloc_vec::<Term>(items.len(), polls, "LIST.updateMInt") {
                                Ok(v) => v,
                                Err(halt) => return halt,
                            };
                        next.extend(items.iter().cloned());
                        next[pos] = val.clone();
                        HookEval::Result(Term::builtin_list(result_sort, next))
                    }
                    Some(_) => HookEval::Symbolic,
                    None => HookEval::Result(Term::bottom(result_sort)),
                }
            }
            _ => HookEval::Symbolic,
        },
        ("LIST.in", [elem, list]) => match list.kind() {
            TermKind::BuiltinList { items, .. } => {
                if items.iter().any(|item| item == elem) {
                    if elem.is_ceil_free() && all_defined_terms(items) {
                        return HookEval::Result(Term::bool_literal(result_sort, true));
                    }
                    return HookEval::Symbolic;
                }
                if is_canonical_key(elem) && all_canonical_keys(items) {
                    return HookEval::Result(Term::bool_literal(result_sort, false));
                }
                HookEval::Symbolic
            }
            _ => HookEval::Symbolic,
        },
        ("LIST.make", [count, elem]) => match count.kind() {
            TermKind::Int(n) => {
                if n.is_negative() {
                    return HookEval::Result(Term::bottom(result_sort));
                }
                let Some(len) = n.to_usize().filter(|&l| l <= MAX_LIST_MAKE_LEN) else {
                    return HookEval::HostRefused(format!(
                        "LIST.make count {n} exceeds host limit {MAX_LIST_MAKE_LEN}"
                    ));
                };
                if len != 1 && !elem.is_ceil_free() {
                    return HookEval::Symbolic;
                }
                let mut items = match try_alloc_vec::<Term>(len, polls, "LIST.make") {
                    Ok(v) => v,
                    Err(halt) => return halt,
                };
                items.resize_with(len, || elem.clone());
                HookEval::Result(Term::builtin_list(result_sort, items))
            }
            _ => HookEval::Symbolic,
        },
        ("LIST.range", [list, front, back]) => match (list.kind(), front.kind(), back.kind()) {
            (TermKind::BuiltinList { items, .. }, TermKind::Int(f), TermKind::Int(b)) => {
                if f.is_negative() || b.is_negative() {
                    return HookEval::Result(Term::bottom(result_sort));
                }
                let (Some(fi), Some(bi)) = (f.to_usize(), b.to_usize()) else {
                    return HookEval::Result(Term::bottom(result_sort));
                };
                if fi.saturating_add(bi) > items.len() {
                    return HookEval::Result(Term::bottom(result_sort));
                }
                let end = items.len() - bi;
                if !all_defined_terms(&items[..fi]) || !all_defined_terms(&items[end..]) {
                    return HookEval::Symbolic;
                }
                let slice = &items[fi..end];
                let mut out = match try_alloc_vec::<Term>(slice.len(), polls, "LIST.range") {
                    Ok(v) => v,
                    Err(halt) => return halt,
                };
                out.extend(slice.iter().cloned());
                HookEval::Result(Term::builtin_list(result_sort, out))
            }
            _ => HookEval::Symbolic,
        },
        ("LIST.updateAll", [dest, idx, src]) => match (dest.kind(), idx.kind(), src.kind()) {
            (
                TermKind::BuiltinList { items: d, .. },
                TermKind::Int(i),
                TermKind::BuiltinList { items: s, .. },
            ) => {
                if i.is_negative() {
                    return HookEval::Result(Term::bottom(result_sort));
                }
                let Some(start) = i.to_usize() else {
                    return HookEval::Result(Term::bottom(result_sort));
                };
                if start > d.len() || d.len() - start < s.len() {
                    return HookEval::Result(Term::bottom(result_sort));
                }
                if !all_defined_terms(&d[start..start + s.len()]) {
                    return HookEval::Symbolic;
                }
                let mut next = match try_alloc_vec::<Term>(d.len(), polls, "LIST.updateAll") {
                    Ok(v) => v,
                    Err(halt) => return halt,
                };
                next.extend(d.iter().cloned());
                for (offset, item) in s.iter().enumerate() {
                    next[start + offset] = item.clone();
                }
                HookEval::Result(Term::builtin_list(result_sort, next))
            }
            _ => HookEval::Symbolic,
        },
        ("LIST.fill", [dest, idx, count, val]) => match (dest.kind(), idx.kind(), count.kind()) {
            (TermKind::BuiltinList { items: d, .. }, TermKind::Int(i), TermKind::Int(c)) => {
                if i.is_negative() || c.is_negative() {
                    return HookEval::Result(Term::bottom(result_sort));
                }
                let (Some(start), Some(len)) = (i.to_usize(), c.to_usize()) else {
                    return HookEval::Result(Term::bottom(result_sort));
                };
                if start > d.len() || d.len() - start < len {
                    return HookEval::Result(Term::bottom(result_sort));
                }
                if (len != 1 && !val.is_ceil_free()) || !all_defined_terms(&d[start..start + len]) {
                    return HookEval::Symbolic;
                }
                let mut next = match try_alloc_vec::<Term>(d.len(), polls, "LIST.fill") {
                    Ok(v) => v,
                    Err(halt) => return halt,
                };
                next.extend(d.iter().cloned());
                for slot in &mut next[start..start + len] {
                    *slot = val.clone();
                }
                HookEval::Result(Term::builtin_list(result_sort, next))
            }
            _ => HookEval::Symbolic,
        },
        _ => HookEval::Symbolic,
    }
}

/// Marker that a `SET.*`/`MAP.*` argument denotes `\bottom` because it holds a duplicate key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Bottom;

/// Key-distinctness classification of one `SET.*`/`MAP.*` hook argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Validated {
    /// The argument is not a builtin `Set`/`Map` value.
    NotACollection,
    /// Every key is provably distinct from every other key under all valuations.
    Distinct,
    /// No structural duplicate exists, but symbolic keys may alias under some valuation.
    MaybeAliased,
}

/// Single choke point that every `SET.*`/`MAP.*` hook argument passes through.
///
/// Returns `Err(Bottom)` when the argument is a raw collection with two structurally equal
/// canonical keys or two structurally equal ceil-free symbolic keys; such a collection denotes
/// `\bottom` because concatenation requires disjoint keys.
pub(crate) fn collapse_raw_duplicates(arg: &Term) -> Result<Validated, Bottom> {
    match arg.kind() {
        TermKind::BuiltinSet { elements, .. } => {
            if elements.is_validated_distinct() || elements.len() <= 1 {
                return Ok(Validated::Distinct);
            }
            collapse_keys(elements.iter())
        }
        TermKind::BuiltinMap { entries, .. } => {
            if entries.is_validated_distinct() || entries.len() <= 1 {
                return Ok(Validated::Distinct);
            }
            collapse_keys(entries.iter().map(|(k, _)| k))
        }
        _ => Ok(Validated::NotACollection),
    }
}

fn collapse_keys<'t>(keys: impl Iterator<Item = &'t Term>) -> Result<Validated, Bottom> {
    let mut canonical: SmallVec<[&Term; 16]> = SmallVec::new();
    let mut symbolic: SmallVec<[&Term; 8]> = SmallVec::new();
    for k in keys {
        if k.is_canonical_key() {
            canonical.push(k);
        } else {
            symbolic.push(k);
        }
    }
    canonical.sort_unstable_by(|a, b| cmp_term(a, b));
    if canonical.windows(2).any(|w| w[0] == w[1]) {
        return Err(Bottom);
    }
    if symbolic.is_empty() {
        return Ok(Validated::Distinct);
    }
    symbolic.sort_unstable_by(|a, b| cmp_term(a, b));
    if symbolic
        .windows(2)
        .any(|w| w[0] == w[1] && w[0].is_ceil_free())
    {
        return Err(Bottom);
    }
    Ok(Validated::MaybeAliased)
}

fn strictly_increasing_canonical<'t>(mut keys: impl Iterator<Item = &'t Term>) -> bool {
    let Some(mut prev) = keys.next() else {
        return true;
    };
    if !prev.is_canonical_key() {
        return false;
    }
    for key in keys {
        if !key.is_canonical_key() || cmp_term(prev, key) != Ordering::Less {
            return false;
        }
        prev = key;
    }
    true
}

fn make_validated_set(sort: SortId, elements: &[Term]) -> HookEval {
    if !strictly_increasing_canonical(elements.iter()) {
        return HookEval::Symbolic;
    }
    HookEval::Result(Term::builtin_set_persistent(
        sort,
        PersistentSet::from_sorted_validated(elements),
    ))
}

fn make_validated_map(sort: SortId, entries: Vec<(Term, Term)>, sorted: bool) -> HookEval {
    if sorted && entries.iter().all(|(k, _)| is_canonical_key(k)) {
        if !strictly_increasing_canonical(entries.iter().map(|(k, _)| k)) {
            return HookEval::Symbolic;
        }
        return HookEval::Result(Term::builtin_map_persistent(
            sort,
            PersistentMap::from_sorted_validated(&entries),
        ));
    }
    HookEval::Result(make_raw_map(sort, entries, sorted))
}

fn make_raw_map(sort: SortId, entries: Vec<(Term, Term)>, sorted: bool) -> Term {
    let all_defined = entries
        .iter()
        .all(|(k, v)| k.is_ceil_free() && v.is_ceil_free());
    let single_or_sorted = entries.len() <= 1 || sorted;
    let term = Term::builtin_map(sort, entries);
    let mut extra = TermFlags::NONE;
    if sorted {
        extra |= TermFlags::IS_SORTED_COLLECTION;
    }
    if all_defined && single_or_sorted {
        extra |= TermFlags::IS_CEIL_FREE;
    }
    if extra == TermFlags::NONE {
        term
    } else {
        term.with_extra_flags(extra)
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "complete SET.* pure hook dispatch table"
)]
fn eval_set_hook(
    name: &str,
    result_sort: SortId,
    args: &[Term],
    validity: &[Validated],
    polls: Option<&mut PollTracker>,
) -> HookEval {
    match (name, args) {
        ("SET.unit", []) => HookEval::Result(Term::builtin_set_persistent(
            result_sort,
            PersistentSet::empty(),
        )),
        ("SET.element", [a]) => {
            if is_canonical_key(a) {
                HookEval::Result(Term::builtin_set_persistent(
                    result_sort,
                    PersistentSet::from_sorted_validated(std::slice::from_ref(a)),
                ))
            } else {
                HookEval::Result(Term::builtin_set(result_sort, [a.clone()]))
            }
        }
        ("SET.size", [a]) => match (a.kind(), validity[0]) {
            (TermKind::BuiltinSet { elements, .. }, Validated::Distinct)
                if a.is_ceil_free() || all_defined_terms(elements.iter()) =>
            {
                HookEval::Result(Term::int_literal(result_sort, elements.len()))
            }
            _ => HookEval::Symbolic,
        },
        ("SET.concat", [a, b]) => match (a.kind(), b.kind()) {
            (TermKind::BuiltinSet { elements: ea, .. }, _) if ea.is_empty() => {
                HookEval::Result(b.clone())
            }
            (_, TermKind::BuiltinSet { elements: eb, .. }) if eb.is_empty() => {
                HookEval::Result(a.clone())
            }
            (
                TermKind::BuiltinSet { elements: ea, .. },
                TermKind::BuiltinSet { elements: eb, .. },
            ) => {
                // O(k log N) persistent B-tree fast path when both sets are validated canonical trees
                // and one side is small (e.g. incremental `SET.concat(acc, SET.element(x))`).
                if ea.is_validated_distinct() && eb.is_validated_distinct() {
                    let (big, small) = if ea.len() >= eb.len() { (ea, eb) } else { (eb, ea) };
                    if small.len() <= 16 || small.len() * 8 <= big.len() {
                        let mut acc = big.clone();
                        for elem in small {
                            let (next, inserted) = acc.tree_insert(elem.clone());
                            if !inserted {
                                return HookEval::Result(Term::bottom(result_sort));
                            }
                            acc = next;
                        }
                        return HookEval::Result(Term::builtin_set_persistent(result_sort, acc));
                    }
                }
                for x in ea {
                    if x.is_ceil_free() && eb.contains(x) {
                        return HookEval::Result(Term::bottom(result_sort));
                    }
                }
                if all_canonical_set_elems(ea) && all_canonical_set_elems(eb) {
                    let Some(total) = ea.len().checked_add(eb.len()) else {
                        return HookEval::HostRefused("SET.concat length overflow".to_owned());
                    };
                    let mut combined = match try_alloc_vec::<Term>(total, polls, "SET.concat") {
                        Ok(v) => v,
                        Err(halt) => return halt,
                    };
                    combined.extend(ea.iter().cloned());
                    combined.extend(eb.iter().cloned());
                    combined.sort_by(cmp_term);
                    for pair in combined.windows(2) {
                        if pair[0] == pair[1] {
                            return HookEval::Result(Term::bottom(result_sort));
                        }
                    }
                    make_validated_set(result_sort, &combined)
                } else {
                    HookEval::Symbolic
                }
            }
            _ => HookEval::Symbolic,
        },
        ("SET.union", [a, b]) => match (a.kind(), b.kind()) {
            (TermKind::BuiltinSet { elements: ea, .. }, _) if ea.is_empty() => {
                HookEval::Result(b.clone())
            }
            (_, TermKind::BuiltinSet { elements: eb, .. }) if eb.is_empty() => {
                HookEval::Result(a.clone())
            }
            (
                TermKind::BuiltinSet { elements: ea, .. },
                TermKind::BuiltinSet { elements: eb, .. },
            ) if all_canonical_set_elems(ea) && all_canonical_set_elems(eb) => {
                if ea.is_validated_distinct() && eb.is_validated_distinct() {
                    let (big, small) = if ea.len() >= eb.len() { (ea, eb) } else { (eb, ea) };
                    if small.len() <= 16 || small.len() * 8 <= big.len() {
                        let mut acc = big.clone();
                        for elem in small {
                            let (next, _) = acc.tree_insert(elem.clone());
                            acc = next;
                        }
                        return HookEval::Result(Term::builtin_set_persistent(result_sort, acc));
                    }
                }
                let Some(total) = ea.len().checked_add(eb.len()) else {
                    return HookEval::HostRefused("SET.union length overflow".to_owned());
                };
                let mut combined = match try_alloc_vec::<Term>(total, polls, "SET.union") {
                    Ok(v) => v,
                    Err(halt) => return halt,
                };
                combined.extend(ea.iter().cloned());
                combined.extend(eb.iter().cloned());
                combined.sort_by(cmp_term);
                combined.dedup();
                make_validated_set(result_sort, &combined)
            }
            _ => HookEval::Symbolic,
        },
        ("SET.intersection", [a, b]) => match (a.kind(), b.kind()) {
            (TermKind::BuiltinSet { elements: ea, .. }, _) if ea.is_empty() && b.is_ceil_free() => {
                HookEval::Result(Term::builtin_set_persistent(
                    result_sort,
                    PersistentSet::empty(),
                ))
            }
            (_, TermKind::BuiltinSet { elements: eb, .. }) if eb.is_empty() && a.is_ceil_free() => {
                HookEval::Result(Term::builtin_set_persistent(
                    result_sort,
                    PersistentSet::empty(),
                ))
            }
            (
                TermKind::BuiltinSet { elements: ea, .. },
                TermKind::BuiltinSet { elements: eb, .. },
            ) if all_canonical_set_elems(ea) && all_canonical_set_elems(eb) => {
                let mut out = Vec::new();
                for x in ea {
                    if eb.contains(x) {
                        out.push(x.clone());
                    }
                }
                out.sort_by(cmp_term);
                out.dedup();
                make_validated_set(result_sort, &out)
            }
            _ => HookEval::Symbolic,
        },
        ("SET.difference", [a, b]) => match (a.kind(), b.kind()) {
            (TermKind::BuiltinSet { elements: ea, .. }, _) if ea.is_empty() && b.is_ceil_free() => {
                HookEval::Result(Term::builtin_set_persistent(
                    result_sort,
                    PersistentSet::empty(),
                ))
            }
            (_, TermKind::BuiltinSet { elements: eb, .. }) if eb.is_empty() => {
                HookEval::Result(a.clone())
            }
            (
                TermKind::BuiltinSet { elements: ea, .. },
                TermKind::BuiltinSet { elements: eb, .. },
            ) if all_canonical_set_elems(ea) && all_canonical_set_elems(eb) => {
                if ea.is_validated_distinct() && eb.len() <= 16 {
                    let mut acc = ea.clone();
                    for x in eb {
                        if let Some(next) = acc.tree_remove(x) {
                            acc = next;
                        }
                    }
                    return HookEval::Result(Term::builtin_set_persistent(result_sort, acc));
                }
                let mut out = Vec::new();
                for x in ea {
                    if !eb.contains(x) {
                        out.push(x.clone());
                    }
                }
                out.sort_by(cmp_term);
                make_validated_set(result_sort, &out)
            }
            _ => HookEval::Symbolic,
        },
        ("SET.in", [elem, set]) => match set.kind() {
            TermKind::BuiltinSet { elements, .. } => {
                if elements.contains(elem) {
                    if elem.is_ceil_free()
                        && (set.is_ceil_free() || all_defined_terms(elements.iter()))
                    {
                        return HookEval::Result(Term::bool_literal(result_sort, true));
                    }
                    return HookEval::Symbolic;
                }
                if is_canonical_key(elem)
                    && (is_canonical_key(set) || all_canonical_set_elems(elements))
                {
                    return HookEval::Result(Term::bool_literal(result_sort, false));
                }
                HookEval::Symbolic
            }
            _ => HookEval::Symbolic,
        },
        ("SET.inclusion", [a, b]) => match (a.kind(), b.kind()) {
            (TermKind::BuiltinSet { elements: ea, .. }, _) if ea.is_empty() && b.is_ceil_free() => {
                HookEval::Result(Term::bool_literal(result_sort, true))
            }
            (
                TermKind::BuiltinSet { elements: ea, .. },
                TermKind::BuiltinSet { elements: eb, .. },
            ) if all_canonical_set_elems(ea) && all_canonical_set_elems(eb) => {
                let included = ea.iter().all(|x| eb.contains(x));
                HookEval::Result(Term::bool_literal(result_sort, included))
            }
            _ => HookEval::Symbolic,
        },
        ("SET.choice", [set]) => match set.kind() {
            TermKind::BuiltinSet { elements, .. } => {
                if elements.is_empty() {
                    HookEval::Result(Term::bottom(result_sort))
                } else if elements.len() == 1 {
                    HookEval::Result(elements.iter().next().expect("single element").clone())
                } else {
                    HookEval::Symbolic
                }
            }
            _ => HookEval::Symbolic,
        },
        ("SET.list2set", [list]) => match list.kind() {
            TermKind::BuiltinList { items, .. } if all_canonical_keys(items.iter()) => {
                let mut elements = match try_alloc_vec::<Term>(items.len(), polls, "SET.list2set") {
                    Ok(v) => v,
                    Err(halt) => return halt,
                };
                elements.extend(items.iter().cloned());
                elements.sort_by(cmp_term);
                elements.dedup();
                make_validated_set(result_sort, &elements)
            }
            _ => HookEval::Symbolic,
        },
        ("SET.set2list", [set]) => match set.kind() {
            TermKind::BuiltinSet { elements, .. } if elements.len() <= 1 => {
                HookEval::Result(Term::builtin_list(result_sort, elements.to_vec()))
            }
            _ => HookEval::Symbolic,
        },
        _ => HookEval::Symbolic,
    }
}

fn sort_and_validate_map_entries(
    mut entries: Vec<(Term, Term)>,
    allow_overwrite: bool,
) -> Option<Vec<(Term, Term)>> {
    entries.sort_by(|(ka, _), (kb, _)| cmp_term(ka, kb));
    if allow_overwrite {
        let mut deduped: Vec<(Term, Term)> = Vec::with_capacity(entries.len());
        for (k, v) in entries {
            if let Some(last) = deduped.last_mut()
                && last.0 == k
            {
                last.1 = v;
                continue;
            }
            deduped.push((k, v));
        }
        Some(deduped)
    } else {
        for pair in entries.windows(2) {
            if pair[0].0 == pair[1].0 {
                return None;
            }
        }
        Some(entries)
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "complete MAP.* pure hook dispatch table"
)]
fn eval_map_hook(
    name: &str,
    result_sort: SortId,
    args: &[Term],
    validity: &[Validated],
    polls: Option<&mut PollTracker>,
) -> HookEval {
    match (name, args) {
        ("MAP.unit", []) => HookEval::Result(Term::builtin_map_persistent(
            result_sort,
            PersistentMap::empty(),
        )),
        ("MAP.element", [k, v]) => {
            if is_canonical_key(k) {
                HookEval::Result(Term::builtin_map_persistent(
                    result_sort,
                    PersistentMap::from_sorted_validated(&[(k.clone(), v.clone())]),
                ))
            } else {
                HookEval::Result(Term::builtin_map(result_sort, [(k.clone(), v.clone())]))
            }
        }
        ("MAP.size", [a]) => match (a.kind(), validity[0]) {
            (TermKind::BuiltinMap { entries, .. }, Validated::Distinct)
                if a.is_ceil_free() || all_defined_map_entries(entries) =>
            {
                HookEval::Result(Term::int_literal(result_sort, entries.len()))
            }
            _ => HookEval::Symbolic,
        },
        ("MAP.concat", [a, b]) => match (a.kind(), b.kind()) {
            (TermKind::BuiltinMap { entries: ea, .. }, _) if ea.is_empty() => {
                HookEval::Result(b.clone())
            }
            (_, TermKind::BuiltinMap { entries: eb, .. }) if eb.is_empty() => {
                HookEval::Result(a.clone())
            }
            (
                TermKind::BuiltinMap { entries: ea, .. },
                TermKind::BuiltinMap { entries: eb, .. },
            ) => {
                if ea.is_validated_distinct() && eb.is_validated_distinct() {
                    let (big, small) = if ea.len() >= eb.len() { (ea, eb) } else { (eb, ea) };
                    if small.len() <= 16 || small.len() * 8 <= big.len() {
                        let mut acc = big.clone();
                        for (k, v) in small {
                            if acc.get(k).is_some() {
                                return HookEval::Result(Term::bottom(result_sort));
                            }
                            let (next, _) = acc.tree_insert(k.clone(), v.clone());
                            acc = next;
                        }
                        return HookEval::Result(Term::builtin_map_persistent(result_sort, acc));
                    }
                }
                for (ka, _) in ea {
                    if ka.is_ceil_free() && eb.get(ka).is_some() {
                        return HookEval::Result(Term::bottom(result_sort));
                    }
                }
                if (is_canonical_key(a) || all_canonical_map_keys(ea))
                    && (is_canonical_key(b) || all_canonical_map_keys(eb))
                {
                    let Some(total) = ea.len().checked_add(eb.len()) else {
                        return HookEval::HostRefused("MAP.concat length overflow".to_owned());
                    };
                    let mut combined =
                        match try_alloc_vec::<(Term, Term)>(total, polls, "MAP.concat") {
                            Ok(v) => v,
                            Err(halt) => return halt,
                        };
                    combined.extend(ea.iter().cloned());
                    combined.extend(eb.iter().cloned());
                    match sort_and_validate_map_entries(combined, false) {
                        Some(valid) => make_validated_map(result_sort, valid, true),
                        None => HookEval::Result(Term::bottom(result_sort)),
                    }
                } else {
                    HookEval::Symbolic
                }
            }
            _ => HookEval::Symbolic,
        },
        ("MAP.lookup", [map, key]) => match map.kind() {
            TermKind::BuiltinMap { entries, .. } => {
                if let Some(found_val) = entries.get(key) {
                    if !key.is_ceil_free() {
                        return HookEval::Symbolic;
                    }
                    let apart_guard = match check_raw_map_keys_against(entries, key) {
                        MapKeyCheck::DuplicateBottom => {
                            return HookEval::Result(Term::bottom(result_sort));
                        }
                        MapKeyCheck::Ok(g) => g,
                    };
                    if map.is_ceil_free() || all_defined_map_except_key(entries, key) {
                        return hook_result_with_opt_guard(found_val.clone(), apart_guard);
                    }
                    if entries.iter().all(|(k, _)| k.is_ceil_free())
                        && let Some(guard) = dropped_terms_guard(
                            entries
                                .iter()
                                .filter(|(k, _)| k != key)
                                .map(|(_, v)| v),
                        )
                    {
                        return hook_result_with_optional_guard(
                            found_val.clone(),
                            combine_guards(apart_guard, guard),
                        );
                    }
                    return HookEval::Symbolic;
                }
                if is_canonical_key(key)
                    && (is_canonical_key(map) || all_canonical_map_keys(entries))
                {
                    return HookEval::Result(Term::bottom(result_sort));
                }
                HookEval::Symbolic
            }
            _ => HookEval::Symbolic,
        },
        ("MAP.lookupOrDefault", [map, key, default_val]) => match map.kind() {
            TermKind::BuiltinMap { entries, .. } => {
                if let Some(found_val) = entries.get(key) {
                    if !key.is_ceil_free() || !default_val.is_ceil_free() {
                        return HookEval::Symbolic;
                    }
                    let apart_guard = match check_raw_map_keys_against(entries, key) {
                        MapKeyCheck::DuplicateBottom => {
                            return HookEval::Result(Term::bottom(result_sort));
                        }
                        MapKeyCheck::Ok(g) => g,
                    };
                    if map.is_ceil_free() || all_defined_map_except_key(entries, key) {
                        return hook_result_with_opt_guard(found_val.clone(), apart_guard);
                    }
                    if entries.iter().all(|(k, _)| k.is_ceil_free())
                        && let Some(guard) = dropped_terms_guard(
                            entries
                                .iter()
                                .filter(|(k, _)| k != key)
                                .map(|(_, v)| v),
                        )
                    {
                        return hook_result_with_optional_guard(
                            found_val.clone(),
                            combine_guards(apart_guard, guard),
                        );
                    }
                    return HookEval::Symbolic;
                }
                if is_canonical_key(key)
                    && (is_canonical_key(map)
                        || (all_canonical_map_keys(entries)
                            && (map.is_ceil_free() || all_defined_map_entries(entries))))
                {
                    return HookEval::Result(default_val.clone());
                }
                HookEval::Symbolic
            }
            _ => HookEval::Symbolic,
        },
        ("MAP.in_keys", [key, map]) => match map.kind() {
            TermKind::BuiltinMap { entries, .. } => {
                if entries.get(key).is_some() {
                    if key.is_ceil_free()
                        && (map.is_ceil_free() || all_defined_map_entries(entries))
                    {
                        let apart_guard = match check_raw_map_keys_against(entries, key) {
                            MapKeyCheck::DuplicateBottom => {
                                return HookEval::Result(Term::bottom(result_sort));
                            }
                            MapKeyCheck::Ok(g) => g,
                        };
                        return hook_result_with_opt_guard(
                            Term::bool_literal(result_sort, true),
                            apart_guard,
                        );
                    }
                    return HookEval::Symbolic;
                }
                if is_canonical_key(key)
                    && (is_canonical_key(map)
                        || (all_canonical_map_keys(entries)
                            && (map.is_ceil_free() || all_defined_map_entries(entries))))
                {
                    return HookEval::Result(Term::bool_literal(result_sort, false));
                }
                HookEval::Symbolic
            }
            _ => HookEval::Symbolic,
        },
        ("MAP.update", [map, key, val]) => match map.kind() {
            TermKind::BuiltinMap { entries, .. } => {
                // O(log N) persistent B-tree fast path for validated canonical maps + canonical key.
                if entries.is_validated_distinct() && is_canonical_key(key) {
                    if let Some(old_val) = entries.get(key) {
                        if let Some(guard) = dropped_terms_guard(std::iter::once(old_val)) {
                            let (next_map, _) = entries.tree_insert(key.clone(), val.clone());
                            return hook_result_with_optional_guard(
                                Term::builtin_map_persistent(result_sort, next_map),
                                guard,
                            );
                        }
                        return HookEval::Symbolic;
                    }
                    let (next_map, _) = entries.tree_insert(key.clone(), val.clone());
                    return HookEval::Result(Term::builtin_map_persistent(result_sort, next_map));
                }
                // Unvalidated `Raw` map: check duplicate keys first so substituted collisions
                // like `{X |-> b, 2 |-> c}` under `X := 2` collapse to `\bottom`!
                if !entries.is_validated_distinct() && all_canonical_map_keys(entries) {
                    let Some(valid) = sort_and_validate_map_entries(entries.to_vec(), false) else {
                        return HookEval::Result(Term::bottom(result_sort));
                    };
                    if is_canonical_key(key) {
                        let tree = PersistentMap::from_sorted_validated(&valid);
                        if let Some(old_val) = tree.get(key) {
                            if let Some(guard) = dropped_terms_guard(std::iter::once(old_val)) {
                                let (next_map, _) = tree.tree_insert(key.clone(), val.clone());
                                return hook_result_with_optional_guard(
                                    Term::builtin_map_persistent(result_sort, next_map),
                                    guard,
                                );
                            }
                            return HookEval::Symbolic;
                        }
                        let (next_map, _) = tree.tree_insert(key.clone(), val.clone());
                        return HookEval::Result(Term::builtin_map_persistent(
                            result_sort,
                            next_map,
                        ));
                    }
                }
                if let Some(old_val) = entries.get(key) {
                    if !key.is_ceil_free() {
                        return HookEval::Symbolic;
                    }
                    let apart_guard = match check_raw_map_keys_against(entries, key) {
                        MapKeyCheck::DuplicateBottom => {
                            return HookEval::Result(Term::bottom(result_sort));
                        }
                        MapKeyCheck::Ok(g) => g,
                    };
                    if let Some(guard) = dropped_terms_guard(std::iter::once(old_val)) {
                        let mut next =
                            match try_alloc_vec::<(Term, Term)>(entries.len(), polls, "MAP.update")
                            {
                                Ok(v) => v,
                                Err(halt) => return halt,
                            };
                        for (ek, ev) in entries {
                            if ek == key {
                                next.push((ek.clone(), val.clone()));
                            } else {
                                next.push((ek.clone(), ev.clone()));
                            }
                        }
                        return hook_result_with_optional_guard(
                            make_raw_map(result_sort, next, false),
                            combine_guards(apart_guard, guard),
                        );
                    }
                    return HookEval::Symbolic;
                }
                HookEval::Symbolic
            }
            _ => HookEval::Symbolic,
        },
        ("MAP.remove", [map, key]) => match map.kind() {
            TermKind::BuiltinMap { entries, .. } => {
                if entries.is_validated_distinct() && is_canonical_key(key) {
                    if let Some(old_val) = entries.get(key) {
                        if let Some(guard) = dropped_terms_guard(std::iter::once(old_val)) {
                            let (next_map, _) = entries
                                .tree_remove(key)
                                .expect("key was just found in validated map");
                            return hook_result_with_optional_guard(
                                Term::builtin_map_persistent(result_sort, next_map),
                                guard,
                            );
                        }
                        return HookEval::Symbolic;
                    }
                    return HookEval::Result(map.clone());
                }
                if let Some(old_val) = entries.get(key) {
                    if !key.is_ceil_free() {
                        return HookEval::Symbolic;
                    }
                    let apart_guard = match check_raw_map_keys_against(entries, key) {
                        MapKeyCheck::DuplicateBottom => {
                            return HookEval::Result(Term::bottom(result_sort));
                        }
                        MapKeyCheck::Ok(g) => g,
                    };
                    if let Some(guard) = dropped_terms_guard(std::iter::once(old_val)) {
                        let mut next = match try_alloc_vec::<(Term, Term)>(
                            entries.len().saturating_sub(1),
                            polls,
                            "MAP.remove",
                        ) {
                            Ok(v) => v,
                            Err(halt) => return halt,
                        };
                        for (ek, ev) in entries {
                            if ek != key {
                                next.push((ek.clone(), ev.clone()));
                            }
                        }
                        return hook_result_with_optional_guard(
                            make_raw_map(result_sort, next, false),
                            combine_guards(apart_guard, guard),
                        );
                    }
                    return HookEval::Symbolic;
                }
                if is_canonical_key(key)
                    && (is_canonical_key(map) || all_canonical_map_keys(entries))
                {
                    return HookEval::Result(map.clone());
                }
                HookEval::Symbolic
            }
            _ => HookEval::Symbolic,
        },
        ("MAP.removeAll", [map, keys]) => match (map.kind(), keys.kind()) {
            (TermKind::BuiltinMap { entries, .. }, TermKind::BuiltinSet { elements, .. }) => {
                if elements.is_empty() {
                    return HookEval::Result(map.clone());
                }
                if entries.is_empty()
                    && (keys.is_ceil_free() || all_defined_terms(elements.iter()))
                {
                    return HookEval::Result(map.clone());
                }
                if (is_canonical_key(map) || all_canonical_map_keys(entries))
                    && (is_canonical_key(keys) || all_canonical_set_elems(elements))
                {
                    if entries.is_validated_distinct() && elements.len() <= 16 {
                        let mut acc = entries.clone();
                        for k in elements {
                            if let Some(old_v) = acc.get(k) {
                                if !old_v.is_ceil_free() {
                                    return HookEval::Symbolic;
                                }
                                if let Some((next, _)) = acc.tree_remove(k) {
                                    acc = next;
                                }
                            }
                        }
                        return HookEval::Result(Term::builtin_map_persistent(result_sort, acc));
                    }
                    let mut dropped_all_defined = true;
                    let mut filtered =
                        match try_alloc_vec::<(Term, Term)>(entries.len(), polls, "MAP.removeAll") {
                            Ok(v) => v,
                            Err(halt) => return halt,
                        };
                    for (k, v) in entries {
                        if elements.contains(k) {
                            if !v.is_ceil_free() {
                                dropped_all_defined = false;
                                break;
                            }
                        } else {
                            filtered.push((k.clone(), v.clone()));
                        }
                    }
                    if !dropped_all_defined {
                        return HookEval::Symbolic;
                    }
                    make_validated_map(result_sort, filtered, map.is_sorted_collection())
                } else {
                    HookEval::Symbolic
                }
            }
            _ => HookEval::Symbolic,
        },
        ("MAP.keys", [map]) => match map.kind() {
            TermKind::BuiltinMap { entries, .. }
                if map.is_ceil_free() || entries.iter().all(|(_, v)| v.is_ceil_free()) =>
            {
                let mut keys = match try_alloc_vec::<Term>(entries.len(), polls, "MAP.keys") {
                    Ok(v) => v,
                    Err(halt) => return halt,
                };
                keys.extend(entries.iter().map(|(k, _)| k.clone()));
                if is_canonical_key(map) || all_canonical_keys(keys.iter()) {
                    if !map.is_sorted_collection() {
                        keys.sort_by(cmp_term);
                    }
                    make_validated_set(result_sort, &keys)
                } else {
                    HookEval::Result(Term::builtin_set(result_sort, keys))
                }
            }
            _ => HookEval::Symbolic,
        },
        // MAP.keys_list has unspecified element order for maps with 2+ entries,
        // so it evaluates concretely only when the map has <= 1 entry and all values are ceil-free.
        ("MAP.keys_list", [map]) => match map.kind() {
            TermKind::BuiltinMap { entries, .. }
                if entries.len() <= 1 && entries.iter().all(|(_, v)| v.is_ceil_free()) =>
            {
                let keys: Vec<Term> = entries.iter().map(|(k, _)| k.clone()).collect();
                HookEval::Result(Term::builtin_list(result_sort, keys))
            }
            _ => HookEval::Symbolic,
        },
        // MAP.values has unspecified element order whenever 2+ entries carry distinct values.
        ("MAP.values", [map]) => match (map.kind(), validity[0]) {
            (TermKind::BuiltinMap { entries, .. }, Validated::Distinct)
                if entries.iter().all(|(k, _)| k.is_ceil_free())
                    && (entries.len() <= 1 || {
                        let mut it = entries.iter();
                        let first_v = &it.next().expect("non-empty").1;
                        it.all(|(_, v)| v == first_v)
                    }) =>
            {
                let mut vals = match try_alloc_vec::<Term>(entries.len(), polls, "MAP.values") {
                    Ok(v) => v,
                    Err(halt) => return halt,
                };
                vals.extend(entries.iter().map(|(_, v)| v.clone()));
                HookEval::Result(Term::builtin_list(result_sort, vals))
            }
            _ => HookEval::Symbolic,
        },
        ("MAP.updateAll", [m1, m2]) => match (m1.kind(), m2.kind()) {
            (_, TermKind::BuiltinMap { entries: e2, .. }) if e2.is_empty() => {
                HookEval::Result(m1.clone())
            }
            (TermKind::BuiltinMap { entries: e1, .. }, _) if e1.is_empty() => {
                HookEval::Result(m2.clone())
            }
            (
                TermKind::BuiltinMap { entries: e1, .. },
                TermKind::BuiltinMap { entries: e2, .. },
            ) if all_canonical_map_keys(e1) && all_canonical_map_keys(e2) => {
                if e1.is_validated_distinct() && e2.is_validated_distinct() && e2.len() <= 16 {
                    let mut acc = e1.clone();
                    for (k, v) in e2 {
                        if let Some(old_v) = acc.get(k)
                            && !old_v.is_ceil_free()
                        {
                            return HookEval::Symbolic;
                        }
                        let (next, _) = acc.tree_insert(k.clone(), v.clone());
                        acc = next;
                    }
                    return HookEval::Result(Term::builtin_map_persistent(result_sort, acc));
                }
                let Some(total) = e1.len().checked_add(e2.len()) else {
                    return HookEval::HostRefused("MAP.updateAll length overflow".to_owned());
                };
                let mut combined =
                    match try_alloc_vec::<(Term, Term)>(total, polls, "MAP.updateAll") {
                        Ok(v) => v,
                        Err(halt) => return halt,
                    };
                for (k, v) in e1 {
                    if e2.get(k).is_some() {
                        if !v.is_ceil_free() {
                            return HookEval::Symbolic;
                        }
                    } else {
                        combined.push((k.clone(), v.clone()));
                    }
                }
                combined.extend(e2.iter().cloned());
                combined.sort_by(|(ka, _), (kb, _)| cmp_term(ka, kb));
                make_validated_map(result_sort, combined, true)
            }
            _ => HookEval::Symbolic,
        },
        ("MAP.difference", [m1, m2]) => match (m1.kind(), m2.kind()) {
            (TermKind::BuiltinMap { entries: e1, .. }, _) if e1.is_empty() && m2.is_ceil_free() => {
                HookEval::Result(m1.clone())
            }
            (_, TermKind::BuiltinMap { entries: e2, .. }) if e2.is_empty() => {
                HookEval::Result(m1.clone())
            }
            (
                TermKind::BuiltinMap { entries: e1, .. },
                TermKind::BuiltinMap { entries: e2, .. },
            ) if (is_canonical_key(m1) || all_canonical_map_keys(e1))
                && (is_canonical_key(m2)
                    || (all_canonical_map_keys(e2)
                        && (m2.is_ceil_free() || all_defined_map_entries(e2)))) =>
            {
                let mut out = Vec::new();
                for (k1, v1) in e1 {
                    if let Some(v2) = e2.get(k1) {
                        if v2 == v1 {
                            continue;
                        }
                        if !is_canonical_key(v1) || !is_canonical_key(v2) {
                            return HookEval::Symbolic;
                        }
                    }
                    out.push((k1.clone(), v1.clone()));
                }
                make_validated_map(result_sort, out, m1.is_sorted_collection())
            }
            _ => HookEval::Symbolic,
        },
        ("MAP.inclusion", [m1, m2]) => match (m1.kind(), m2.kind()) {
            (TermKind::BuiltinMap { entries: e1, .. }, _) if e1.is_empty() && m2.is_ceil_free() => {
                HookEval::Result(Term::bool_literal(result_sort, true))
            }
            (
                TermKind::BuiltinMap { entries: e1, .. },
                TermKind::BuiltinMap { entries: e2, .. },
            ) if (is_canonical_key(m1)
                || (all_canonical_map_keys(e1)
                    && (m1.is_ceil_free() || all_defined_map_entries(e1))))
                && (is_canonical_key(m2)
                    || (all_canonical_map_keys(e2)
                        && (m2.is_ceil_free() || all_defined_map_entries(e2)))) =>
            {
                for (k1, v1) in e1 {
                    let Some(v2) = e2.get(k1) else {
                        return HookEval::Result(Term::bool_literal(result_sort, false));
                    };
                    if v2 != v1 {
                        if is_canonical_key(v1) && is_canonical_key(v2) {
                            return HookEval::Result(Term::bool_literal(result_sort, false));
                        }
                        return HookEval::Symbolic;
                    }
                }
                HookEval::Result(Term::bool_literal(result_sort, true))
            }
            _ => HookEval::Symbolic,
        },
        ("MAP.choice", [map]) => match map.kind() {
            TermKind::BuiltinMap { entries, .. } => {
                if entries.is_empty() {
                    HookEval::Result(Term::bottom(result_sort))
                } else if entries.len() == 1 {
                    let (k0, v0) = entries.iter().next().expect("single map entry");
                    if let Some(guard) = dropped_terms_guard(std::iter::once(v0)) {
                        hook_result_with_optional_guard(k0.clone(), guard)
                    } else {
                        HookEval::Symbolic
                    }
                } else {
                    HookEval::Symbolic
                }
            }
            _ => HookEval::Symbolic,
        },
        _ => HookEval::Symbolic,
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "complete MINT.* pure hook dispatch table"
)]
fn eval_mint_hook(name: &str, result_sort: SortId, args: &[Term], table: &SymbolTable) -> HookEval {
    match args {
        [m] => {
            if let Some(out) = SmallMInt::parse(m).and_then(|x| x.eval_unary(name, result_sort)) {
                return out;
            }
        }
        [a, b] => {
            if let (Some(x), Some(y)) = (SmallMInt::parse(a), SmallMInt::parse(b)) {
                if x.width != y.width {
                    return HookEval::Result(Term::bottom(result_sort));
                }
                if let Some(out) = x.eval_binary(name, y, result_sort) {
                    return out;
                }
            }
        }
        _ => {}
    }
    match (name, args) {
        ("MINT.integer", [i]) => match i.kind() {
            TermKind::Int(val) => {
                let Some(width) = table.mint_bitwidth(result_sort) else {
                    return HookEval::Symbolic;
                };
                mint_hook_result(MIntValue::from_int(width, val), result_sort)
            }
            _ => HookEval::Symbolic,
        },
        ("MINT.bitwidth", [m]) => {
            if let Some(mv) = parse_mint_term(m) {
                HookEval::Result(Term::int_literal(result_sort, mv.width()))
            } else if let Some(w) = table.mint_bitwidth(m.sort()) {
                if m.is_ceil_free() {
                    HookEval::Result(Term::int_literal(result_sort, w))
                } else {
                    HookEval::ResultWithGuard(
                        Term::int_literal(result_sort, w),
                        Predicate::ceil(m.clone()),
                    )
                }
            } else {
                HookEval::Symbolic
            }
        }
        ("MINT.uvalue", [m]) => match parse_mint_term(m) {
            Some(mv) => HookEval::Result(Term::int_literal(result_sort, mv.uvalue())),
            None => HookEval::Symbolic,
        },
        ("MINT.svalue", [m]) => match parse_mint_term(m) {
            Some(mv) => HookEval::Result(Term::int_literal(result_sort, mv.svalue())),
            None => HookEval::Symbolic,
        },
        ("MINT.neg", [m]) => match parse_mint_term(m) {
            Some(mv) => HookEval::Result(Term::valid_domain_value(result_sort, mv.neg().format_canonical())),
            None => HookEval::Symbolic,
        },
        ("MINT.not", [m]) => match parse_mint_term(m) {
            Some(mv) => {
                HookEval::Result(Term::valid_domain_value(result_sort, mv.bit_not().format_canonical()))
            }
            None => HookEval::Symbolic,
        },
        ("MINT.round", [m]) => match (parse_mint_term(m), table.mint_bitwidth(result_sort)) {
            (Some(mv), Some(w)) if mv.width() != w => mint_hook_result(mv.round(w), result_sort),
            _ => HookEval::Symbolic,
        },
        ("MINT.sext", [m]) => match (parse_mint_term(m), table.mint_bitwidth(result_sort)) {
            (Some(mv), Some(w)) => mint_hook_result(mv.sext(w), result_sort),
            _ => HookEval::Symbolic,
        },
        ("MINT.MInt2bytes", [m]) => match parse_mint_term(m) {
            Some(mv) => HookEval::Result(Term::bytes_literal(result_sort, mv.to_bytes_be())),
            None => HookEval::Symbolic,
        },
        ("MINT.bytes2MInt", [b]) => match (b.kind(), table.mint_bitwidth(result_sort)) {
            (TermKind::Bytes(raw), Some(w)) => {
                mint_hook_result(MIntValue::from_bytes_be(w, raw), result_sort)
            }
            _ => HookEval::Symbolic,
        },
        (op, [a, b]) => {
            let (Some(x), Some(y)) = (parse_mint_term(a), parse_mint_term(b)) else {
                return HookEval::Symbolic;
            };
            if x.width() != y.width() {
                return HookEval::Result(Term::bottom(result_sort));
            }
            match op {
                "MINT.add" => mint_hook_result(x.add(&y), result_sort),
                "MINT.sub" => mint_hook_result(x.sub(&y), result_sort),
                "MINT.mul" => mint_hook_result(x.mul(&y), result_sort),
                "MINT.and" => mint_hook_result(x.bit_and(&y), result_sort),
                "MINT.or" => mint_hook_result(x.bit_or(&y), result_sort),
                "MINT.xor" => mint_hook_result(x.bit_xor(&y), result_sort),
                "MINT.shl" => mint_hook_result(x.shl(&y), result_sort),
                "MINT.lshr" => mint_hook_result(x.lshr(&y), result_sort),
                "MINT.ashr" => mint_hook_result(x.ashr(&y), result_sort),
                "MINT.udiv" => mint_hook_result(x.udiv(&y), result_sort),
                "MINT.urem" => mint_hook_result(x.urem(&y), result_sort),
                "MINT.sdiv" => mint_hook_result(x.sdiv(&y), result_sort),
                "MINT.srem" => mint_hook_result(x.srem(&y), result_sort),
                "MINT.pow" => mint_hook_result(x.pow(&y), result_sort),
                "MINT.eq" => HookEval::Result(Term::bool_literal(result_sort, x == y)),
                "MINT.ne" => HookEval::Result(Term::bool_literal(result_sort, x != y)),
                "MINT.ult" => {
                    HookEval::Result(Term::bool_literal(result_sort, x.uvalue() < y.uvalue()))
                }
                "MINT.ule" => {
                    HookEval::Result(Term::bool_literal(result_sort, x.uvalue() <= y.uvalue()))
                }
                "MINT.ugt" => {
                    HookEval::Result(Term::bool_literal(result_sort, x.uvalue() > y.uvalue()))
                }
                "MINT.uge" => {
                    HookEval::Result(Term::bool_literal(result_sort, x.uvalue() >= y.uvalue()))
                }
                "MINT.slt" => {
                    HookEval::Result(Term::bool_literal(result_sort, x.svalue() < y.svalue()))
                }
                "MINT.sle" => {
                    HookEval::Result(Term::bool_literal(result_sort, x.svalue() <= y.svalue()))
                }
                "MINT.sgt" => {
                    HookEval::Result(Term::bool_literal(result_sort, x.svalue() > y.svalue()))
                }
                "MINT.sge" => {
                    HookEval::Result(Term::bool_literal(result_sort, x.svalue() >= y.svalue()))
                }
                "MINT.umax" => {
                    let res = if x.uvalue() >= y.uvalue() { x } else { y };
                    HookEval::Result(Term::valid_domain_value(result_sort, res.format_canonical()))
                }
                "MINT.umin" => {
                    let res = if x.uvalue() <= y.uvalue() { x } else { y };
                    HookEval::Result(Term::valid_domain_value(result_sort, res.format_canonical()))
                }
                "MINT.smax" => {
                    let res = if x.svalue() >= y.svalue() { x } else { y };
                    HookEval::Result(Term::valid_domain_value(result_sort, res.format_canonical()))
                }
                "MINT.smin" => {
                    let res = if x.svalue() <= y.svalue() { x } else { y };
                    HookEval::Result(Term::valid_domain_value(result_sort, res.format_canonical()))
                }
                _ => HookEval::Symbolic,
            }
        }
        _ => HookEval::Symbolic,
    }
}

enum FormatArgResult {
    Valid(FloatFormat),
    HostRefused(String),
    DomainError,
}

fn parse_float_format_args(prec: &Term, exp: &Term, op: &str) -> Option<FormatArgResult> {
    match (prec.kind(), exp.kind()) {
        (TermKind::Int(p), TermKind::Int(e)) => {
            if !p.is_positive() || !e.is_positive() {
                return Some(FormatArgResult::DomainError);
            }
            let (Some(pu), Some(eu)) = (p.to_u32(), e.to_u32()) else {
                return Some(FormatArgResult::HostRefused(format!(
                    "{op}: format p{p}x{e} exceeds host box (max p{MAX_EXACT_PRECISION}x{MAX_EXACT_EXPONENT_BITS})"
                )));
            };
            if pu > MAX_EXACT_PRECISION || eu > MAX_EXACT_EXPONENT_BITS {
                return Some(FormatArgResult::HostRefused(format!(
                    "{op}: format p{pu}x{eu} exceeds host box (max p{MAX_EXACT_PRECISION}x{MAX_EXACT_EXPONENT_BITS})"
                )));
            }
            match FloatFormat::new(pu, eu) {
                Ok(fmt) => Some(FormatArgResult::Valid(fmt)),
                Err(_) => Some(FormatArgResult::DomainError),
            }
        }
        _ => None,
    }
}

fn parse_exact_float_term(term: &Term) -> Result<Option<ExactFloat>, HookEval> {
    let TermKind::DomainValue { value, .. } = term.kind() else {
        return Ok(None);
    };
    match ExactFloat::parse(value) {
        Ok(opt) => Ok(opt),
        Err(ExactFloatError::HostRefused(msg)) => Err(HookEval::HostRefused(msg)),
    }
}

fn exact_float_to_hook(
    result: ExactResult<ExactFloat>,
    result_sort: SortId,
    nan_symbolic: bool,
) -> HookEval {
    match result {
        Ok(val) => {
            if nan_symbolic && val.is_nan() {
                HookEval::Symbolic
            } else {
                HookEval::Result(Term::valid_domain_value(result_sort, val.to_kore_string()))
            }
        }
        Err(ExactFloatError::HostRefused(msg)) => HookEval::HostRefused(msg),
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "complete FLOAT.* pure hook dispatch table"
)]
fn eval_float_hook(
    name: &str,
    symbol: &Symbol,
    result_sort: SortId,
    args: &[Term],
) -> HookEval {
    match (name, args) {
        ("FLOAT.precision", [a]) => {
            if let TermKind::DomainValue { value, .. } = a.kind()
                && let Ok(lit) = FloatLiteral::parse(value)
            {
                HookEval::Result(Term::int_literal(result_sort, lit.format.precision()))
            } else {
                HookEval::Symbolic
            }
        }
        ("FLOAT.exponentBits", [a]) => {
            if let TermKind::DomainValue { value, .. } = a.kind()
                && let Ok(lit) = FloatLiteral::parse(value)
            {
                HookEval::Result(Term::int_literal(result_sort, lit.format.exponent_bits()))
            } else {
                HookEval::Symbolic
            }
        }
        ("FLOAT.exponent", [a]) => match parse_exact_float_term(a) {
            Ok(Some(f)) => match f.exponent() {
                Some(exp) => HookEval::Result(Term::int_literal(result_sort, exp)),
                None => HookEval::Symbolic,
            },
            Ok(None) => HookEval::Symbolic,
            Err(halt) => halt,
        },
        ("FLOAT.isNaN", [a]) => {
            if let TermKind::DomainValue { value, .. } = a.kind()
                && let Ok(lit) = FloatLiteral::parse(value)
            {
                HookEval::Result(Term::bool_literal(
                    result_sort,
                    lit.kind == FloatValueKind::NaN,
                ))
            } else {
                match infer_float_class(a) {
                    Some((FloatValueClass::NaN, _)) => {
                        HookEval::Result(Term::bool_literal(result_sort, true))
                    }
                    Some(_) => HookEval::Result(Term::bool_literal(result_sort, false)),
                    None => HookEval::Symbolic,
                }
            }
        }
        ("FLOAT.sign", [a]) => match parse_exact_float_term(a) {
            Ok(Some(f)) => HookEval::Result(Term::bool_literal(result_sort, f.is_sign_negative())),
            Ok(None) => HookEval::Symbolic,
            Err(halt) => halt,
        },
        ("FLOAT.float2int", [a]) => match parse_exact_float_term(a) {
            Ok(Some(f)) => match f.float2int() {
                Ok(Some(n)) => HookEval::Result(Term::int_literal(result_sort, n)),
                Ok(None) => HookEval::Symbolic,
                Err(ExactFloatError::HostRefused(msg)) => HookEval::HostRefused(msg),
            },
            Ok(None) => HookEval::Symbolic,
            Err(halt) => halt,
        },
        ("FLOAT.maxValue", [p, e]) => match parse_float_format_args(p, e, "FLOAT.maxValue") {
            Some(FormatArgResult::Valid(fmt)) if fmt.is_standard_ieee() => {
                exact_float_to_hook(ExactFloat::max_value(fmt), result_sort, false)
            }
            Some(FormatArgResult::Valid(fmt)) if fmt.precision() == 1 && fmt.exponent_bits() >= 1 => {
                HookEval::Symbolic
            }
            Some(FormatArgResult::Valid(_) | FormatArgResult::DomainError) => {
                domain_err_or_symbolic(symbol, result_sort)
            }
            Some(FormatArgResult::HostRefused(msg)) => HookEval::HostRefused(msg),
            None => HookEval::Symbolic,
        },
        ("FLOAT.minValue", [p, e]) => match parse_float_format_args(p, e, "FLOAT.minValue") {
            Some(FormatArgResult::Valid(fmt)) if fmt.is_standard_ieee() => {
                exact_float_to_hook(ExactFloat::min_value(fmt), result_sort, false)
            }
            Some(FormatArgResult::Valid(_) | FormatArgResult::DomainError) => {
                domain_err_or_symbolic(symbol, result_sort)
            }
            Some(FormatArgResult::HostRefused(msg)) => HookEval::HostRefused(msg),
            None => HookEval::Symbolic,
        },
        ("FLOAT.int2float", [int_arg, prec_arg, exp_arg]) => {
            match (
                int_arg.kind(),
                parse_float_format_args(prec_arg, exp_arg, "FLOAT.int2float"),
            ) {
                (TermKind::Int(val), Some(FormatArgResult::Valid(fmt)))
                    if fmt.is_standard_ieee() =>
                {
                    exact_float_to_hook(ExactFloat::from_small_int(val, fmt), result_sort, false)
                }
                (TermKind::Int(_), Some(FormatArgResult::HostRefused(msg))) => {
                    HookEval::HostRefused(msg)
                }
                (TermKind::Int(_), Some(FormatArgResult::Valid(_) | FormatArgResult::DomainError)) => {
                    domain_err_or_symbolic(symbol, result_sort)
                }
                _ => HookEval::Symbolic,
            }
        }
        ("FLOAT.rat2float", [num, den, prec_arg, exp_arg]) => {
            match (
                num.kind(),
                den.kind(),
                parse_float_format_args(prec_arg, exp_arg, "FLOAT.rat2float"),
            ) {
                (TermKind::Int(numer), TermKind::Int(denom), Some(FormatArgResult::Valid(fmt)))
                    if fmt.is_standard_ieee() =>
                {
                    if denom.is_zero() {
                        return domain_err_or_symbolic(symbol, result_sort);
                    }
                    exact_float_to_hook(
                        ExactFloat::from_small_rational(numer, denom, fmt),
                        result_sort,
                        false,
                    )
                }
                (TermKind::Int(_), TermKind::Int(_), Some(FormatArgResult::HostRefused(msg))) => {
                    HookEval::HostRefused(msg)
                }
                (
                    TermKind::Int(_),
                    TermKind::Int(_),
                    Some(FormatArgResult::Valid(_) | FormatArgResult::DomainError),
                ) => domain_err_or_symbolic(symbol, result_sort),
                _ => HookEval::Symbolic,
            }
        }
        ("FLOAT.round", [flt_arg, prec_arg, exp_arg]) => {
            let f = match parse_exact_float_term(flt_arg) {
                Ok(Some(f)) => f,
                Ok(None) => return HookEval::Symbolic,
                Err(halt) => return halt,
            };
            if let (TermKind::Int(_), TermKind::Int(_)) = (prec_arg.kind(), exp_arg.kind()) {
                if f.is_nan() {
                    return HookEval::Symbolic;
                }
                match parse_float_format_args(prec_arg, exp_arg, "FLOAT.round") {
                    Some(FormatArgResult::Valid(target)) => {
                        if f.is_infinite() && target.precision() >= 2 && target.exponent_bits() >= 1
                        {
                            let sign = if f.is_sign_negative() { "-" } else { "" };
                            return HookEval::Result(Term::valid_domain_value(
                                result_sort,
                                format!("{sign}Infinity{}", target.format_suffix()),
                            ));
                        }
                        if !target.is_standard_ieee() {
                            return domain_err_or_symbolic(symbol, result_sort);
                        }
                        exact_float_to_hook(f.round_to(target), result_sort, true)
                    }
                    Some(FormatArgResult::HostRefused(msg)) => HookEval::HostRefused(msg),
                    Some(FormatArgResult::DomainError) => domain_err_or_symbolic(symbol, result_sort),
                    None => HookEval::Symbolic,
                }
            } else {
                HookEval::Symbolic
            }
        }
        ("FLOAT.root", [f_arg, n_arg]) => {
            let f = match parse_exact_float_term(f_arg) {
                Ok(Some(f)) => f,
                Ok(None) => return HookEval::Symbolic,
                Err(halt) => return halt,
            };
            let TermKind::Int(deg) = n_arg.kind() else {
                return HookEval::Symbolic;
            };
            if f.is_nan() {
                return HookEval::Symbolic;
            }
            if deg.is_negative() || deg.is_zero() {
                return domain_err_or_symbolic(symbol, result_sort);
            }
            exact_float_to_hook(f.root(deg), result_sort, true)
        }
        (op, [a]) => {
            let f = match parse_exact_float_term(a) {
                Ok(Some(f)) => f,
                Ok(None) => return HookEval::Symbolic,
                Err(halt) => return halt,
            };
            if f.is_nan() {
                return HookEval::Symbolic;
            }
            match op {
                "FLOAT.abs" => {
                    HookEval::Result(Term::valid_domain_value(result_sort, f.abs().to_kore_string()))
                }
                "FLOAT.neg" => {
                    HookEval::Result(Term::valid_domain_value(result_sort, f.neg().to_kore_string()))
                }
                "FLOAT.ceil" | "FLOAT.floor" | "FLOAT.trunc" => {
                    let res = match op {
                        "FLOAT.ceil" => f.ceil(),
                        "FLOAT.floor" => f.floor(),
                        _ => f.trunc(),
                    };
                    // Under strict KORE reading (`t247`), rounding a nonzero float to zero leaves
                    // zero's sign unnamed; hold symbolically so `infer_float_class` exposes `Zero`.
                    if !f.is_zero()
                        && res.is_zero()
                        && !ExecutionTls::reading_policy().allow_implementation_choice
                    {
                        return HookEval::Symbolic;
                    }
                    HookEval::Result(Term::valid_domain_value(result_sort, res.to_kore_string()))
                }
                "FLOAT.sin" => exact_float_to_hook(f.sin(), result_sort, true),
                "FLOAT.cos" => exact_float_to_hook(f.cos(), result_sort, true),
                "FLOAT.tan" => exact_float_to_hook(f.tan(), result_sort, true),
                "FLOAT.asin" => exact_float_to_hook(f.asin(), result_sort, true),
                "FLOAT.acos" => exact_float_to_hook(f.acos(), result_sort, true),
                "FLOAT.atan" => exact_float_to_hook(f.atan(), result_sort, true),
                "FLOAT.exp" => {
                    if f.is_infinite() && !symbol.is_total() && !symbol.is_functional() {
                        return HookEval::Symbolic;
                    }
                    exact_float_to_hook(f.exp(), result_sort, true)
                }
                "FLOAT.log" => exact_float_to_hook(f.log(), result_sort, true),
                _ => HookEval::Symbolic,
            }
        }
        (op, [lhs_arg, rhs_arg]) => {
            if matches!(
                op,
                "FLOAT.eq" | "FLOAT.lt" | "FLOAT.le" | "FLOAT.gt" | "FLOAT.ge"
            ) && let (Some((ca, _)), Some((cb, _))) =
                (infer_float_class(lhs_arg), infer_float_class(rhs_arg))
            {
                if ca == FloatValueClass::NaN || cb == FloatValueClass::NaN {
                    return HookEval::Result(Term::bool_literal(result_sort, false));
                }
                if op == "FLOAT.eq" && ca == FloatValueClass::Zero && cb == FloatValueClass::Zero {
                    return HookEval::Result(Term::bool_literal(result_sort, true));
                }
            }
            let lhs = match parse_exact_float_term(lhs_arg) {
                Ok(Some(f)) => f,
                Ok(None) => return HookEval::Symbolic,
                Err(halt) => return halt,
            };
            let rhs = match parse_exact_float_term(rhs_arg) {
                Ok(Some(f)) => f,
                Ok(None) => return HookEval::Symbolic,
                Err(halt) => return halt,
            };
            match op {
                "FLOAT.eq" => {
                    return HookEval::Result(Term::bool_literal(
                        result_sort,
                        lhs.partial_cmp_ieee(&rhs) == Some(Ordering::Equal),
                    ));
                }
                "FLOAT.lt" => {
                    return HookEval::Result(Term::bool_literal(
                        result_sort,
                        lhs.partial_cmp_ieee(&rhs) == Some(Ordering::Less),
                    ));
                }
                "FLOAT.le" => {
                    return HookEval::Result(Term::bool_literal(
                        result_sort,
                        matches!(
                            lhs.partial_cmp_ieee(&rhs),
                            Some(Ordering::Less | Ordering::Equal)
                        ),
                    ));
                }
                "FLOAT.gt" => {
                    return HookEval::Result(Term::bool_literal(
                        result_sort,
                        lhs.partial_cmp_ieee(&rhs) == Some(Ordering::Greater),
                    ));
                }
                "FLOAT.ge" => {
                    return HookEval::Result(Term::bool_literal(
                        result_sort,
                        matches!(
                            lhs.partial_cmp_ieee(&rhs),
                            Some(Ordering::Greater | Ordering::Equal)
                        ),
                    ));
                }
                "FLOAT.max" => return eval_exact_float_min_max(result_sort, &lhs, &rhs, true),
                "FLOAT.min" => return eval_exact_float_min_max(result_sort, &lhs, &rhs, false),
                _ => {}
            }
            if lhs.format != rhs.format {
                return HookEval::Symbolic;
            }
            match op {
                "FLOAT.add" | "FLOAT.sub" | "FLOAT.mul" | "FLOAT.div" | "FLOAT.rem" => {
                    let res = match op {
                        "FLOAT.add" => lhs.add(&rhs),
                        "FLOAT.sub" => lhs.sub(&rhs),
                        "FLOAT.mul" => lhs.mul(&rhs),
                        "FLOAT.div" => lhs.div(&rhs),
                        "FLOAT.rem" => lhs.rem(&rhs),
                        _ => None,
                    };
                    match res {
                        Some(f) if !f.is_nan() => {
                            HookEval::Result(Term::valid_domain_value(result_sort, f.to_kore_string()))
                        }
                        _ => HookEval::Symbolic,
                    }
                }
                "FLOAT.pow" => match lhs.pow(&rhs) {
                    Ok(Some(f)) if !f.is_nan() => {
                        HookEval::Result(Term::valid_domain_value(result_sort, f.to_kore_string()))
                    }
                    Ok(_) => HookEval::Symbolic,
                    Err(ExactFloatError::HostRefused(msg)) => HookEval::HostRefused(msg),
                },
                "FLOAT.atan2" => {
                    if lhs.is_zero() && rhs.is_zero() {
                        return HookEval::Symbolic;
                    }
                    match lhs.atan2(&rhs) {
                        Ok(Some(f)) if !f.is_nan() => {
                            HookEval::Result(Term::valid_domain_value(result_sort, f.to_kore_string()))
                        }
                        Ok(_) => HookEval::Symbolic,
                        Err(ExactFloatError::HostRefused(msg)) => HookEval::HostRefused(msg),
                    }
                }
                _ => HookEval::Symbolic,
            }
        }
        _ => HookEval::Symbolic,
    }
}

fn eval_exact_float_min_max(
    result_sort: SortId,
    lhs: &ExactFloat,
    rhs: &ExactFloat,
    is_max: bool,
) -> HookEval {
    if (lhs.is_nan() || rhs.is_nan()) && lhs.format != rhs.format {
        return HookEval::Symbolic;
    }
    if lhs.is_nan() || rhs.is_nan() {
        // Under strict KORE default (`nan-propagates`), `min`/`max` with a NaN operand produces
        // an unnamed NaN datum rather than IEEE `minNum`/`maxNum`.
        if !ExecutionTls::reading_policy().allow_implementation_choice {
            return HookEval::Symbolic;
        }
        if lhs.is_nan() && rhs.is_nan() {
            return HookEval::Result(Term::valid_domain_value(
                result_sort,
                ExactFloat::nan(lhs.format).to_kore_string(),
            ));
        }
        if lhs.is_nan() {
            return HookEval::Result(Term::valid_domain_value(result_sort, rhs.to_kore_string()));
        }
        return HookEval::Result(Term::valid_domain_value(result_sort, lhs.to_kore_string()));
    }
    match lhs.partial_cmp_ieee(rhs) {
        Some(Ordering::Greater) => {
            let pick = if is_max { lhs } else { rhs };
            HookEval::Result(Term::valid_domain_value(result_sort, pick.to_kore_string()))
        }
        Some(Ordering::Less) => {
            let pick = if is_max { rhs } else { lhs };
            HookEval::Result(Term::valid_domain_value(result_sort, pick.to_kore_string()))
        }
        Some(Ordering::Equal) => {
            if lhs.is_zero() && rhs.is_zero() && lhs.format == rhs.format {
                if lhs.is_sign_negative() != rhs.is_sign_negative() {
                    return HookEval::Symbolic;
                }
                return HookEval::Result(Term::valid_domain_value(result_sort, lhs.to_kore_string()));
            }
            if lhs.format == rhs.format {
                HookEval::Result(Term::valid_domain_value(result_sort, lhs.to_kore_string()))
            } else {
                HookEval::Symbolic
            }
        }
        None => HookEval::Symbolic,
    }
}

#[cfg(test)]
mod tests {
    use kayo_hooks::lookup_hook;

    use super::{HookEval, SmallMInt, eval_mint_hook, eval_pure_hook};
    use crate::native::symbol::{DefinitionEpoch, SymbolFlags, SymbolTable};
    use crate::native::term::{Term, TermKind};

    #[test]
    fn mint_and_float_hook_results_are_valid_canonical_domain_values() {
        let _tls = crate::native::tls::ExecutionTls::swap(
            crate::native::tls::ExecutionTlsState::new(crate::ReadingPolicy::permissive()),
        );
        let mut table = SymbolTable::new(DefinitionEpoch::new(9));
        let sort_mint = table.intern_sort("SortMIntW8").id();
        let sort_float = table.intern_sort("SortFloat").id();

        let eval = |table: &mut SymbolTable, hook: &str, args: &[Term], ret| -> Term {
            let id = lookup_hook(hook).expect(hook).id;
            let arg_sorts: Vec<_> = args.iter().map(Term::sort).collect();
            let sym = table.intern_symbol(
                hook,
                &arg_sorts,
                ret,
                SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
                Some(id),
            );
            match eval_pure_hook(id, &sym, args, table) {
                HookEval::Result(t) => t,
                HookEval::Symbolic
                | HookEval::Bottom(_)
                | HookEval::ResultWithGuard(_, _)
                | HookEval::HostRefused(_)
                | HookEval::MemoryLimit(_) => panic!("{hook}: expected a concrete result"),
            }
        };
        let check = |hook: &str, result: &Term, expected: &str| {
            assert!(!result.may_contain_held_invalid_dv(), "{hook} produced a held-invalid DV");
            match result.kind() {
                TermKind::DomainValue { value, .. } => {
                    assert_eq!(value.as_ref(), expected, "{hook} spelling");
                }
                other => panic!("{hook}: expected DV, got {other:?}"),
            }
        };

        let m = |s: &str| Term::domain_value(sort_mint, s);
        for (hook, args, expected) in [
            ("MINT.add", vec![m("200p8"), m("100p8")], "44p8"),
            ("MINT.neg", vec![m("1p8")], "255p8"),
            ("MINT.not", vec![m("0p8")], "255p8"),
            ("MINT.umax", vec![m("3p8"), m("250p8")], "250p8"),
            ("MINT.umin", vec![m("3p8"), m("250p8")], "3p8"),
            ("MINT.smax", vec![m("3p8"), m("250p8")], "3p8"),
            ("MINT.smin", vec![m("3p8"), m("250p8")], "250p8"),
        ] {
            let result = eval(&mut table, hook, &args, sort_mint);
            check(hook, &result, expected);
        }

        let f = |s: &str| Term::domain_value(sort_float, s);
        for (hook, args, expected) in [
            ("FLOAT.neg", vec![f("1.5p53x11")], "-1.5p53x11"),
            ("FLOAT.abs", vec![f("-1.5p53x11")], "1.5p53x11"),
            ("FLOAT.add", vec![f("1.5p53x11"), f("2.0p53x11")], "3.5p53x11"),
            ("FLOAT.min", vec![f("1.5p53x11"), f("2.0p53x11")], "1.5p53x11"),
            ("FLOAT.max", vec![f("1.5p53x11"), f("2.0p53x11")], "2.0p53x11"),
        ] {
            let result = eval(&mut table, hook, &args, sort_float);
            check(hook, &result, expected);
            assert_eq!(
                result,
                Term::canonical_domain_value(sort_float, expected, &table),
                "{hook} must equal the canonical DV"
            );
        }
    }

    #[test]
    fn native_mint_fast_path_agrees_with_bigint_path() {
        const UNARY: &[&str] = &[
            "MINT.bitwidth",
            "MINT.uvalue",
            "MINT.svalue",
            "MINT.neg",
            "MINT.not",
        ];
        const BINARY: &[&str] = &[
            "MINT.add", "MINT.sub", "MINT.mul", "MINT.and", "MINT.or", "MINT.xor", "MINT.shl",
            "MINT.lshr", "MINT.ashr", "MINT.udiv", "MINT.urem", "MINT.sdiv", "MINT.srem",
            "MINT.pow", "MINT.eq", "MINT.ne", "MINT.ult", "MINT.ule", "MINT.ugt", "MINT.uge",
            "MINT.slt", "MINT.sle", "MINT.sgt", "MINT.sge", "MINT.umax", "MINT.umin",
            "MINT.smax", "MINT.smin",
        ];
        let mut table = SymbolTable::new(DefinitionEpoch::new(5));
        let sort = table.intern_sort("SortMInt").id();
        let fast = |v: u64, w: u32| Term::domain_value(sort, format!("{v}p{w}"));
        let slow = |v: u64, w: u32| Term::domain_value(sort, format!("+{v}p{w}"));
        let run = |name: &str, args: &[Term]| match eval_mint_hook(name, sort, args, &table) {
            HookEval::Result(t) => t,
            HookEval::Symbolic
            | HookEval::Bottom(_)
            | HookEval::ResultWithGuard(_, _)
            | HookEval::HostRefused(_)
            | HookEval::MemoryLimit(_) => panic!("{name}{args:?}: expected a concrete result"),
        };

        for width in [1_u32, 2, 3, 8, 13, 32, 63, 64] {
            let mask = u64::MAX >> (64 - width);
            let half = mask >> 1;
            let samples = [
                0,
                1 & mask,
                2 & mask,
                3 & mask,
                5 & mask,
                7 & mask,
                half,
                half.wrapping_add(1) & mask,
                mask.saturating_sub(1),
                mask,
                0x5555_5555_5555_5555 & mask,
            ];
            for &x in &samples {
                assert!(SmallMInt::parse(&fast(x, width)).is_some());
                assert!(SmallMInt::parse(&slow(x, width)).is_none());
                for name in UNARY {
                    assert_eq!(
                        run(name, &[fast(x, width)]),
                        run(name, &[slow(x, width)]),
                        "{name}({x}p{width})"
                    );
                }
                for &y in &samples {
                    for name in BINARY {
                        assert_eq!(
                            run(name, &[fast(x, width), fast(y, width)]),
                            run(name, &[slow(x, width), slow(y, width)]),
                            "{name}({x}p{width}, {y}p{width})"
                        );
                    }
                }
            }
        }
        assert_eq!(
            run("MINT.add", &[fast(1, 8), fast(1, 16)]),
            Term::bottom(sort),
            "width mismatch is bottom on the native path"
        );
        assert!(SmallMInt::parse(&fast(256, 8)).is_none(), "non-normalized spelling");
        assert!(SmallMInt::parse(&Term::domain_value(sort, "1p65")).is_none());
        assert!(SmallMInt::parse(&Term::domain_value(sort, "1p0")).is_none());
    }

    #[test]
    fn native_mint_hooks_refuse_widths_above_cap() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(6));
        let sort = table.intern_sort("SortMInt").id();
        let huge = Term::domain_value(sort, "1p4294967295");
        let over = Term::domain_value(sort, format!("1p{}", kayo_hooks::MAX_MINT_WIDTH + 1));
        for arg in [&huge, &over] {
            for name in ["MINT.neg", "MINT.not", "MINT.svalue", "MINT.uvalue", "MINT.MInt2bytes"] {
                assert!(
                    matches!(
                        eval_mint_hook(name, sort, std::slice::from_ref(arg), &table),
                        HookEval::Symbolic
                    ),
                    "{name}({arg:?}) must stay unevaluated"
                );
            }
            assert!(matches!(
                eval_mint_hook("MINT.add", sort, &[arg.clone(), arg.clone()], &table),
                HookEval::Symbolic
            ));
        }
    }

    #[test]
    fn set_list2set_handles_empty_duplicates_and_symbolic_lists() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(1));
        let sort_int = table.intern_sort("SortInt").id();
        let sort_kitem = table.intern_sort("SortKItem").id();
        let sort_list = table.intern_sort("SortList").id();
        let sort_set = table.intern_sort("SortSet").id();

        let hook_id = lookup_hook("SET.list2set").expect("SET.list2set hook").id;
        let list2set_sym = table.intern_symbol(
            "LblList2Set",
            &[sort_list],
            sort_set,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(hook_id),
        );
        let uneval_fn = table.intern_symbol(
            "Lblf",
            &[sort_int],
            sort_int,
            SymbolFlags::FUNCTION,
            None,
        );

        let inj_int = |n: i64| Term::injection(sort_int, sort_kitem, Term::int_literal(sort_int, n));

        // Empty BuiltinList -> empty BuiltinSet of result sort.
        let empty_list = Term::builtin_list(sort_list, []);
        match eval_pure_hook(hook_id, &list2set_sym, &[empty_list], &table) {
            HookEval::Result(res) => {
                assert_eq!(res.sort(), sort_set);
                assert!(res.is_ceil_free());
                assert_eq!(res, Term::builtin_set(sort_set, []));
            }
            HookEval::Symbolic
            | HookEval::Bottom(_)
            | HookEval::ResultWithGuard(_, _)
            | HookEval::HostRefused(_)
            | HookEval::MemoryLimit(_) => {
                panic!("expected empty BuiltinList to evaluate")
            }
        }

        // Unsorted ground BuiltinList with duplicates -> canonical sorted deduplicated BuiltinSet.
        let dup_list = Term::builtin_list(
            sort_list,
            [inj_int(3), inj_int(1), inj_int(2), inj_int(1), inj_int(3)],
        );
        match eval_pure_hook(hook_id, &list2set_sym, &[dup_list], &table) {
            HookEval::Result(res) => {
                assert_eq!(res.sort(), sort_set);
                assert!(res.is_ceil_free());
                match res.kind() {
                    TermKind::BuiltinSet { sort, elements } => {
                        assert_eq!(*sort, sort_set);
                        assert_eq!(elements.to_vec(), vec![inj_int(1), inj_int(2), inj_int(3)]);
                    }
                    other => panic!("expected BuiltinSet, got {other:?}"),
                }
            }
            HookEval::Symbolic
            | HookEval::Bottom(_)
            | HookEval::ResultWithGuard(_, _)
            | HookEval::HostRefused(_)
            | HookEval::MemoryLimit(_) => {
                panic!("expected ground BuiltinList to evaluate")
            }
        }

        // Symbolic list variable stays symbolic.
        let sym_list = Term::element_variable(0, sort_list);
        assert!(matches!(
            eval_pure_hook(hook_id, &list2set_sym, &[sym_list], &table),
            HookEval::Symbolic
        ));

        // BuiltinList containing a symbolic element stays symbolic.
        let list_with_var = Term::builtin_list(
            sort_list,
            [inj_int(1), Term::element_variable(1, sort_kitem)],
        );
        assert!(matches!(
            eval_pure_hook(hook_id, &list2set_sym, &[list_with_var], &table),
            HookEval::Symbolic
        ));

        // BuiltinList containing a ground non-constructor function application stays symbolic.
        let non_canonical = Term::injection(
            sort_int,
            sort_kitem,
            Term::application(uneval_fn, [Term::int_literal(sort_int, 1_i64)]),
        );
        let list_with_fn = Term::builtin_list(sort_list, [inj_int(1), non_canonical]);
        assert!(matches!(
            eval_pure_hook(hook_id, &list_with_fn_sym(&mut table, sort_list, sort_set), &[list_with_fn], &table),
            HookEval::Symbolic
        ));
    }

    fn list_with_fn_sym(table: &mut SymbolTable, sort_list: super::SortId, sort_set: super::SortId) -> super::Symbol {
        let hook_id = lookup_hook("SET.list2set").expect("SET.list2set hook").id;
        table.intern_symbol(
            "LblList2Set",
            &[sort_list],
            sort_set,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(hook_id),
        )
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive audit table covering all 319 pure hooks in HOOK_REGISTRY"
    )]
    fn exhaustive_hook_registry_pure_hook_audit_invariant() {
        use std::collections::BTreeSet;
        use kayo_hooks::{HookPurity, all_hooks};

        const PURE_SORT_HOOKS: &[&str] = &[
            "BOOL.Bool",
            "BUFFER.StringBuffer",
            "BYTES.Bytes",
            "FLOAT.Float",
            "ID.Id",
            "INT.Int",
            "K.K",
            "K.KItem",
            "KVAR.KVar",
            "LIST.List",
            "MAP.Map",
            "MINT.MInt",
            "RANGEMAP.RangeMap",
            "SET.Set",
            "STRING.String",
        ];

        const IMPLEMENTED_PURE_FUNCTION_HOOKS: &[&str] = &[
            "BOOL.and",
            "BOOL.andThen",
            "BOOL.eq",
            "BOOL.implies",
            "BOOL.ne",
            "BOOL.not",
            "BOOL.or",
            "BOOL.orElse",
            "BOOL.xor",
            "BUFFER.concat",
            "BUFFER.toString",
            "BYTES.bytes2hex",
            "BYTES.bytes2int",
            "BYTES.bytes2string",
            "BYTES.concat",
            "BYTES.decodeBytes",
            "BYTES.empty",
            "BYTES.encodeBytes",
            "BYTES.get",
            "BYTES.getMInt",
            "BYTES.int2bytes",
            "BYTES.length",
            "BYTES.lengthMInt",
            "BYTES.memset",
            "BYTES.padLeft",
            "BYTES.padLeftMInt",
            "BYTES.padRight",
            "BYTES.padRightMInt",
            "BYTES.replaceAt",
            "BYTES.replaceAtMInt",
            "BYTES.reverse",
            "BYTES.string2bytes",
            "BYTES.substr",
            "BYTES.substrMInt",
            "BYTES.update",
            "BYTES.updateMInt",
            "FLOAT.abs",
            "FLOAT.acos",
            "FLOAT.add",
            "FLOAT.asin",
            "FLOAT.atan",
            "FLOAT.atan2",
            "FLOAT.ceil",
            "FLOAT.cos",
            "FLOAT.div",
            "FLOAT.eq",
            "FLOAT.exp",
            "FLOAT.exponent",
            "FLOAT.exponentBits",
            "FLOAT.float2int",
            "FLOAT.floor",
            "FLOAT.ge",
            "FLOAT.gt",
            "FLOAT.int2float",
            "FLOAT.isNaN",
            "FLOAT.le",
            "FLOAT.log",
            "FLOAT.lt",
            "FLOAT.max",
            "FLOAT.maxValue",
            "FLOAT.min",
            "FLOAT.minValue",
            "FLOAT.mul",
            "FLOAT.neg",
            "FLOAT.pow",
            "FLOAT.precision",
            "FLOAT.rat2float",
            "FLOAT.rem",
            "FLOAT.root",
            "FLOAT.round",
            "FLOAT.sign",
            "FLOAT.sin",
            "FLOAT.sub",
            "FLOAT.tan",
            "FLOAT.trunc",
            "HASH.keccak256",
            "ID.string2token",
            "ID.token2string",
            "INT.abs",
            "INT.add",
            "INT.and",
            "INT.bitRange",
            "INT.ediv",
            "INT.emod",
            "INT.eq",
            "INT.ge",
            "INT.gt",
            "INT.le",
            "INT.log2",
            "INT.lt",
            "INT.max",
            "INT.min",
            "INT.mul",
            "INT.ne",
            "INT.not",
            "INT.or",
            "INT.pow",
            "INT.powmod",
            "INT.shl",
            "INT.shr",
            "INT.signExtendBitRange",
            "INT.sub",
            "INT.tdiv",
            "INT.tmod",
            "INT.xor",
            "JSON.isValid",
            "JSON.json2string",
            "JSON.parse",
            "JSON.string2json",
            "JSON.unparse",
            "KEQUAL.eq",
            "KEQUAL.ite",
            "KEQUAL.ne",
            "KREFLECTION.getKLabel",
            "KREFLECTION.printKORE",
            "KREFLECTION.sort",
            "KRYPTO.keccak256",
            "KRYPTO.keccak256raw",
            "LIST.concat",
            "LIST.element",
            "LIST.fill",
            "LIST.get",
            "LIST.getMInt",
            "LIST.in",
            "LIST.make",
            "LIST.push",
            "LIST.range",
            "LIST.size",
            "LIST.sizeMInt",
            "LIST.unit",
            "LIST.update",
            "LIST.updateAll",
            "LIST.updateMInt",
            "MAP.choice",
            "MAP.concat",
            "MAP.difference",
            "MAP.element",
            "MAP.in_keys",
            "MAP.inclusion",
            "MAP.keys",
            "MAP.keys_list",
            "MAP.lookup",
            "MAP.lookupOrDefault",
            "MAP.remove",
            "MAP.removeAll",
            "MAP.size",
            "MAP.unit",
            "MAP.update",
            "MAP.updateAll",
            "MAP.values",
            "MINT.add",
            "MINT.and",
            "MINT.ashr",
            "MINT.bitwidth",
            "MINT.bytes2MInt",
            "MINT.eq",
            "MINT.integer",
            "MINT.lshr",
            "MINT.MInt2bytes",
            "MINT.mul",
            "MINT.ne",
            "MINT.neg",
            "MINT.not",
            "MINT.or",
            "MINT.pow",
            "MINT.round",
            "MINT.sdiv",
            "MINT.sext",
            "MINT.sge",
            "MINT.sgt",
            "MINT.shl",
            "MINT.sle",
            "MINT.slt",
            "MINT.smax",
            "MINT.smin",
            "MINT.srem",
            "MINT.sub",
            "MINT.svalue",
            "MINT.udiv",
            "MINT.uge",
            "MINT.ugt",
            "MINT.ule",
            "MINT.ult",
            "MINT.umax",
            "MINT.umin",
            "MINT.urem",
            "MINT.uvalue",
            "MINT.xor",
            "RANGEMAP.choice",
            "RANGEMAP.concat",
            "RANGEMAP.difference",
            "RANGEMAP.elementRng",
            "RANGEMAP.find_range",
            "RANGEMAP.in_keys",
            "RANGEMAP.inclusion",
            "RANGEMAP.keys",
            "RANGEMAP.keys_list",
            "RANGEMAP.lookup",
            "RANGEMAP.lookupOrDefault",
            "RANGEMAP.removeAll",
            "RANGEMAP.removeRng",
            "RANGEMAP.size",
            "RANGEMAP.unit",
            "RANGEMAP.updateAll",
            "RANGEMAP.updateRng",
            "RANGEMAP.values",
            "RAT.add",
            "RAT.div",
            "RAT.eq",
            "RAT.ge",
            "RAT.gt",
            "RAT.le",
            "RAT.lt",
            "RAT.max",
            "RAT.min",
            "RAT.mul",
            "RAT.ne",
            "RAT.pow",
            "RAT.sub",
            "SET.choice",
            "SET.concat",
            "SET.difference",
            "SET.element",
            "SET.in",
            "SET.inclusion",
            "SET.intersection",
            "SET.list2set",
            "SET.set2list",
            "SET.size",
            "SET.union",
            "SET.unit",
            "STRING.base2string",
            "STRING.chr",
            "STRING.concat",
            "STRING.countAllOccurrences",
            "STRING.eq",
            "STRING.find",
            "STRING.findChar",
            "STRING.float2string",
            "STRING.floatFormat",
            "STRING.ge",
            "STRING.gt",
            "STRING.int2string",
            "STRING.le",
            "STRING.length",
            "STRING.lt",
            "STRING.ne",
            "STRING.ord",
            "STRING.replace",
            "STRING.replaceAll",
            "STRING.replaceFirst",
            "STRING.rfind",
            "STRING.rfindChar",
            "STRING.string2base",
            "STRING.string2float",
            "STRING.string2int",
            "STRING.string2token",
            "STRING.substr",
            "STRING.token2string",
        ];

        const TRACKED_NON_EVALUATED_PURE_HOOKS: &[&str] = &[
            "HASH.ripemd160",
            "HASH.sha256",
            "HASH.sha3_256",
            "KRYPTO.blake2b256",
            "KRYPTO.blake2b256raw",
            "KRYPTO.blake2compress",
            "KRYPTO.bls12G1Add",
            "KRYPTO.bls12G1InSubgroup",
            "KRYPTO.bls12G1Msm",
            "KRYPTO.bls12G1Mul",
            "KRYPTO.bls12G1OnCurve",
            "KRYPTO.bls12G2Add",
            "KRYPTO.bls12G2InSubgroup",
            "KRYPTO.bls12G2Msm",
            "KRYPTO.bls12G2Mul",
            "KRYPTO.bls12G2OnCurve",
            "KRYPTO.bls12MapFp2ToG2",
            "KRYPTO.bls12MapFpToG1",
            "KRYPTO.bls12PairingCheck",
            "KRYPTO.bn128add",
            "KRYPTO.bn128ate",
            "KRYPTO.bn128g2valid",
            "KRYPTO.bn128mul",
            "KRYPTO.bn128valid",
            "KRYPTO.ecdsaPubKey",
            "KRYPTO.ecdsaRecover",
            "KRYPTO.ecdsaSign",
            "KRYPTO.ed25519verify",
            "KRYPTO.p256verify",
            "KRYPTO.ripemd160",
            "KRYPTO.ripemd160raw",
            "KRYPTO.sha256",
            "KRYPTO.sha256raw",
            "KRYPTO.sha3",
            "KRYPTO.sha3256",
            "KRYPTO.sha3raw",
            "KRYPTO.sha512",
            "KRYPTO.sha512_256",
            "KRYPTO.sha512_256raw",
            "KRYPTO.sha512raw",
            "KRYPTO.verifyKZGProof",
            "MINT.literal",
            "SECP256K1.ecdsaRecover",
            "STRING.category",
            "STRING.directionality",
        ];

        let registry_pure: BTreeSet<&str> = all_hooks()
            .iter()
            .filter(|h| h.purity == HookPurity::Pure)
            .map(|h| h.canonical_name)
            .collect();

        let sorts: BTreeSet<&str> = PURE_SORT_HOOKS.iter().copied().collect();
        let impls: BTreeSet<&str> = IMPLEMENTED_PURE_FUNCTION_HOOKS.iter().copied().collect();
        let tracked: BTreeSet<&str> = TRACKED_NON_EVALUATED_PURE_HOOKS.iter().copied().collect();

        assert_eq!(sorts.len(), PURE_SORT_HOOKS.len(), "duplicate sort hook");
        assert_eq!(impls.len(), IMPLEMENTED_PURE_FUNCTION_HOOKS.len(), "duplicate implemented hook");
        assert_eq!(tracked.len(), TRACKED_NON_EVALUATED_PURE_HOOKS.len(), "duplicate tracked hook");
        assert!(sorts.is_disjoint(&impls), "sort and implemented hook sets must be disjoint");
        assert!(sorts.is_disjoint(&tracked), "sort and tracked hook sets must be disjoint");
        assert!(impls.is_disjoint(&tracked), "implemented and tracked hook sets must be disjoint");

        let mut covered = BTreeSet::new();
        covered.extend(&sorts);
        covered.extend(&impls);
        covered.extend(&tracked);

        let missing: Vec<&str> = registry_pure.difference(&covered).copied().collect();
        let extra: Vec<&str> = covered.difference(&registry_pure).copied().collect();
        assert!(
            missing.is_empty() && extra.is_empty(),
            "HOOK_REGISTRY pure-hook drift detected! missing={missing:?} extra={extra:?}"
        );
        assert_eq!(registry_pure.len(), 319);
        assert_eq!(sorts.len(), 15);
        assert_eq!(impls.len(), 259);
        assert_eq!(tracked.len(), 45);
    }

    #[test]
    fn keccak256_matches_ethereum_test_vectors() {
        let to_hex = |d: [u8; 32]| -> String {
            let mut s = String::with_capacity(64);
            for b in d {
                let _ = std::fmt::Write::write_fmt(&mut s, format_args!("{b:02x}"));
            }
            s
        };
        assert_eq!(
            to_hex(super::keccak256_bytes(b"")),
            "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
        );
        assert_eq!(
            to_hex(super::keccak256_bytes(&[0u8; 32])),
            "290decd9548b62a8d60345a988386fc84ba6bc95484008f6362f93160ef3e563"
        );
    }

    #[test]
    fn hook_work_cost_collections_scale_proportionally_and_skip_small() {
        use super::hook_work_cost;

        let mut table = SymbolTable::new(DefinitionEpoch::new(2));
        let sort_int = table.intern_sort("SortInt").id();
        let sort_kitem = table.intern_sort("SortKItem").id();
        let sort_set = table.intern_sort("SortSet").id();
        let sort_map = table.intern_sort("SortMap").id();
        let sort_list = table.intern_sort("SortList").id();

        let inj_int = |n: i64| Term::injection(sort_int, sort_kitem, Term::int_literal(sort_int, n));

        let set15 = Term::builtin_set(sort_set, (0_i64..15).map(inj_int).collect::<Vec<_>>());
        let set16 = Term::builtin_set(sort_set, (0_i64..16).map(inj_int).collect::<Vec<_>>());
        let set400 = Term::builtin_set(sort_set, (0_i64..400).map(inj_int).collect::<Vec<_>>());
        let empty_set = Term::builtin_set(sort_set, []);
        assert_eq!(hook_work_cost("SET.concat", &[set15.clone(), empty_set.clone()]), 0);
        assert_eq!(hook_work_cost("SET.concat", &[set16.clone(), empty_set]), 1);
        assert_eq!(hook_work_cost("SET.in", &[inj_int(0), set15]), 0);
        assert_eq!(hook_work_cost("SET.in", &[inj_int(0), set16]), 0);
        assert_eq!(hook_work_cost("SET.in", &[inj_int(0), set400.clone()]), 0);
        assert_eq!(hook_work_cost("SET.size", std::slice::from_ref(&set400)), 0);
        assert_eq!(hook_work_cost("SET.choice", &[set400]), 0);

        let map50 = Term::builtin_map(
            sort_map,
            (0_i64..50)
                .map(|i| (inj_int(i), inj_int(i + 1)))
                .collect::<Vec<_>>(),
        );
        let map400 = Term::builtin_map(
            sort_map,
            (0_i64..400)
                .map(|i| (inj_int(i), inj_int(i + 1)))
                .collect::<Vec<_>>(),
        );
        for map in [&map50, &map400] {
            assert_eq!(hook_work_cost("MAP.lookup", &[map.clone(), inj_int(5)]), 0);
            assert_eq!(
                hook_work_cost("MAP.lookupOrDefault", &[map.clone(), inj_int(5), inj_int(0)]),
                0
            );
            assert_eq!(hook_work_cost("MAP.in_keys", &[inj_int(5), map.clone()]), 0);
            assert_eq!(hook_work_cost("MAP.size", std::slice::from_ref(map)), 0);
            assert_eq!(hook_work_cost("MAP.choice", std::slice::from_ref(map)), 0);
        }
        assert_eq!(
            hook_work_cost("MAP.update", &[map400.clone(), inj_int(5), inj_int(9)]),
            25
        );
        assert_eq!(hook_work_cost("MAP.keys", &[map400]), 25);

        let list160 = Term::builtin_list(sort_list, (0_i64..160).map(inj_int).collect::<Vec<_>>());
        assert_eq!(
            hook_work_cost("LIST.get", &[list160.clone(), Term::int_literal(sort_int, 5_i64)]),
            0
        );
        assert_eq!(hook_work_cost("LIST.size", std::slice::from_ref(&list160)), 0);
        assert_eq!(hook_work_cost("LIST.concat", &[list160.clone(), list160.clone()]), 20);
        assert_eq!(
            hook_work_cost("LIST.make", &[Term::int_literal(sort_int, 1_600_i64), inj_int(0)]),
            100
        );
        assert_eq!(
            hook_work_cost("LIST.make", &[Term::int_literal(sort_int, 15_i64), inj_int(0)]),
            0
        );
        assert_eq!(
            hook_work_cost(
                "LIST.fill",
                &[
                    list160,
                    Term::int_literal(sort_int, 0_i64),
                    Term::int_literal(sort_int, 160_i64),
                    inj_int(0),
                ]
            ),
            20
        );
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "verifies sorted and unsorted map and set point-query parity across hits and misses"
    )]
    fn sorted_and_unsorted_map_and_set_point_queries_agree() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(4));
        let sort_int = table.intern_sort("SortInt").id();
        let sort_bool = table.intern_sort("SortBool").id();
        let sort_kitem = table.intern_sort("SortKItem").id();
        let sort_map = table.intern_sort("SortMap").id();
        let sort_set = table.intern_sort("SortSet").id();

        let inj_int = |n: i64| Term::injection(sort_int, sort_kitem, Term::int_literal(sort_int, n));
        let map_update_sym = table.intern_symbol(
            "updateMap",
            &[sort_map, sort_kitem, sort_kitem],
            sort_map,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("MAP.update").expect("MAP.update").id),
        );
        let map_lookup_default_sym = table.intern_symbol(
            "lookupOrDefault",
            &[sort_map, sort_kitem, sort_kitem],
            sort_kitem,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("MAP.lookupOrDefault").expect("MAP.lookupOrDefault").id),
        );
        let map_in_keys_sym = table.intern_symbol(
            "inKeys",
            &[sort_kitem, sort_map],
            sort_bool,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("MAP.in_keys").expect("MAP.in_keys").id),
        );
        let set_union_sym = table.intern_symbol(
            "unionSet",
            &[sort_set, sort_set],
            sort_set,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("SET.union").expect("SET.union").id),
        );
        let set_in_sym = table.intern_symbol(
            "inSet",
            &[sort_kitem, sort_set],
            sort_bool,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("SET.in").expect("SET.in").id),
        );

        let mut sorted_map = Term::builtin_map(sort_map, []);
        for i in (0_i64..64).rev() {
            let HookEval::Result(next) = eval_pure_hook(
                map_update_sym.hook().expect("hook"),
                &map_update_sym,
                &[sorted_map, inj_int(i), inj_int(i * 10)],
                &table,
            ) else {
                panic!("expected validated map update");
            };
            sorted_map = next;
        }
        assert!(sorted_map.is_sorted_collection());
        assert!(sorted_map.is_ceil_free());

        let unsorted_map = Term::builtin_map(
            sort_map,
            (0_i64..64)
                .rev()
                .map(|i| (inj_int(i), inj_int(i * 10)))
                .collect::<Vec<_>>(),
        );
        assert!(!unsorted_map.is_sorted_collection());

        for key_val in [0_i64, 31, 63, 99] {
            let key = inj_int(key_val);
            let default = inj_int(-1);
            let HookEval::Result(s_res) = eval_pure_hook(
                map_lookup_default_sym.hook().expect("hook"),
                &map_lookup_default_sym,
                &[sorted_map.clone(), key.clone(), default.clone()],
                &table,
            ) else {
                panic!("sorted lookupOrDefault failed");
            };
            let HookEval::Result(u_res) = eval_pure_hook(
                map_lookup_default_sym.hook().expect("hook"),
                &map_lookup_default_sym,
                &[unsorted_map.clone(), key.clone(), default],
                &table,
            ) else {
                panic!("unsorted lookupOrDefault failed");
            };
            assert_eq!(s_res, u_res);
            let expected = if key_val < 64 {
                inj_int(key_val * 10)
            } else {
                inj_int(-1)
            };
            assert_eq!(s_res, expected);

            let HookEval::Result(s_in) = eval_pure_hook(
                map_in_keys_sym.hook().expect("hook"),
                &map_in_keys_sym,
                &[key.clone(), sorted_map.clone()],
                &table,
            ) else {
                panic!("sorted in_keys failed");
            };
            let HookEval::Result(u_in) = eval_pure_hook(
                map_in_keys_sym.hook().expect("hook"),
                &map_in_keys_sym,
                &[key, unsorted_map.clone()],
                &table,
            ) else {
                panic!("unsorted in_keys failed");
            };
            assert_eq!(s_in, u_in);
            assert_eq!(s_in, Term::bool_literal(sort_bool, key_val < 64));
        }

        let unsorted_set = Term::builtin_set(sort_set, (0_i64..64).rev().map(inj_int).collect::<Vec<_>>());
        let HookEval::Result(sorted_set) = eval_pure_hook(
            set_union_sym.hook().expect("hook"),
            &set_union_sym,
            &[unsorted_set.clone(), Term::builtin_set(sort_set, [inj_int(64)])],
            &table,
        ) else {
            panic!("sorted set union failed");
        };
        assert!(sorted_set.is_sorted_collection());
        for probe in [0_i64, 32, 64, 99] {
            let HookEval::Result(res) = eval_pure_hook(
                set_in_sym.hook().expect("hook"),
                &set_in_sym,
                &[inj_int(probe), sorted_set.clone()],
                &table,
            ) else {
                panic!("sorted SET.in failed");
            };
            assert_eq!(res, Term::bool_literal(sort_bool, probe <= 64));
        }
    }

    #[test]
    fn hook_work_cost_strings_bytes_buffers_crypto_and_bigint() {
        use kayo_hooks::SmallInt;

        use super::hook_work_cost;

        let mut table = SymbolTable::new(DefinitionEpoch::new(3));
        let sort_int = table.intern_sort("SortInt").id();
        let sort_string = table.intern_sort("SortString").id();
        let sort_bytes = table.intern_sort("SortBytes").id();
        let sort_buf = table.intern_sort("SortStringBuffer").id();

        let s63 = Term::string_literal(sort_string, "x".repeat(63));
        let s64 = Term::string_literal(sort_string, "x".repeat(64));
        let empty_s = Term::string_literal(sort_string, "");
        assert_eq!(hook_work_cost("STRING.concat", &[s63.clone(), empty_s.clone()]), 0);
        assert_eq!(hook_work_cost("STRING.concat", &[s64.clone(), empty_s]), 1);
        assert_eq!(hook_work_cost("JSON.string2json", std::slice::from_ref(&s63)), 0);
        assert_eq!(hook_work_cost("JSON.string2json", std::slice::from_ref(&s64)), 1);

        let b63 = Term::bytes_literal(sort_bytes, vec![0_u8; 63]);
        let b640 = Term::bytes_literal(sort_bytes, vec![0_u8; 640]);
        assert_eq!(hook_work_cost("BYTES.reverse", std::slice::from_ref(&b63)), 0);
        assert_eq!(hook_work_cost("BYTES.reverse", std::slice::from_ref(&b640)), 10);
        assert_eq!(
            hook_work_cost(
                "BYTES.padLeft",
                &[
                    Term::bytes_literal(sort_bytes, vec![]),
                    Term::int_literal(sort_int, 6_400_i64),
                    Term::int_literal(sort_int, 0_i64),
                ]
            ),
            100
        );
        assert_eq!(
            hook_work_cost(
                "BYTES.int2bytes",
                &[
                    Term::int_literal(sort_int, 6_400_i64),
                    Term::int_literal(sort_int, 1_i64),
                    Term::int_literal(sort_int, 0_i64),
                ]
            ),
            100
        );
        assert_eq!(hook_work_cost("KRYPTO.keccak256", std::slice::from_ref(&b640)), 10);
        assert_eq!(hook_work_cost("HASH.keccak256", std::slice::from_ref(&b640)), 10);

        let buf_empty_sym = table.intern_symbol(
            "emptyBuf",
            &[],
            sort_buf,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("BUFFER.empty").expect("BUFFER.empty").id),
        );
        let buf_concat_sym = table.intern_symbol(
            "concatBuf",
            &[sort_buf, sort_string],
            sort_buf,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("BUFFER.concat").expect("BUFFER.concat").id),
        );
        let buf_with_640 = Term::application(
            buf_concat_sym,
            [
                Term::application(buf_empty_sym, []),
                Term::string_literal(sort_string, "z".repeat(640)),
            ],
        );
        assert_eq!(hook_work_cost("BUFFER.concat", &[buf_with_640.clone(), s64]), 11);
        assert_eq!(
            hook_work_cost("BUFFER.toString", std::slice::from_ref(&buf_with_640)),
            10
        );

        let small_big = SmallInt::ONE.shl(&SmallInt::from(1023_i64)).expect("2^1023");
        let huge_big = SmallInt::ONE.shl(&SmallInt::from(2048_i64)).expect("2^2048");
        assert_eq!(
            hook_work_cost(
                "INT.mul",
                &[
                    Term::int_literal(sort_int, small_big),
                    Term::int_literal(sort_int, 3_i64),
                ]
            ),
            0
        );
        assert_eq!(
            hook_work_cost(
                "INT.mul",
                &[
                    Term::int_literal(sort_int, huge_big),
                    Term::int_literal(sort_int, 3_i64),
                ]
            ),
            8
        );
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "covers every FLOAT.* hook contract through eval_pure_hook"
    )]
    fn all_39_float_hooks_contract_and_probes_via_eval_pure_hook() {
        let _tls = crate::native::tls::ExecutionTls::swap(
            crate::native::tls::ExecutionTlsState::new(crate::ReadingPolicy::permissive()),
        );
        let mut table = SymbolTable::new(DefinitionEpoch::new(5));
        let sort_int = table.intern_sort("SortInt").id();
        let sort_bool = table.intern_sort("SortBool").id();
        let sort_float = table.intern_sort("SortFloat").id();

        let mk_fn = |t: &mut SymbolTable, hook: &str, args: &[crate::native::SortId], ret| {
            let id = lookup_hook(hook).expect(hook).id;
            t.intern_symbol(
                hook,
                args,
                ret,
                SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
                Some(id),
            )
        };

        let eval_f = |t: &mut SymbolTable, hook: &str, args: &[Term], ret| -> HookEval {
            let arg_sorts: Vec<_> = args.iter().map(Term::sort).collect();
            let sym = mk_fn(t, hook, &arg_sorts, ret);
            eval_pure_hook(sym.hook().expect("hook"), &sym, args, t)
        };

        let fl = |s: &str| Term::domain_value(sort_float, s);
        let iv = |n: i64| Term::int_literal(sort_int, n);
        let ib = |s: &str| {
            Term::int_literal(
                sort_int,
                kayo_hooks::SmallInt::parse_radix(s, 10).expect("bigint"),
            )
        };

        let expect_fl = |ev: HookEval, expected: &str, ctx: &str| match ev {
            HookEval::Result(t) => match t.kind() {
                TermKind::DomainValue { value, .. } => assert_eq!(value.as_ref(), expected, "{ctx}"),
                other => panic!("{ctx}: expected float dv, got {other:?}"),
            },
            HookEval::Symbolic => panic!("{ctx}: unexpected Symbolic"),
            HookEval::HostRefused(m) => panic!("{ctx}: unexpected HostRefused({m})"),
            HookEval::MemoryLimit(m) => panic!("{ctx}: unexpected MemoryLimit({m})"),
            HookEval::ResultWithGuard(..) => panic!("{ctx}: unexpected ResultWithGuard"),
            HookEval::Bottom(s) => panic!("{ctx}: unexpected Bottom({s:?})"),
        };

        let expect_int = |ev: HookEval, expected: i64, ctx: &str| match ev {
            HookEval::Result(t) => assert_eq!(t, iv(expected), "{ctx}"),
            _ => panic!("{ctx}: expected Int({expected})"),
        };

        let expect_bool = |ev: HookEval, expected: bool, ctx: &str| match ev {
            HookEval::Result(t) => assert_eq!(t, Term::bool_literal(sort_bool, expected), "{ctx}"),
            _ => panic!("{ctx}: expected Bool({expected})"),
        };

        // 1-6: Metadata & exact queries
        expect_int(eval_f(&mut table, "FLOAT.precision", &[fl("1.0p52x11")], sort_int), 52, "precision");
        expect_int(eval_f(&mut table, "FLOAT.exponentBits", &[fl("1.0p52x11")], sort_int), 11, "exponentBits");
        expect_int(eval_f(&mut table, "FLOAT.exponent", &[fl("8.0p53x11")], sort_int), 3, "exponent");
        expect_bool(eval_f(&mut table, "FLOAT.isNaN", &[fl("NaNp53x11")], sort_bool), true, "isNaN true");
        expect_bool(eval_f(&mut table, "FLOAT.isNaN", &[fl("1.0p53x11")], sort_bool), false, "isNaN false");
        expect_bool(eval_f(&mut table, "FLOAT.sign", &[fl("-0.0p53x11")], sort_bool), true, "sign -0");
        expect_bool(eval_f(&mut table, "FLOAT.sign", &[fl("0.0p53x11")], sort_bool), false, "sign +0");
        expect_int(eval_f(&mut table, "FLOAT.float2int", &[fl("-42.75p53x11")], sort_int), -42, "float2int");

        // 7-11: Format extremes & conversions (including F4 & F8 probes)
        expect_fl(eval_f(&mut table, "FLOAT.maxValue", &[iv(5), iv(3)], sort_float), "15.5p5x3", "maxValue p5x3");
        expect_fl(eval_f(&mut table, "FLOAT.minValue", &[iv(5), iv(3)], sort_float), "0.015625p5x3", "minValue p5x3");
        expect_fl(
            eval_f(&mut table, "FLOAT.int2float", &[iv(18_014_398_509_481_989), iv(52), iv(11)], sort_float),
            "18014398509481992.0p52x11",
            "F8-i2f-p52x11",
        );
        expect_fl(
            eval_f(&mut table, "FLOAT.rat2float", &[ib("27021597764222979"), iv(3), iv(53), iv(11)], sort_float),
            "9007199254740992.0p53x11",
            "F4-r2f-tie-even",
        );
        expect_fl(
            eval_f(&mut table, "FLOAT.round", &[fl("1.5p64x15"), iv(24), iv(8)], sort_float),
            "1.5p24x8",
            "round p64x15->p24x8",
        );

        // 12-16: Unary algebraic & integer-rounding
        expect_fl(eval_f(&mut table, "FLOAT.abs", &[fl("-3.25p53x11")], sort_float), "3.25p53x11", "abs");
        expect_fl(eval_f(&mut table, "FLOAT.neg", &[fl("3.25p53x11")], sort_float), "-3.25p53x11", "neg");
        expect_fl(eval_f(&mut table, "FLOAT.ceil", &[fl("-3.25p53x11")], sort_float), "-3.0p53x11", "ceil");
        expect_fl(eval_f(&mut table, "FLOAT.floor", &[fl("-3.25p53x11")], sort_float), "-4.0p53x11", "floor");
        expect_fl(eval_f(&mut table, "FLOAT.trunc", &[fl("-3.25p53x11")], sort_float), "-3.0p53x11", "trunc");
        expect_fl(eval_f(&mut table, "FLOAT.floor", &[fl("0.5p53x11")], sort_float), "0.0p53x11", "floor(0.5)");
        expect_fl(eval_f(&mut table, "FLOAT.ceil", &[fl("-0.5p53x11")], sort_float), "-0.0p53x11", "ceil(-0.5)");
        expect_fl(eval_f(&mut table, "FLOAT.trunc", &[fl("-0.5p53x11")], sort_float), "-0.0p53x11", "trunc(-0.5)");

        // 17-23: Comparisons & min/max
        expect_bool(eval_f(&mut table, "FLOAT.eq", &[fl("0.0p53x11"), fl("-0.0p53x11")], sort_bool), true, "eq ±0");
        expect_bool(eval_f(&mut table, "FLOAT.lt", &[fl("1.0p53x11"), fl("2.0p53x11")], sort_bool), true, "lt");
        expect_bool(eval_f(&mut table, "FLOAT.le", &[fl("2.0p53x11"), fl("2.0p53x11")], sort_bool), true, "le");
        expect_bool(eval_f(&mut table, "FLOAT.gt", &[fl("3.0p53x11"), fl("2.0p53x11")], sort_bool), true, "gt");
        expect_bool(eval_f(&mut table, "FLOAT.ge", &[fl("2.0p53x11"), fl("2.0p53x11")], sort_bool), true, "ge");
        expect_fl(eval_f(&mut table, "FLOAT.min", &[fl("3.0p53x11"), fl("2.0p53x11")], sort_float), "2.0p53x11", "min");
        expect_fl(eval_f(&mut table, "FLOAT.max", &[fl("3.0p53x11"), fl("2.0p53x11")], sort_float), "3.0p53x11", "max");
        assert!(matches!(
            eval_f(&mut table, "FLOAT.min", &[fl("0.0p53x11"), fl("-0.0p53x11")], sort_float),
            HookEval::Symbolic
        ));

        // 24-29: Rational arithmetic, rem, root (including F1, F2, F3, F8 probes)
        expect_fl(
            eval_f(&mut table, "FLOAT.add", &[fl("1.0p52x11"), fl("0.0000000000000002498001805406602215953171253204345703125p52x11")], sort_float),
            "1.000000000000000444089209850062616169452667236328125p52x11",
            "F8-add-p52x11",
        );
        expect_fl(
            eval_f(&mut table, "FLOAT.sub", &[fl("1.965322840780668212090631641331128776073455810546875p52x11"), fl("0.05721807692393966748856115600574412383139133453369140625p52x11")], sort_float),
            "1.908104763856728336435253368108533322811126708984375p52x11",
            "d2-sub",
        );
        expect_fl(
            eval_f(&mut table, "FLOAT.mul", &[fl("1.675794043876938754777938811457715928554534912109375p52x11"), fl("0.4049787836181877320740341019700281322002410888671875p52x11")], sort_float),
            "0.6786610334838865110640426792087964713573455810546875p52x11",
            "d1-mul",
        );
        expect_fl(
            eval_f(&mut table, "FLOAT.div", &[fl("1.0p52x11"), fl("3.0p52x11")], sort_float),
            "0.33333333333333337034076748750521801412105560302734375p52x11",
            "F8-div-1-3-p52x11",
        );
        expect_fl(
            eval_f(&mut table, "FLOAT.rem", &[fl("100000000000000000000.0p53x11"), fl("3.0p53x11")], sort_float),
            "1.0p53x11",
            "F3-rem-1e20-3",
        );
        expect_fl(
            eval_f(&mut table, "FLOAT.root", &[fl("1048576.0p53x11"), iv(5)], sort_float),
            "16.0p53x11",
            "F1-root-exact-2p20-5",
        );

        // 30-39: Transcendentals (including F5 probes)
        expect_fl(
            eval_f(&mut table, "FLOAT.sin", &[fl("-0.81887593747890508044662283282377757132053375244140625p53x11")], sort_float),
            "-0.73037850869079756765955835362547077238559722900390625p53x11",
            "F5-sin",
        );
        expect_fl(
            eval_f(&mut table, "FLOAT.cos", &[fl("25.0644340135053624862848664633929729461669921875p53x11")], sort_float),
            "0.99766796913367083998736006833496503531932830810546875p53x11",
            "F5-cos",
        );
        expect_fl(
            eval_f(&mut table, "FLOAT.tan", &[fl("-29465.11537882519769482314586639404296875p53x11")], sort_float),
            "-0.11842987802191183577260602532987832091748714447021484375p53x11",
            "F5-tan",
        );
        expect_fl(
            eval_f(&mut table, "FLOAT.asin", &[fl("-0.144210987478472107969906801372417248785495758056640625p53x11")], sort_float),
            "-0.1447155788663882780564762242647702805697917938232421875p53x11",
            "F5-asin",
        );
        expect_fl(
            eval_f(&mut table, "FLOAT.acos", &[fl("0.97433646640974647112898310297168791294097900390625p53x11")], sort_float),
            "0.227042113081976026922603750790585763752460479736328125p53x11",
            "F5-acos",
        );
        expect_fl(
            eval_f(&mut table, "FLOAT.atan", &[fl("0.07147401982371544282290898308929172344505786895751953125p53x11")], sort_float),
            "0.07135268233184487163267561982138431631028652191162109375p53x11",
            "F5-atan",
        );
        expect_fl(
            eval_f(&mut table, "FLOAT.atan2", &[fl("-360.350886698744261593674309551715850830078125p53x11"), fl("4525.134368452409034944139420986175537109375p53x11")], sort_float),
            "-0.07946549814211882611925119590523536317050457000732421875p53x11",
            "t7-atan2-1-bad",
        );
        assert!(matches!(
            eval_f(&mut table, "FLOAT.atan2", &[fl("0.0p53x11"), fl("0.0p53x11")], sort_float),
            HookEval::Symbolic
        ));
        expect_fl(
            eval_f(&mut table, "FLOAT.exp", &[fl("-0.00236702941559716224795284489346158807165920734405517578125p53x11")], sort_float),
            "0.99763576978949408680108490443672053515911102294921875p53x11",
            "F5-exp",
        );
        expect_fl(
            eval_f(&mut table, "FLOAT.log", &[fl("1.0p53x11")], sort_float),
            "0.0p53x11",
            "log(1)",
        );
        expect_fl(
            eval_f(&mut table, "FLOAT.pow", &[fl("16.0p53x11"), fl("0.75p53x11")], sort_float),
            "8.0p53x11",
            "j-pow-16-075",
        );

        // HostRefused outside host box:
        assert!(matches!(
            eval_f(&mut table, "FLOAT.maxValue", &[iv(20_000), iv(11)], sort_float),
            HookEval::HostRefused(_)
        ));
        assert!(matches!(
            eval_f(&mut table, "FLOAT.sin", &[fl("1.0p2048x15")], sort_float),
            HookEval::HostRefused(_)
        ));
    }

    #[test]
    fn float_integral_rounding_preserves_signed_zero_at_half_and_min_subnormal() {
        let _tls = crate::native::tls::ExecutionTls::swap(
            crate::native::tls::ExecutionTlsState::new(crate::ReadingPolicy::permissive()),
        );
        let mut table = SymbolTable::new(DefinitionEpoch::new(6));
        let sort_float = table.intern_sort("SortFloat").id();
        let sort_int = table.intern_sort("SortInt").id();
        let sort_bool = table.intern_sort("SortBool").id();

        let eval_h = |t: &mut SymbolTable,
                      hook: &str,
                      args: &[Term],
                      res: crate::native::SortId|
         -> HookEval {
            let arg_sorts: Vec<crate::native::SortId> = args.iter().map(Term::sort).collect();
            let hook_id = lookup_hook(hook).expect(hook).id;
            let sym = t.intern_symbol(
                hook,
                &arg_sorts,
                res,
                SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
                Some(hook_id),
            );
            eval_pure_hook(hook_id, &sym, args, t)
        };

        let check_fl_and_sign = |t: &mut SymbolTable,
                                 hook: &str,
                                 arg: Term,
                                 expected_lit: &str,
                                 expected_neg: bool,
                                 label: &str| {
            let HookEval::Result(out) = eval_h(t, hook, &[arg], sort_float) else {
                panic!("{label}: expected concrete HookEval::Result for {hook}");
            };
            match out.kind() {
                TermKind::DomainValue { value, .. } => {
                    assert_eq!(value.as_ref(), expected_lit, "{label}: literal mismatch");
                }
                other => panic!("{label}: expected DomainValue, got {other:?}"),
            }
            let HookEval::Result(sign_term) = eval_h(t, "FLOAT.sign", &[out], sort_bool) else {
                panic!("{label}: expected concrete FLOAT.sign");
            };
            assert_eq!(
                sign_term,
                Term::bool_literal(sort_bool, expected_neg),
                "{label}: sign bit mismatch"
            );
        };

        for (p, e) in [(53_i64, 11_i64), (24, 8), (52, 11), (64, 15)] {
            let suf = format!("p{p}x{e}");
            let pos_half = Term::domain_value(sort_float, format!("0.5{suf}"));
            let neg_half = Term::domain_value(sort_float, format!("-0.5{suf}"));
            let pos_zero = Term::domain_value(sort_float, format!("0.0{suf}"));
            let neg_zero = Term::domain_value(sort_float, format!("-0.0{suf}"));
            let HookEval::Result(pos_min) = eval_h(
                &mut table,
                "FLOAT.minValue",
                &[
                    Term::int_literal(sort_int, p),
                    Term::int_literal(sort_int, e),
                ],
                sort_float,
            ) else {
                panic!("minValue({p}, {e}) must evaluate");
            };
            let HookEval::Result(neg_min) =
                eval_h(&mut table, "FLOAT.neg", std::slice::from_ref(&pos_min), sort_float)
            else {
                panic!("neg(minValue({p}, {e})) must evaluate");
            };

            let plus_zero = format!("0.0{suf}");
            let minus_zero = format!("-0.0{suf}");
            let plus_one = format!("1.0{suf}");
            let minus_one = format!("-1.0{suf}");

            // FLOAT.floor
            check_fl_and_sign(&mut table, "FLOAT.floor", pos_half.clone(), &plus_zero, false, &format!("floor(+0.5) {suf}"));
            check_fl_and_sign(&mut table, "FLOAT.floor", neg_half.clone(), &minus_one, true, &format!("floor(-0.5) {suf}"));
            check_fl_and_sign(&mut table, "FLOAT.floor", pos_min.clone(), &plus_zero, false, &format!("floor(+min_sub) {suf}"));
            check_fl_and_sign(&mut table, "FLOAT.floor", neg_min.clone(), &minus_one, true, &format!("floor(-min_sub) {suf}"));
            check_fl_and_sign(&mut table, "FLOAT.floor", pos_zero.clone(), &plus_zero, false, &format!("floor(+0.0) {suf}"));
            check_fl_and_sign(&mut table, "FLOAT.floor", neg_zero.clone(), &minus_zero, true, &format!("floor(-0.0) {suf}"));

            // FLOAT.ceil
            check_fl_and_sign(&mut table, "FLOAT.ceil", pos_half.clone(), &plus_one, false, &format!("ceil(+0.5) {suf}"));
            check_fl_and_sign(&mut table, "FLOAT.ceil", neg_half.clone(), &minus_zero, true, &format!("ceil(-0.5) {suf}"));
            check_fl_and_sign(&mut table, "FLOAT.ceil", pos_min.clone(), &plus_one, false, &format!("ceil(+min_sub) {suf}"));
            check_fl_and_sign(&mut table, "FLOAT.ceil", neg_min.clone(), &minus_zero, true, &format!("ceil(-min_sub) {suf}"));
            check_fl_and_sign(&mut table, "FLOAT.ceil", pos_zero.clone(), &plus_zero, false, &format!("ceil(+0.0) {suf}"));
            check_fl_and_sign(&mut table, "FLOAT.ceil", neg_zero.clone(), &minus_zero, true, &format!("ceil(-0.0) {suf}"));

            // FLOAT.trunc
            check_fl_and_sign(&mut table, "FLOAT.trunc", pos_half, &plus_zero, false, &format!("trunc(+0.5) {suf}"));
            check_fl_and_sign(&mut table, "FLOAT.trunc", neg_half, &minus_zero, true, &format!("trunc(-0.5) {suf}"));
            check_fl_and_sign(&mut table, "FLOAT.trunc", pos_min, &plus_zero, false, &format!("trunc(+min_sub) {suf}"));
            check_fl_and_sign(&mut table, "FLOAT.trunc", neg_min, &minus_zero, true, &format!("trunc(-min_sub) {suf}"));
            check_fl_and_sign(&mut table, "FLOAT.trunc", pos_zero, &plus_zero, false, &format!("trunc(+0.0) {suf}"));
            check_fl_and_sign(&mut table, "FLOAT.trunc", neg_zero, &minus_zero, true, &format!("trunc(-0.0) {suf}"));
        }
    }

    #[test]
    fn map_values_hook_evaluates_empty_singleton_and_equal_values_and_holds_distinct() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(7));
        let sort_map = table.intern_sort("SortMap").id();
        let sort_list = table.intern_sort("SortList").id();
        let sort_string = table.intern_sort("SortString").id();
        let hook_id = lookup_hook("MAP.values").expect("MAP.values hook registered").id;
        let sym = table.intern_symbol(
            "Lblvalues",
            &[sort_map],
            sort_list,
            SymbolFlags::FUNCTION,
            Some(hook_id),
        );

        // Empty map -> empty BuiltinList
        let empty = Term::builtin_map(sort_map, []);
        let HookEval::Result(empty_res) = eval_pure_hook(hook_id, &sym, &[empty], &table) else {
            panic!("MAP.values(.Map) must evaluate to an empty BuiltinList");
        };
        assert_eq!(empty_res, Term::builtin_list(sort_list, []));

        // Singleton map -> 1-element BuiltinList
        let k1 = Term::string_literal(sort_string, "a");
        let k2 = Term::string_literal(sort_string, "b");
        let v_json = Term::string_literal(sort_string, "JSON.json2string");
        let v_int = Term::string_literal(sort_string, "INT.add");
        let single = Term::builtin_map(sort_map, [(k1.clone(), v_json.clone())]);
        let HookEval::Result(single_res) = eval_pure_hook(hook_id, &sym, &[single], &table) else {
            panic!("MAP.values(singleton) must evaluate");
        };
        assert_eq!(single_res, Term::builtin_list(sort_list, [v_json.clone()]));

        // Two entries with identical values -> 2-element BuiltinList
        let same_vals = Term::builtin_map(
            sort_map,
            [(k1.clone(), v_json.clone()), (k2.clone(), v_json.clone())],
        );
        let HookEval::Result(same_res) = eval_pure_hook(hook_id, &sym, &[same_vals], &table) else {
            panic!("MAP.values with identical values must evaluate");
        };
        assert_eq!(
            same_res,
            Term::builtin_list(sort_list, [v_json.clone(), v_json.clone()])
        );

        // Two entries with distinct values -> Symbolic because map iteration order is unspecified.
        let diff_vals = Term::builtin_map(sort_map, [(k1, v_json), (k2, v_int)]);
        assert!(matches!(
            eval_pure_hook(hook_id, &sym, &[diff_vals], &table),
            HookEval::Symbolic
        ));
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "covers duplicate-key bottom collapse across 5 MAP.* hooks plus symbolic lookup guard"
    )]
    fn raw_map_duplicate_keys_collapse_to_bottom_and_symbolic_lookup_emits_apartness_guard() {
        use crate::native::Predicate;

        let mut table = SymbolTable::new(DefinitionEpoch::new(11));
        let sort_int = table.intern_sort("SortInt").id();
        let sort_bool = table.intern_sort("SortBool").id();
        let sort_map = table.intern_sort("SortMap").id();

        let update_hook_id = lookup_hook("MAP.update").expect("MAP.update").id;
        let update_sym = table.intern_symbol(
            "LblMapUpdate",
            &[sort_map, sort_int, sort_int],
            sort_map,
            SymbolFlags::FUNCTION,
            Some(update_hook_id),
        );
        let lookup_hook_id = lookup_hook("MAP.lookup").expect("MAP.lookup").id;
        let lookup_sym = table.intern_symbol(
            "LblMapLookup",
            &[sort_map, sort_int],
            sort_int,
            SymbolFlags::FUNCTION,
            Some(lookup_hook_id),
        );
        let lookup_def_hook_id = lookup_hook("MAP.lookupOrDefault")
            .expect("MAP.lookupOrDefault")
            .id;
        let lookup_def_sym = table.intern_symbol(
            "LblMapLookupOrDefault",
            &[sort_map, sort_int, sort_int],
            sort_int,
            SymbolFlags::FUNCTION,
            Some(lookup_def_hook_id),
        );
        let in_keys_hook_id = lookup_hook("MAP.in_keys").expect("MAP.in_keys").id;
        let in_keys_sym = table.intern_symbol(
            "LblMapInKeys",
            &[sort_int, sort_map],
            sort_bool,
            SymbolFlags::FUNCTION,
            Some(in_keys_hook_id),
        );
        let size_hook_id = lookup_hook("MAP.size").expect("MAP.size").id;
        let size_sym = table.intern_symbol(
            "LblMapSize",
            &[sort_map],
            sort_int,
            SymbolFlags::FUNCTION,
            Some(size_hook_id),
        );

        let k2 = Term::int_literal(sort_int, 2);
        let k3 = Term::int_literal(sort_int, 3);
        let vb = Term::int_literal(sort_int, 10);
        let vc = Term::int_literal(sort_int, 20);
        let vx = Term::element_variable(0, sort_int);

        // Simulate `{X |-> b, 2 |-> c}` after substituting `X := 2`: raw map with duplicate key 2.
        let dup_map = Term::builtin_map(
            sort_map,
            [(k2.clone(), vb.clone()), (k2.clone(), vc.clone())],
        );
        let HookEval::Result(upd_res) = eval_pure_hook(
            update_hook_id,
            &update_sym,
            &[dup_map.clone(), k3.clone(), vb.clone()],
            &table,
        ) else {
            panic!("MAP.update on duplicate-key raw map must collapse to bottom");
        };
        assert!(matches!(upd_res.kind(), TermKind::Bottom { .. }));

        let HookEval::Result(lkp_res) = eval_pure_hook(
            lookup_hook_id,
            &lookup_sym,
            &[dup_map.clone(), k2.clone()],
            &table,
        ) else {
            panic!("MAP.lookup on duplicate-key raw map must collapse to bottom");
        };
        assert!(matches!(lkp_res.kind(), TermKind::Bottom { .. }));

        let HookEval::Result(lkp_def_res) = eval_pure_hook(
            lookup_def_hook_id,
            &lookup_def_sym,
            &[dup_map.clone(), k3.clone(), vb.clone()],
            &table,
        ) else {
            panic!("MAP.lookupOrDefault on duplicate-key raw map must collapse to bottom");
        };
        assert!(matches!(lkp_def_res.kind(), TermKind::Bottom { .. }));

        let HookEval::Result(in_keys_res) = eval_pure_hook(
            in_keys_hook_id,
            &in_keys_sym,
            &[k3, dup_map.clone()],
            &table,
        ) else {
            panic!("MAP.in_keys on duplicate-key raw map must collapse to bottom");
        };
        assert!(matches!(in_keys_res.kind(), TermKind::Bottom { .. }));

        let HookEval::Result(size_res) =
            eval_pure_hook(size_hook_id, &size_sym, &[dup_map], &table)
        else {
            panic!("MAP.size on duplicate-key raw map must collapse to bottom");
        };
        assert!(matches!(size_res.kind(), TermKind::Bottom { .. }));

        // Symbolic key apartness guard: `MAP.lookup({X |-> 10, 2 |-> 20}, 2)` must emit `X != 2`.
        let sym_map = Term::builtin_map(
            sort_map,
            [(vx.clone(), vb), (k2.clone(), vc.clone())],
        );
        let HookEval::ResultWithGuard(term, guard) =
            eval_pure_hook(lookup_hook_id, &lookup_sym, &[sym_map, k2.clone()], &table)
        else {
            panic!("MAP.lookup on symbolic-key raw map must emit apartness guard");
        };
        assert_eq!(term, vc);
        assert_eq!(guard, Predicate::not(Predicate::equals(vx, k2)));
    }

    #[test]
    fn canonical_domain_value_normalizes_floats_and_tracks_held_invalid_dv_flag() {
        use crate::native::definedness::contains_held_invalid_domain_value;

        let mut table = SymbolTable::new(DefinitionEpoch::new(12));
        let sort_float = table.intern_sort("SortFloat").id();
        table.register_sort_hook(
            sort_float,
            lookup_hook("FLOAT.Float").expect("FLOAT.Float").id,
        );
        let sort_int = table.intern_sort("SortInt").id();
        table.register_sort_hook(sort_int, lookup_hook("INT.Int").expect("INT.Int").id);

        let f1 = Term::canonical_domain_value(sort_float, "1.50", &table);
        let f2 = Term::canonical_domain_value(sort_float, "1.5p53x11", &table);
        assert_eq!(f1, f2);
        assert!(f1.is_ceil_free());
        assert!(!f1.may_contain_held_invalid_dv());

        let invalid_int = Term::canonical_domain_value(sort_int, "not_an_int", &table);
        assert!(!invalid_int.is_ceil_free());
        assert!(invalid_int.may_contain_held_invalid_dv());
        assert!(contains_held_invalid_domain_value(&invalid_int, &table));

        let valid_int = Term::canonical_domain_value(sort_int, "42", &table);
        assert!(valid_int.is_ceil_free());
        assert!(!valid_int.may_contain_held_invalid_dv());
        assert!(!contains_held_invalid_domain_value(&valid_int, &table));
    }

    fn eval_named_hook(
        table: &mut SymbolTable,
        name: &str,
        result_sort: crate::native::symbol::SortId,
        args: &[Term],
    ) -> HookEval {
        let hook_id = lookup_hook(name).expect(name).id;
        let arg_sorts: Vec<_> = args.iter().map(Term::sort).collect();
        let symbol = table.intern_symbol(
            &format!("Lbl{name}"),
            &arg_sorts,
            result_sort,
            SymbolFlags::FUNCTION,
            Some(hook_id),
        );
        eval_pure_hook(hook_id, &symbol, args, table)
    }

    #[test]
    fn raw_duplicates_propagate_bottom_through_every_set_and_map_hook() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(21));
        let s_int = table.intern_sort("SortInt").id();
        let s_bool = table.intern_sort("SortBool").id();
        let s_set = table.intern_sort("SortSet").id();
        let s_map = table.intern_sort("SortMap").id();
        let s_list = table.intern_sort("SortList").id();

        let one = Term::int_literal(s_int, 1);
        let two = Term::int_literal(s_int, 2);
        let ten = Term::int_literal(s_int, 10);
        let twenty = Term::int_literal(s_int, 20);
        let dup_set = Term::builtin_set(s_set, [one.clone(), one.clone()]);
        let ok_set = Term::builtin_set(s_set, [two.clone()]);
        let empty_set = Term::builtin_set(s_set, Vec::<Term>::new());
        let dup_map = Term::builtin_map(s_map, [(one.clone(), ten.clone()), (one.clone(), twenty)]);
        let ok_map = Term::builtin_map(s_map, [(two, ten)]);

        let cases: Vec<(&str, crate::native::symbol::SortId, Vec<Term>)> = vec![
            ("SET.size", s_int, vec![dup_set.clone()]),
            ("SET.difference", s_set, vec![dup_set.clone(), ok_set.clone()]),
            ("SET.difference", s_set, vec![ok_set.clone(), dup_set.clone()]),
            ("SET.intersection", s_set, vec![dup_set.clone(), ok_set.clone()]),
            ("SET.inclusion", s_bool, vec![dup_set.clone(), ok_set.clone()]),
            ("SET.union", s_set, vec![dup_set.clone(), empty_set]),
            ("SET.concat", s_set, vec![dup_set.clone(), ok_set.clone()]),
            ("SET.in", s_bool, vec![one.clone(), dup_set.clone()]),
            ("MAP.size", s_int, vec![dup_map.clone()]),
            ("MAP.keys", s_set, vec![dup_map.clone()]),
            ("MAP.values", s_list, vec![dup_map.clone()]),
            ("MAP.updateAll", s_map, vec![dup_map.clone(), ok_map.clone()]),
            ("MAP.updateAll", s_map, vec![ok_map.clone(), dup_map.clone()]),
            ("MAP.difference", s_map, vec![dup_map.clone(), ok_map.clone()]),
            ("MAP.inclusion", s_bool, vec![dup_map.clone(), ok_map.clone()]),
            ("MAP.removeAll", s_map, vec![dup_map.clone(), ok_set]),
            ("MAP.removeAll", s_map, vec![ok_map, dup_set]),
            ("MAP.lookup", s_int, vec![dup_map, one]),
        ];
        for (name, result_sort, args) in cases {
            match eval_named_hook(&mut table, name, result_sort, &args) {
                HookEval::Result(t) if matches!(t.kind(), TermKind::Bottom { .. }) => {}
                other => panic!("{name}({args:?}) must be bottom, got {other:?}"),
            }
        }
    }

    #[test]
    fn aliasing_keys_are_not_counted() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(22));
        let s_int = table.intern_sort("SortInt").id();
        let s_set = table.intern_sort("SortSet").id();
        let s_map = table.intern_sort("SortMap").id();
        let s_list = table.intern_sort("SortList").id();
        let x = Term::element_variable(1, s_int);
        let y = Term::element_variable(2, s_int);
        let one = Term::int_literal(s_int, 1);
        let two = Term::int_literal(s_int, 2);

        let sym_set = Term::builtin_set(s_set, [x.clone(), y.clone()]);
        assert!(matches!(
            eval_named_hook(&mut table, "SET.size", s_int, &[sym_set]),
            HookEval::Symbolic
        ));
        let sym_map = Term::builtin_map(s_map, [(x.clone(), one.clone()), (y.clone(), two)]);
        assert!(matches!(
            eval_named_hook(&mut table, "MAP.size", s_int, &[sym_map]),
            HookEval::Symbolic
        ));
        let same_val_map = Term::builtin_map(s_map, [(x.clone(), one.clone()), (y, one.clone())]);
        assert!(matches!(
            eval_named_hook(&mut table, "MAP.values", s_list, &[same_val_map]),
            HookEval::Symbolic
        ));
        let mixed_set = Term::builtin_set(s_set, [x.clone(), one]);
        assert!(matches!(
            eval_named_hook(&mut table, "SET.size", s_int, &[mixed_set]),
            HookEval::Symbolic
        ));

        let structural_dup = Term::builtin_set(s_set, [x.clone(), x]);
        match eval_named_hook(&mut table, "SET.size", s_int, &[structural_dup]) {
            HookEval::Result(t) if matches!(t.kind(), TermKind::Bottom { .. }) => {}
            other => panic!("ceil-free structural duplicate must be bottom, got {other:?}"),
        }
    }

    #[test]
    fn distinct_symbolic_keys_still_evaluate_non_cardinality_hooks() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(23));
        let s_int = table.intern_sort("SortInt").id();
        let s_bool = table.intern_sort("SortBool").id();
        let s_set = table.intern_sort("SortSet").id();
        let x = Term::element_variable(1, s_int);
        let y = Term::element_variable(2, s_int);
        let sym_set = Term::builtin_set(s_set, [x.clone(), y]);
        match eval_named_hook(&mut table, "SET.in", s_bool, &[x, sym_set]) {
            HookEval::ResultWithGuard(t, guard) => {
                assert_eq!(t, Term::bool_literal(s_bool, true));
                assert!(
                    !matches!(
                        guard.kind(),
                        crate::native::predicate::PredicateKind::True
                    ),
                    "SET.in(X, {{X, Y}}) must retain the X != Y definedness guard under t30"
                );
            }
            other => panic!("SET.in(X, {{X, Y}}) parity changed: {other:?}"),
        }
    }

    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "strictly increasing")]
    fn from_sorted_validated_rejects_duplicates() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(24));
        let s_int = table.intern_sort("SortInt").id();
        let one = Term::int_literal(s_int, 1);
        let _ = crate::native::PersistentSet::from_sorted_validated(&[one.clone(), one]);
    }

    #[test]
    fn float_dv_structural_eq_coincides_with_semantic_eq() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(12));
        let sort_float = table.intern_sort("SortFloat").id();
        table.register_sort_hook(
            sort_float,
            lookup_hook("FLOAT.Float").expect("FLOAT.Float").id,
        );
        let in_range_and_special = [
            "1.50",
            "1.5p53x11",
            "1.5",
            "15e-1",
            "2.5p2x18",
            "15e-1p1x8",
            "Infinityp53x11",
            "Infinity",
            "-Infinity",
            "NaN",
            "NaNp53x11",
            "0.0",
            "-0.0",
            "0.1f",
            "0.1",
        ];
        for a in in_range_and_special {
            for b in in_range_and_special {
                let la = kayo_hooks::FloatLiteral::parse(a).expect("valid float literal");
                let lb = kayo_hooks::FloatLiteral::parse(b).expect("valid float literal");
                let ta = Term::canonical_domain_value(sort_float, a, &table);
                let tb = Term::canonical_domain_value(sort_float, b, &table);
                assert_eq!(ta == tb, la.semantic_eq(&lb), "{a} vs {b}");
            }
        }
        // KDFLOATCANON: out-of-range rationals canonicalize by exact rational + format
        // without collapsing to InfinitypNxM (required when out-of-range-literal is open).
        assert_eq!(
            Term::canonical_domain_value(sort_float, "1.0e400", &table),
            Term::canonical_domain_value(sort_float, "10.0e399p53x11", &table),
        );
        assert_ne!(
            Term::canonical_domain_value(sort_float, "1.0e400", &table),
            Term::canonical_domain_value(sort_float, "Infinityp53x11", &table),
        );
    }

    #[test]
    fn persistent_map_1000_and_set_512_builds_are_fast_and_shape_independent() {
        use crate::native::{PersistentMap, PersistentSet};

        let mut table = SymbolTable::new(DefinitionEpoch::new(13));
        let sort_int = table.intern_sort("SortInt").id();
        let sort_map = table.intern_sort("SortMap").id();
        let sort_set = table.intern_sort("SortSet").id();

        let map_upd_hook = lookup_hook("MAP.update").expect("MAP.update").id;
        let map_upd_sym = table.intern_symbol(
            "LblMapUpdate",
            &[sort_map, sort_int, sort_int],
            sort_map,
            SymbolFlags::FUNCTION,
            Some(map_upd_hook),
        );
        let set_concat_hook = lookup_hook("SET.concat").expect("SET.concat").id;
        let set_concat_sym = table.intern_symbol(
            "LblSetConcat",
            &[sort_set, sort_set],
            sort_set,
            SymbolFlags::FUNCTION,
            Some(set_concat_hook),
        );

        // Build 1000-entry map forward and backward; hashes and equality must match.
        let mut fwd = Term::builtin_map_persistent(sort_map, PersistentMap::empty());
        for i in 0..1000_i64 {
            let k = Term::int_literal(sort_int, i);
            let v = Term::int_literal(sort_int, i * 3 + 1);
            let HookEval::Result(next) =
                eval_pure_hook(map_upd_hook, &map_upd_sym, &[fwd, k, v], &table)
            else {
                panic!("MAP.update failed at {i}");
            };
            fwd = next;
        }
        let mut rev = Term::builtin_map_persistent(sort_map, PersistentMap::empty());
        for i in (0..1000_i64).rev() {
            let k = Term::int_literal(sort_int, i);
            let v = Term::int_literal(sort_int, i * 3 + 1);
            let HookEval::Result(next) =
                eval_pure_hook(map_upd_hook, &map_upd_sym, &[rev, k, v], &table)
            else {
                panic!("MAP.update reverse failed at {i}");
            };
            rev = next;
        }
        assert_eq!(fwd.cached_hash(), rev.cached_hash());
        assert_eq!(fwd, rev);

        // Build 512-element set forward and backward; hashes and equality must match.
        let mut s_fwd = Term::builtin_set_persistent(sort_set, PersistentSet::empty());
        for i in 0..512_i64 {
            let elem = Term::builtin_set_persistent(
                sort_set,
                PersistentSet::from_sorted_validated(&[Term::int_literal(sort_int, i)]),
            );
            let HookEval::Result(next) =
                eval_pure_hook(set_concat_hook, &set_concat_sym, &[s_fwd, elem], &table)
            else {
                panic!("SET.concat failed at {i}");
            };
            s_fwd = next;
        }
        let mut s_rev = Term::builtin_set_persistent(sort_set, PersistentSet::empty());
        for i in (0..512_i64).rev() {
            let elem = Term::builtin_set_persistent(
                sort_set,
                PersistentSet::from_sorted_validated(&[Term::int_literal(sort_int, i)]),
            );
            let HookEval::Result(next) =
                eval_pure_hook(set_concat_hook, &set_concat_sym, &[s_rev, elem], &table)
            else {
                panic!("SET.concat reverse failed at {i}");
            };
            s_rev = next;
        }
        assert_eq!(s_fwd.cached_hash(), s_rev.cached_hash());
        assert_eq!(s_fwd, s_rev);
    }

    #[test]
    fn strict_hooks_keep_definedness_of_dropped_arguments() {
        use crate::native::predicate::Predicate;

        let mut table = SymbolTable::new(DefinitionEpoch::new(31));
        let s_int = table.intern_sort("SortInt").id();
        let s_bool = table.intern_sort("SortBool").id();
        let partial_bool =
            table.intern_symbol("LblpartialBool", &[s_int], s_bool, SymbolFlags::FUNCTION, None);
        let undefined = Term::application(partial_bool, [Term::element_variable(0, s_int)]);
        assert!(!undefined.is_ceil_free());
        let t = Term::bool_literal(s_bool, true);
        let f = Term::bool_literal(s_bool, false);

        match eval_named_hook(&mut table, "BOOL.and", s_bool, &[t.clone(), f.clone()]) {
            HookEval::Result(r) => assert_eq!(r, f),
            other => panic!("ceil-free arguments must keep the bare result, got {other:?}"),
        }

        for (hook, args, expected) in [
            ("BOOL.and", [f.clone(), undefined.clone()], f.clone()),
            ("BOOL.or", [t.clone(), undefined.clone()], t.clone()),
            ("BOOL.implies", [f.clone(), undefined.clone()], t.clone()),
        ] {
            match eval_named_hook(&mut table, hook, s_bool, &args) {
                HookEval::ResultWithGuard(r, guard) => {
                    assert_eq!(r, expected, "{hook} result");
                    assert_eq!(
                        guard,
                        Predicate::ceil(undefined.clone()),
                        "{hook} must carry exactly one `\\ceil` of the dropped argument"
                    );
                }
                other => panic!("{hook} dropped a possibly-undefined argument: {other:?}"),
            }
        }

        // K's explicit short-circuiting boolean hooks (`BOOL.andThen`, `BOOL.orElse`) do NOT
        // force definedness of their unevaluated RHS (e.g. `K in_keys(M) andThenBool isSet(M[K])`
        // in `kore.k`), whereas `KEQUAL.ite` preserves its untaken-branch guard when invoked
        // directly through `eval_pure_hook` (short-circuiting is performed in `simplify.rs`).
        for (hook, args, expected) in [
            ("BOOL.andThen", vec![f.clone(), undefined.clone()], f.clone()),
            ("BOOL.orElse", vec![t.clone(), undefined.clone()], t.clone()),
        ] {
            match eval_named_hook(&mut table, hook, s_bool, &args) {
                HookEval::Result(r) => assert_eq!(r, expected, "{hook} short-circuit result"),
                other => panic!(
                    "{hook} must short-circuit without forcing the untaken branch, got {other:?}"
                ),
            }
        }
        match eval_named_hook(
            &mut table,
            "KEQUAL.ite",
            s_bool,
            &[t.clone(), f.clone(), undefined.clone()],
        ) {
            HookEval::ResultWithGuard(r, guard) => {
                assert_eq!(r, f);
                assert_eq!(guard, Predicate::ceil(undefined.clone()));
            }
            other => panic!("direct KEQUAL.ite evaluation keeps untaken guard, got {other:?}"),
        }

        let kept = eval_named_hook(&mut table, "BOOL.and", s_bool, &[t, undefined.clone()]);
        assert!(
            matches!(&kept, HookEval::Result(r) if *r == undefined),
            "a result that contains the argument needs no extra guard: {kept:?}"
        );
    }

    #[test]
    fn string_replace_hooks_check_result_length_before_allocating() {
        use kayo_hooks::SmallInt;
        use kayo_hooks::bytes_string::{
            string_replace, string_replace_all, string_replace_first,
        };

        use super::{eval_pure_hook_with_budget, replaced_string_len};
        use crate::native::simplify::PollTracker;
        use crate::request::ExecutionBudget;

        for (hay, needle, rep) in [
            ("abcabc", "b", "XYZ"),
            ("aaaa", "aa", ""),
            ("héllo", "", "-"),
            ("", "", "ab"),
            ("ééé", "é", "e"),
            ("abc", "zz", "Q"),
        ] {
            assert_eq!(
                replaced_string_len(hay, needle, rep, None),
                Some(string_replace_all(hay, needle, rep).len()),
                "replaceAll({hay:?}, {needle:?}, {rep:?})"
            );
            assert_eq!(
                replaced_string_len(hay, needle, rep, Some(1)),
                Some(string_replace_first(hay, needle, rep).len()),
                "replaceFirst({hay:?}, {needle:?}, {rep:?})"
            );
            for count in [1_usize, 2, 5] {
                let expected = string_replace(hay, needle, rep, &SmallInt::from(count))
                    .expect("non-negative count")
                    .len();
                assert_eq!(
                    replaced_string_len(hay, needle, rep, Some(count)),
                    Some(expected),
                    "replace({hay:?}, {needle:?}, {rep:?}, {count})"
                );
            }
        }

        let mut table = SymbolTable::new(DefinitionEpoch::new(32));
        let s_str = table.intern_sort("SortString").id();
        let hook_id = lookup_hook("STRING.replaceAll").expect("STRING.replaceAll").id;
        let symbol = table.intern_symbol(
            "LblreplaceAll",
            &[s_str, s_str, s_str],
            s_str,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(hook_id),
        );
        let s = |text: String| Term::string_literal(s_str, text);

        let hostile = [s("a".repeat(100_000)), s("a".to_owned()), s("x".repeat(1_000))];
        let refused = eval_pure_hook_with_budget(hook_id, &symbol, &hostile, &table, None);
        assert!(
            matches!(refused, HookEval::HostRefused(_)),
            "a 100 MB replaceAll result must be refused up front: {refused:?}"
        );

        let mut tracker = PollTracker::new(ExecutionBudget {
            max_memory_bytes: Some(1_024),
            ..ExecutionBudget::unbounded()
        });
        let growing = [s("a".repeat(1_000)), s("a".to_owned()), s("b".repeat(100))];
        let limited =
            eval_pure_hook_with_budget(hook_id, &symbol, &growing, &table, Some(&mut tracker));
        assert!(
            matches!(limited, HookEval::MemoryLimit(_)),
            "a result above the memory budget must stop before allocation: {limited:?}"
        );
        assert_eq!(tracker.allocated_bytes(), 0);
    }

    #[test]
    fn json_scanner_is_linear_and_keeps_rfc8259_string_rules() {
        use crate::native::hooks_extra::is_valid_rfc8259_json;

        assert!(is_valid_rfc8259_json(r#"["é", "\u00e9", "\ud83d\ude00", "\ud83d", "\/"]"#));
        assert!(is_valid_rfc8259_json(r#"{"k\n": "😀"}"#));
        assert!(!is_valid_rfc8259_json(r#""\x""#));
        assert!(!is_valid_rfc8259_json(r#""\u12""#));
        assert!(!is_valid_rfc8259_json("\"unterminated"));
        assert!(!is_valid_rfc8259_json("\"tab\there\""));

        let long = format!("\"{}\"", "é".repeat(2_000_000));
        assert!(is_valid_rfc8259_json(&long));
    }

    #[test]
    fn float_canonicalization_preserves_spelling_beyond_the_precision_box() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(33));
        let sort_float = table.intern_sort("SortFloat").id();
        table.register_sort_hook(
            sort_float,
            lookup_hook("FLOAT.Float").expect("FLOAT.Float").id,
        );
        let raw = "1.50p20000x11";
        let wide = Term::canonical_domain_value(sort_float, raw, &table);
        match wide.kind() {
            TermKind::DomainValue { value, .. } => assert_eq!(value.as_ref(), raw),
            other => panic!("expected a float DV, got {other:?}"),
        }
        assert!(!wide.may_contain_held_invalid_dv());

        let boxed = Term::canonical_domain_value(sort_float, "1.50p53x11", &table);
        match boxed.kind() {
            TermKind::DomainValue { value, .. } => assert_eq!(value.as_ref(), "1.5p53x11"),
            other => panic!("expected a float DV, got {other:?}"),
        }
    }
}
