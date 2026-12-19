#![forbid(unsafe_code)]
//! Pure runtime value domain ([`Val`]), evaluation outcomes ([`EvalOutcome`]), declaration-order
//! total ordering, integer width masking, and the dependency-free [`HookRuntime`] trait.

use crate::lang::core_ir::{CoreProgram, IntWidth, TypeExpr};
use crate::lang::u256::KayoU256;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// Dependency-free external hook runtime interface implemented by WASM/native hook adapters
/// outside `kayo-lang-core`.
pub trait HookRuntime: Send + Sync {
    /// Invokes operation `op` (index `entry_idx`) on hook namespace `effect` with typed arguments.
    ///
    /// # Errors
    /// Returns a canonical refusal code or diagnostic message when the hook traps or rejects inputs.
    fn invoke(
        &self,
        effect: &str,
        op: &str,
        entry_idx: u32,
        param_tys: &[TypeExpr],
        ret_ty: &TypeExpr,
        args: &[Val],
    ) -> Result<Val, String>;
}

/// Mask `n` modulo the fixed bit-width of `w` (`U8..=U64`, signed two's-complement `I64`).
#[must_use]
pub fn mask_width(w: IntWidth, n: i128) -> i128 {
    match w {
        IntWidth::U8 => n.rem_euclid(256),
        IntWidth::U16 => n.rem_euclid(65_536),
        IntWidth::U32 => n.rem_euclid(4_294_967_296),
        IntWidth::U64 => n.rem_euclid(18_446_744_073_709_551_616),
        IntWidth::I64 => {
            let m = 18_446_744_073_709_551_616i128;
            let shifted = (n.wrapping_add(9_223_372_036_854_775_808)).rem_euclid(m);
            shifted - 9_223_372_036_854_775_808
        }
        IntWidth::U256 | IntWidth::Int => n,
    }
}

/// Normative declaration-order total order on [`Val`] given the sealed [`CoreProgram`].
///
/// Structs compare fields in declaration order; enums compare variants by declaration index
/// (then tuple args or struct fields in declaration order); maps and sets compare their
/// elements sorted under this same declaration-order total order.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive declaration-order total order over Val"
)]
pub fn cmp_val_decl_order(a: &Val, b: &Val, program: &CoreProgram) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    let rank = |v: &Val| -> u8 {
        match v {
            Val::Unit => 0,
            Val::Bool(_) => 1,
            Val::Z(_) => 2,
            Val::Int(_, _) => 3,
            Val::U256(_) => 4,
            Val::F32(_) => 19,
            Val::F64(_) => 20,
            Val::Bytes(_) => 5,
            Val::Str(_) => 6,
            Val::Some(_) => 7,
            Val::None => 8,
            Val::Ok(_) => 9,
            Val::Err(_) => 10,
            Val::Tuple(_, _) => 11,
            Val::List(_) => 12,
            Val::Map(_) => 13,
            Val::Set(_) => 14,
            Val::Struct(_, _) => 15,
            Val::Ctor(_, _, _) => 16,
            Val::CtorStruct(_, _, _) => 17,
            Val::Step { .. } => 18,
        }
    };
    let cmp_slice = |xs: &[Val], ys: &[Val]| -> Ordering {
        for (x, y) in xs.iter().zip(ys.iter()) {
            let o = cmp_val_decl_order(x, y, program);
            if o != Ordering::Equal {
                return o;
            }
        }
        xs.len().cmp(&ys.len())
    };
    let cmp_fields = |order: Option<Vec<&str>>,
                      m1: &BTreeMap<String, Val>,
                      m2: &BTreeMap<String, Val>|
     -> Ordering {
        if let Some(names) = order {
            for name in names {
                match (m1.get(name), m2.get(name)) {
                    (Some(v1), Some(v2)) => {
                        let o = cmp_val_decl_order(v1, v2, program);
                        if o != Ordering::Equal {
                            return o;
                        }
                    }
                    (Some(_), None) => return Ordering::Greater,
                    (None, Some(_)) => return Ordering::Less,
                    (None, None) => {}
                }
            }
            return Ordering::Equal;
        }
        for ((k1, v1), (k2, v2)) in m1.iter().zip(m2.iter()) {
            let o = k1.cmp(k2).then_with(|| cmp_val_decl_order(v1, v2, program));
            if o != Ordering::Equal {
                return o;
            }
        }
        m1.len().cmp(&m2.len())
    };
    let variant_rank = |en: &str, vn: &str| -> Option<usize> {
        program
            .enums
            .iter()
            .find(|e| e.name == en)
            .and_then(|e| e.variants.iter().position(|v| v.name == vn))
            .or_else(|| {
                program
                    .machines
                    .iter()
                    .find(|m| m.name == en)
                    .and_then(|m| m.states.iter().position(|s| s.name == vn))
            })
    };
    let variant_field_order = |en: &str, vn: &str| -> Option<Vec<&str>> {
        let kind = program
            .enums
            .iter()
            .find(|e| e.name == en)
            .and_then(|e| e.variants.iter().find(|v| v.name == vn))
            .map(|v| &v.kind)
            .or_else(|| {
                program
                    .machines
                    .iter()
                    .find(|m| m.name == en)
                    .and_then(|m| m.states.iter().find(|s| s.name == vn))
                    .map(|s| &s.kind)
            })?;
        match kind {
            crate::lang::core_ir::VariantKind::Struct(fs) => {
                Some(fs.iter().map(|f| f.name.as_str()).collect())
            }
            _ => None,
        }
    };
    match (a, b) {
        (Val::Unit, Val::Unit) | (Val::None, Val::None) => Ordering::Equal,
        (Val::Bool(x), Val::Bool(y)) => x.cmp(y),
        (Val::Z(x), Val::Z(y)) => x.cmp(y),
        (Val::Int(w1, x), Val::Int(w2, y)) => w1.cmp(w2).then_with(|| x.cmp(y)),
        (Val::U256(x), Val::U256(y)) => x.cmp(y),
        (Val::F32(x), Val::F32(y)) => x.cmp(y),
        (Val::F64(x), Val::F64(y)) => x.cmp(y),
        (Val::Bytes(x), Val::Bytes(y)) => x.cmp(y),
        (Val::Str(x), Val::Str(y)) => x.cmp(y),
        (Val::Some(x), Val::Some(y)) | (Val::Ok(x), Val::Ok(y)) | (Val::Err(x), Val::Err(y)) => {
            cmp_val_decl_order(x, y, program)
        }
        (Val::Tuple(a1, a2), Val::Tuple(b1, b2)) => {
            cmp_val_decl_order(a1, b1, program).then_with(|| cmp_val_decl_order(a2, b2, program))
        }
        (Val::List(xs), Val::List(ys)) => cmp_slice(xs, ys),
        (Val::Map(m1), Val::Map(m2)) => {
            let e1 = ordered_entries(m1, program);
            let e2 = ordered_entries(m2, program);
            for ((k1, v1), (k2, v2)) in e1.iter().zip(e2.iter()) {
                let o = cmp_val_decl_order(k1, k2, program)
                    .then_with(|| cmp_val_decl_order(v1, v2, program));
                if o != Ordering::Equal {
                    return o;
                }
            }
            e1.len().cmp(&e2.len())
        }
        (Val::Set(s1), Val::Set(s2)) => {
            let e1 = ordered_set_elements(s1, program);
            let e2 = ordered_set_elements(s2, program);
            for (x, y) in e1.iter().zip(e2.iter()) {
                let o = cmp_val_decl_order(x, y, program);
                if o != Ordering::Equal {
                    return o;
                }
            }
            e1.len().cmp(&e2.len())
        }
        (Val::Struct(s1, f1), Val::Struct(s2, f2)) => s1.cmp(s2).then_with(|| {
            let order = program
                .structs
                .iter()
                .find(|s| s.name == *s1)
                .map(|s| s.fields.iter().map(|f| f.name.as_str()).collect());
            cmp_fields(order, f1, f2)
        }),
        (Val::Ctor(e1, v1, a1), Val::Ctor(e2, v2, a2)) => e1
            .cmp(e2)
            .then_with(|| variant_rank(e1, v1).cmp(&variant_rank(e2, v2)))
            .then_with(|| v1.cmp(v2))
            .then_with(|| cmp_slice(a1, a2)),
        (Val::CtorStruct(e1, v1, f1), Val::CtorStruct(e2, v2, f2)) => e1
            .cmp(e2)
            .then_with(|| variant_rank(e1, v1).cmp(&variant_rank(e2, v2)))
            .then_with(|| v1.cmp(v2))
            .then_with(|| cmp_fields(variant_field_order(e1, v1), f1, f2)),
        (
            Val::Step {
                machine: m1,
                tapes: t1,
                state: s1,
                event: ev1,
            },
            Val::Step {
                machine: m2,
                tapes: t2,
                state: s2,
                event: ev2,
            },
        ) => m1
            .cmp(m2)
            .then_with(|| {
                let order = program
                    .machines
                    .iter()
                    .find(|m| m.name == *m1)
                    .map(|m| m.tapes.iter().map(|t| t.name.as_str()).collect());
                cmp_fields(order, t1, t2)
            })
            .then_with(|| cmp_val_decl_order(s1, s2, program))
            .then_with(|| cmp_val_decl_order(ev1, ev2, program)),
        _ => rank(a).cmp(&rank(b)),
    }
}

/// Return map entries sorted in declaration-order total order.
#[must_use]
pub fn ordered_entries<'a>(
    m: &'a BTreeMap<Val, Val>,
    program: &CoreProgram,
) -> Vec<(&'a Val, &'a Val)> {
    let mut entries: Vec<(&Val, &Val)> = m.iter().collect();
    entries.sort_by(|(k1, _), (k2, _)| cmp_val_decl_order(k1, k2, program));
    entries
}

/// Return set elements sorted in declaration-order total order.
#[must_use]
pub fn ordered_set_elements<'a>(
    s: &'a BTreeSet<Val>,
    program: &CoreProgram,
) -> Vec<&'a Val> {
    let mut elems: Vec<&Val> = s.iter().collect();
    elems.sort_by(|a, b| cmp_val_decl_order(a, b, program));
    elems
}

/// Runtime value in `kayo-lang` evaluators and CST/unparse bridges.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Val {
    /// `()`
    Unit,
    /// `Bool`
    Bool(bool),
    /// Unbounded mathematical integer.
    Z(kayo_native_rt::KayoInt),
    /// Fixed-width integer up to 64 bits.
    Int(IntWidth, i128),
    /// Exact unsigned 256-bit integer (`U256`).
    U256(KayoU256),
    /// Deterministic IEEE-754 binary32 (`F32`).
    F32(kayo_native_rt::KayoF32),
    /// Deterministic IEEE-754 binary64 (`F64`).
    F64(kayo_native_rt::KayoF64),
    /// Byte vector (`Bytes`), copy-on-write via `Arc` for O(1) tape snapshots.
    Bytes(Arc<Vec<u8>>),
    /// `Str`
    Str(String),
    /// `Option::Some(v)`
    Some(Box<Self>),
    /// `Option::None`
    None,
    /// `Result::Ok(v)`
    Ok(Box<Self>),
    /// `Result::Err(e)`
    Err(Box<Self>),
    /// `(a, b)`
    Tuple(Box<Self>, Box<Self>),
    /// `List<T>` or `Trace<M>`
    List(Vec<Self>),
    /// `Map<K, V>`, copy-on-write via `Arc` for O(1) store snapshots.
    Map(Arc<BTreeMap<Self, Self>>),
    /// `Set<T>`
    Set(BTreeSet<Self>),
    /// `struct S { ... }` or `Tapes { ... }`
    Struct(String, BTreeMap<String, Self>),
    /// `Enum::Variant` or `Enum::Variant(args...)`
    Ctor(String, String, Vec<Self>),
    /// `Enum::Variant { fields... }`
    CtorStruct(String, String, BTreeMap<String, Self>),
    /// Trace step `{ machine, tapes, state, event }`.
    Step {
        /// Machine name.
        machine: String,
        /// Tape values.
        tapes: BTreeMap<String, Self>,
        /// Current machine state value (`Unit` if stateless).
        state: Box<Self>,
        /// Optional emitted event (`Option::Some(...)` or `Option::None`).
        event: Box<Self>,
    },
}

/// Terminal outcome of evaluating a `kayo-lang` test.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvalOutcome {
    /// Finished with a value.
    Finished(Val),
    /// Refused with canonical refusal reason.
    Refused(String),
    /// Exhausted an explicit resource bound (step fuel or host call depth); never a semantic result.
    Incomplete {
        /// Diagnostic reason (e.g. `"fuel-exhausted:200000"`).
        reason: String,
    },
}

/// Internal evaluation control-flow outcome shared by `const_eval` and `core_eval`.
#[doc(hidden)]
pub enum EvalFlow {
    /// Normal value.
    Ok(Val),
    /// Propagated `Option::None` via `?`.
    PropNone,
    /// Propagated `Result::Err(v)` via `?`.
    PropErr(Val),
    /// Semantic runtime refusal.
    Refused(String),
    /// Explicit resource limit reached.
    Incomplete(String),
}

/// Local variable binding environment shared by `const_eval` and `core_eval`.
#[doc(hidden)]
#[derive(Default, Clone)]
pub struct Env {
    /// Local bindings indexed by `VarId::id`.
    pub values: BTreeMap<u32, Val>,
    /// Optional CST provenance node IDs per local binding.
    pub node_ids: BTreeMap<u32, u64>,
    /// Active `#[decreases(...)]` measure for recursive functions.
    pub measure: Option<(String, kayo_native_rt::KayoInt)>,
}

impl Env {
    /// Creates an empty environment.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Merges bindings from `other`.
    pub fn extend(&mut self, other: Self) {
        self.values.extend(other.values);
        self.node_ids.extend(other.node_ids);
    }

    /// Looks up a local binding by variable ID.
    #[must_use]
    pub fn get(&self, id: u32) -> Option<&Val> {
        self.values.get(&id)
    }

    /// Inserts a local binding, clearing any stale CST provenance node ID.
    pub fn insert(&mut self, id: u32, v: Val) {
        self.values.insert(id, v);
        self.node_ids.remove(&id);
    }

    /// Looks up the CST provenance node ID associated with `id`.
    #[must_use]
    pub fn get_node_id(&self, id: u32) -> Option<u64> {
        self.node_ids.get(&id).copied()
    }

    /// Inserts a local binding along with its optional CST provenance node ID.
    pub fn insert_with_node(&mut self, id: u32, v: Val, node_id: Option<u64>) {
        self.values.insert(id, v);
        if let Some(nid) = node_id {
            self.node_ids.insert(id, nid);
        } else {
            self.node_ids.remove(&id);
        }
    }
}
