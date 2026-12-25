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
            Val::Struct(_) => 15,
            Val::Ctor(_) => 16,
            Val::CtorStruct(_) => 17,
            Val::Step(_) => 18,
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
    let cmp_variant = |e1: &str, v1: &str, e2: &str, v2: &str| -> Ordering {
        e1.cmp(e2)
            .then_with(|| variant_rank(program, e1, v1).cmp(&variant_rank(program, e2, v2)))
            .then_with(|| v1.cmp(v2))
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
        (Val::Struct(x), Val::Struct(y)) => x.name.cmp(&y.name).then_with(|| {
            let order = program
                .structs
                .iter()
                .find(|s| s.name == x.name)
                .map(|s| s.fields.iter().map(|f| f.name.as_str()).collect())
                .or_else(|| (x.name == "Span").then(|| vec!["start", "end", "line", "col"]));
            cmp_fields(order, &x.fields, &y.fields)
        }),
        (Val::Ctor(x), Val::Ctor(y)) => {
            cmp_variant(&x.enum_name, &x.variant, &y.enum_name, &y.variant)
                .then_with(|| cmp_slice(&x.args, &y.args))
        }
        (Val::CtorStruct(x), Val::CtorStruct(y)) => {
            cmp_variant(&x.enum_name, &x.variant, &y.enum_name, &y.variant).then_with(|| {
                cmp_fields(
                    variant_field_order(&x.enum_name, &x.variant),
                    &x.fields,
                    &y.fields,
                )
            })
        }
        (Val::Ctor(x), Val::CtorStruct(y)) => {
            cmp_variant(&x.enum_name, &x.variant, &y.enum_name, &y.variant).then(Ordering::Less)
        }
        (Val::CtorStruct(x), Val::Ctor(y)) => {
            cmp_variant(&x.enum_name, &x.variant, &y.enum_name, &y.variant).then(Ordering::Greater)
        }
        (Val::Step(x), Val::Step(y)) => x
            .machine
            .cmp(&y.machine)
            .then_with(|| {
                let order = program
                    .machines
                    .iter()
                    .find(|m| m.name == x.machine)
                    .map(|m| m.tapes.iter().map(|t| t.name.as_str()).collect());
                cmp_fields(order, &x.tapes, &y.tapes)
            })
            .then_with(|| cmp_val_decl_order(&x.state, &y.state, program))
            .then_with(|| cmp_val_decl_order(&x.event, &y.event, program)),
        _ => rank(a).cmp(&rank(b)),
    }
}

/// Canonical declaration index of `enum_name::variant`:
/// the variant's position in its `enum`, or else the state's position in a machine's `states`.
///
/// This is the rank [`cmp_val_decl_order`] orders constructors by,
/// so `Val::Ctor` and `Val::CtorStruct` keep their shape and derive the rank on demand.
#[must_use]
pub fn variant_rank(program: &CoreProgram, enum_name: &str, variant: &str) -> Option<usize> {
    program
        .enums
        .iter()
        .find(|e| e.name == enum_name)
        .and_then(|e| e.variants.iter().position(|v| v.name == variant))
        .or_else(|| {
            program
                .machines
                .iter()
                .find(|m| m.name == enum_name)
                .and_then(|m| m.states.iter().position(|s| s.name == variant))
        })
}

impl Val {
    /// Declaration rank of a constructor value ([`variant_rank`]); `None` for other values.
    #[must_use]
    pub fn variant_rank(&self, program: &CoreProgram) -> Option<usize> {
        let (enum_name, variant) = self.variant_path()?;
        variant_rank(program, enum_name, variant)
    }

    /// Enum (or machine state enum) name and variant name of a constructor value;
    /// `None` for other values.
    #[must_use]
    pub fn variant_path(&self) -> Option<(&str, &str)> {
        match self {
            Self::Ctor(c) => Some((&c.enum_name, &c.variant)),
            Self::CtorStruct(c) => Some((&c.enum_name, &c.variant)),
            Self::Unit
            | Self::Bool(_)
            | Self::Z(_)
            | Self::Int(..)
            | Self::U256(_)
            | Self::F32(_)
            | Self::F64(_)
            | Self::Bytes(_)
            | Self::Str(_)
            | Self::Some(_)
            | Self::None
            | Self::Ok(_)
            | Self::Err(_)
            | Self::Tuple(..)
            | Self::List(_)
            | Self::Map(_)
            | Self::Set(_)
            | Self::Struct(_)
            | Self::Step(_) => None,
        }
    }

    /// `Str` value holding `s`.
    #[must_use]
    pub fn str(s: impl Into<String>) -> Self {
        Self::Str(Arc::new(s.into()))
    }

    /// `Set` value holding `elems`.
    #[must_use]
    pub fn set(elems: BTreeSet<Self>) -> Self {
        Self::Set(Arc::new(elems))
    }

    /// `Struct` value `name { fields }`.
    #[must_use]
    pub fn structure(name: impl Into<String>, fields: BTreeMap<String, Self>) -> Self {
        Self::Struct(Arc::new(StructVal {
            name: name.into(),
            fields,
        }))
    }

    /// `Ctor` value `enum_name::variant(args)`.
    #[must_use]
    pub fn ctor(
        enum_name: impl Into<String>,
        variant: impl Into<String>,
        args: Vec<Self>,
    ) -> Self {
        Self::Ctor(Arc::new(CtorVal {
            enum_name: enum_name.into(),
            variant: variant.into(),
            args,
        }))
    }

    /// `CtorStruct` value `enum_name::variant { fields }`.
    #[must_use]
    pub fn ctor_struct(
        enum_name: impl Into<String>,
        variant: impl Into<String>,
        fields: BTreeMap<String, Self>,
    ) -> Self {
        Self::CtorStruct(Arc::new(CtorStructVal {
            enum_name: enum_name.into(),
            variant: variant.into(),
            fields,
        }))
    }

    /// `Step` value holding `step`.
    #[must_use]
    pub fn step(step: StepVal) -> Self {
        Self::Step(Arc::new(step))
    }

    /// Whether this value nests more than `limit` levels deep (a scalar is one level).
    ///
    /// Iterative, so it is safe on values too deep for the recursive derived
    /// `Clone`, `PartialEq`, `Ord`, `Hash`, or `Drop` glue;
    /// callers guard those operations with it before touching an untrusted deep value.
    #[must_use]
    pub fn depth_exceeds(&self, limit: usize) -> bool {
        let mut pending: Vec<(&Self, usize)> = vec![(self, 1)];
        while let Some((v, depth)) = pending.pop() {
            if depth > limit {
                return true;
            }
            let next = depth + 1;
            v.for_each_child(&mut |c| pending.push((c, next)));
        }
        false
    }

    /// Visits every direct child value.
    fn for_each_child<'a>(&'a self, f: &mut dyn FnMut(&'a Self)) {
        match self {
            Self::Some(x) | Self::Ok(x) | Self::Err(x) => f(x),
            Self::Tuple(a, b) => {
                f(a);
                f(b);
            }
            Self::List(xs) => {
                for x in xs.as_slice() {
                    f(x);
                }
            }
            Self::Map(m) => {
                for (k, v) in &**m {
                    f(k);
                    f(v);
                }
            }
            Self::Set(s) => {
                for x in &**s {
                    f(x);
                }
            }
            Self::Struct(s) => {
                for x in s.fields.values() {
                    f(x);
                }
            }
            Self::Ctor(c) => {
                for x in &c.args {
                    f(x);
                }
            }
            Self::CtorStruct(c) => {
                for x in c.fields.values() {
                    f(x);
                }
            }
            Self::Step(s) => {
                for x in s.tapes.values() {
                    f(x);
                }
                f(&s.state);
                f(&s.event);
            }
            Self::Unit
            | Self::Bool(_)
            | Self::Z(_)
            | Self::Int(..)
            | Self::U256(_)
            | Self::F32(_)
            | Self::F64(_)
            | Self::Bytes(_)
            | Self::Str(_)
            | Self::None => {}
        }
    }

    /// Drops this value without recursing on the host stack.
    ///
    /// The derived drop glue recurses once per nesting level,
    /// so a value built by a long loop (a deep `Option::Some` or cons chain) can overflow it.
    /// This moves every uniquely owned child onto a worklist instead;
    /// a shared `Arc` payload only releases its reference.
    /// [`Arc::into_inner`] hands the payload to exactly one of several concurrent releasers,
    /// so none of them falls back to the recursive glue.
    pub fn drop_iteratively(self) {
        let mut pending = vec![self];
        while let Some(v) = pending.pop() {
            match v {
                Self::Some(x) | Self::Ok(x) | Self::Err(x) => pending.push(*x),
                Self::Tuple(a, b) => {
                    pending.push(*a);
                    pending.push(*b);
                }
                Self::List(xs) => {
                    if let Some(elems) = xs.into_backing_vec() {
                        pending.extend(elems);
                    }
                }
                Self::Map(m) => {
                    if let Some(entries) = Arc::into_inner(m) {
                        for (key, value) in entries {
                            pending.push(key);
                            pending.push(value);
                        }
                    }
                }
                Self::Set(s) => {
                    if let Some(elems) = Arc::into_inner(s) {
                        pending.extend(elems);
                    }
                }
                Self::Struct(s) => {
                    if let Some(s) = Arc::into_inner(s) {
                        pending.extend(s.fields.into_values());
                    }
                }
                Self::Ctor(c) => {
                    if let Some(c) = Arc::into_inner(c) {
                        pending.extend(c.args);
                    }
                }
                Self::CtorStruct(c) => {
                    if let Some(c) = Arc::into_inner(c) {
                        pending.extend(c.fields.into_values());
                    }
                }
                Self::Step(s) => {
                    if let Some(s) = Arc::into_inner(s) {
                        pending.extend(s.tapes.into_values());
                        pending.push(s.state);
                        pending.push(s.event);
                    }
                }
                Self::Unit
                | Self::Bool(_)
                | Self::Z(_)
                | Self::Int(..)
                | Self::U256(_)
                | Self::F32(_)
                | Self::F64(_)
                | Self::Bytes(_)
                | Self::Str(_)
                | Self::None => {}
            }
        }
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

/// Fixed-width element class of a list whose every element is a masked `Val::Int` of that width.
///
/// `Int` and `U256` are absent because coercion to them changes the `Val` constructor.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FixedIntTag {
    /// `U8`
    U8,
    /// `U16`
    U16,
    /// `U32`
    U32,
    /// `U64`
    U64,
    /// `I64`
    I64,
}

impl FixedIntTag {
    /// The tag of integer width `w`; `None` for `Int` and `U256`.
    #[must_use]
    pub const fn from_width(w: IntWidth) -> Option<Self> {
        match w {
            IntWidth::U8 => Some(Self::U8),
            IntWidth::U16 => Some(Self::U16),
            IntWidth::U32 => Some(Self::U32),
            IntWidth::U64 => Some(Self::U64),
            IntWidth::I64 => Some(Self::I64),
            IntWidth::U256 | IntWidth::Int => None,
        }
    }

    /// The tag of element type `ty`; `None` unless `ty` is a fixed-width integer type.
    #[must_use]
    pub const fn from_type(ty: &TypeExpr) -> Option<Self> {
        Self::from_width(IntWidth::from_type(ty))
    }

    /// The tag of `v`; `None` unless `v` is a `Val::Int` already masked to a fixed width.
    #[must_use]
    pub fn of_val(v: &Val) -> Option<Self> {
        match v {
            Val::Int(w, n) if mask_width(*w, *n) == *n => Self::from_width(*w),
            _ => None,
        }
    }
}

/// Shared, sliceable, growable sequence: the window `start..end` of an `Arc<Vec<T>>`.
///
/// Cloning and [`SharedSlice::tail_from`] / [`SharedSlice::slice`] are O(1).
/// [`SharedSlice::push`] appends in place when the buffer is uniquely owned,
/// so repeated pushes stay amortized O(1).
/// Equality, ordering, hashing, `Debug` and serde all delegate to the visible `&[T]`,
/// so they agree with `Vec<T>` over the same elements.
///
/// A set `tag` guarantees that every visible element has that [`FixedIntTag`].
/// It is a cache that no observable comparison or encoding includes,
/// and every mutation that does not re-establish the guarantee clears it.
pub struct SharedSlice<T> {
    buf: Arc<Vec<T>>,
    start: usize,
    end: usize,
    tag: Option<FixedIntTag>,
}

/// `List<T>` / `Trace<M>` runtime payload.
pub type ListVal = SharedSlice<Val>;

impl<T> SharedSlice<T> {
    /// Empty sequence.
    #[must_use]
    pub fn new() -> Self {
        Self {
            buf: Arc::new(Vec::new()),
            start: 0,
            end: 0,
            tag: None,
        }
    }

    /// The visible elements.
    #[must_use]
    pub fn as_slice(&self) -> &[T] {
        &self.buf[self.start..self.end]
    }

    /// The elements from index `k` on, sharing the buffer.
    #[must_use]
    pub fn tail_from(&self, k: usize) -> Self {
        self.slice(k, self.end - self.start)
    }

    /// The elements in `from..to` (clamped to the visible length), sharing the buffer.
    #[must_use]
    pub fn slice(&self, from: usize, to: usize) -> Self {
        let len = self.end - self.start;
        let to = to.min(len);
        let from = from.min(to);
        Self {
            buf: Arc::clone(&self.buf),
            start: self.start + from,
            end: self.start + to,
            tag: self.tag,
        }
    }

    /// Whether this value holds the only reference to its buffer.
    #[must_use]
    pub fn is_unique(&self) -> bool {
        Arc::strong_count(&self.buf) == 1 && Arc::weak_count(&self.buf) == 0
    }

    /// The whole backing buffer, including elements outside the window,
    /// if this value holds the last reference to it.
    ///
    /// Exactly one of several concurrent releasers receives the buffer.
    pub(crate) fn into_backing_vec(self) -> Option<Vec<T>> {
        Arc::into_inner(self.buf)
    }

    /// Capacity of the backing buffer.
    #[must_use]
    pub fn buffer_capacity(&self) -> usize {
        self.buf.capacity()
    }
}

impl<T: Clone> SharedSlice<T> {
    /// Appends `v`.
    ///
    /// When the buffer is uniquely owned the push happens in place;
    /// elements past the window are dropped first,
    /// and a dead prefix at least as long as the window is compacted away.
    /// A shared buffer is copied once, window only.
    /// The element tag is cleared; [`SharedSlice::push_val`] maintains it.
    pub fn push(&mut self, v: T) {
        self.tag = None;
        if let Some(b) = Arc::get_mut(&mut self.buf) {
            b.truncate(self.end);
            if self.start > 0 && self.start >= self.end - self.start {
                drop(b.drain(..self.start));
                self.end -= self.start;
                self.start = 0;
            }
            b.push(v);
            self.end += 1;
        } else {
            let mut nb = Vec::with_capacity((self.end - self.start + 1).next_power_of_two());
            nb.extend_from_slice(self.as_slice());
            nb.push(v);
            self.end = nb.len();
            self.start = 0;
            self.buf = Arc::new(nb);
        }
    }

    /// Mutable access to a uniquely owned buffer that holds exactly the visible elements.
    fn make_vec_mut(&mut self) -> &mut Vec<T> {
        self.tag = None;
        if Arc::get_mut(&mut self.buf).is_none() {
            self.buf = Arc::new(self.as_slice().to_vec());
            self.start = 0;
            self.end = self.buf.len();
        }
        let b = Arc::get_mut(&mut self.buf).expect("buffer made unique above");
        b.truncate(self.end);
        drop(b.drain(..self.start));
        self.start = 0;
        self.end = b.len();
        b
    }

    /// Applies `f` to a uniquely owned `Vec` of the visible elements, then resynchronizes the window.
    pub fn with_vec<R>(&mut self, f: impl FnOnce(&mut Vec<T>) -> R) -> R {
        let b = self.make_vec_mut();
        let r = f(b);
        let len = b.len();
        self.end = len;
        r
    }

    /// The visible elements as an owned `Vec`, reusing the buffer when uniquely owned.
    #[must_use]
    pub fn into_vec(self) -> Vec<T> {
        match Arc::try_unwrap(self.buf) {
            Ok(mut b) => {
                b.truncate(self.end);
                drop(b.drain(..self.start));
                b
            }
            Err(shared) => shared[self.start..self.end].to_vec(),
        }
    }
}

impl SharedSlice<Val> {
    /// A list of `vals`, tagged `tag` if every element has that tag.
    #[must_use]
    pub fn from_coerced(vals: Vec<Val>, tag: Option<FixedIntTag>) -> Self {
        let tag = tag.filter(|t| vals.iter().all(|v| FixedIntTag::of_val(v) == Some(*t)));
        let mut out = Self::from(vals);
        out.tag = tag;
        out
    }

    /// The width that every element is known to have.
    #[must_use]
    pub const fn fixed_tag(&self) -> Option<FixedIntTag> {
        self.tag
    }

    /// Whether coercing every element to the fixed width `tag` is known to be the identity.
    #[must_use]
    pub fn is_coerced_to(&self, tag: FixedIntTag) -> bool {
        self.is_empty() || self.tag == Some(tag)
    }

    /// [`SharedSlice::push`] that keeps a tag `v` matches, and starts one when the list is empty.
    pub fn push_val(&mut self, v: Val) {
        let elem = FixedIntTag::of_val(&v);
        let tag = if self.is_empty() || self.tag == elem {
            elem
        } else {
            None
        };
        self.push(v);
        self.tag = tag;
    }

    /// Replaces the element at `idx`, keeping the tag iff `val` matches it.
    ///
    /// A uniquely owned buffer is updated in place;
    /// a shared buffer is copied once, window only.
    ///
    /// # Panics
    /// Panics if `idx` is not less than the visible length.
    pub fn set_val(&mut self, idx: usize, val: Val) {
        assert!(idx < self.len(), "index {idx} out of bounds for length {}", self.len());
        let tag = self.tag.filter(|t| FixedIntTag::of_val(&val) == Some(*t));
        if let Some(buf) = Arc::get_mut(&mut self.buf) {
            buf[self.start + idx] = val;
        } else {
            self.make_vec_mut()[idx] = val;
        }
        self.tag = tag;
    }

    /// Appends the elements of `other`, keeping the tag that all nonempty sides share.
    pub fn concat_val(&mut self, other: &Self) {
        if other.is_empty() {
            return;
        }
        let tag = if self.is_empty() || self.tag == other.tag {
            other.tag
        } else {
            None
        };
        if self.is_unique() {
            self.with_vec(|b| b.extend_from_slice(other));
        } else {
            let mut joined = Vec::with_capacity(self.len() + other.len());
            joined.extend_from_slice(self);
            joined.extend_from_slice(other);
            *self = Self::from(joined);
        }
        self.tag = tag;
    }
}

impl<T> Clone for SharedSlice<T> {
    fn clone(&self) -> Self {
        Self {
            buf: Arc::clone(&self.buf),
            start: self.start,
            end: self.end,
            tag: self.tag,
        }
    }
}

impl<T> Default for SharedSlice<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> std::ops::Deref for SharedSlice<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T: Clone> std::ops::DerefMut for SharedSlice<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        self.make_vec_mut().as_mut_slice()
    }
}

impl<T: PartialEq> PartialEq for SharedSlice<T> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Eq> Eq for SharedSlice<T> {}

impl<T: PartialOrd> PartialOrd for SharedSlice<T> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        self.as_slice().partial_cmp(other.as_slice())
    }
}

impl<T: Ord> Ord for SharedSlice<T> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.as_slice().cmp(other.as_slice())
    }
}

impl<T: std::hash::Hash> std::hash::Hash for SharedSlice<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(self.as_slice(), state);
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for SharedSlice<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(self.as_slice(), f)
    }
}

impl<T> From<Vec<T>> for SharedSlice<T> {
    fn from(v: Vec<T>) -> Self {
        let end = v.len();
        Self {
            buf: Arc::new(v),
            start: 0,
            end,
            tag: None,
        }
    }
}

impl<T: Clone> From<&[T]> for SharedSlice<T> {
    fn from(v: &[T]) -> Self {
        Self::from(v.to_vec())
    }
}

impl<T> FromIterator<T> for SharedSlice<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        Self::from(iter.into_iter().collect::<Vec<T>>())
    }
}

impl<T: Clone> Extend<T> for SharedSlice<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        self.with_vec(|b| b.extend(iter));
    }
}

impl<T: Clone> IntoIterator for SharedSlice<T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        self.into_vec().into_iter()
    }
}

impl<'a, T> IntoIterator for &'a SharedSlice<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter()
    }
}

impl<T: serde::Serialize> serde::Serialize for SharedSlice<T> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        serde::Serialize::serialize(self.as_slice(), s)
    }
}

impl<'de, T: serde::Deserialize<'de>> serde::Deserialize<'de> for SharedSlice<T> {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        <Vec<T> as serde::Deserialize<'de>>::deserialize(d).map(Self::from)
    }
}

/// Runtime value in `kayo-lang` evaluators and CST/unparse bridges.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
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
    /// `Str`, copy-on-write via `Arc`; a unique string appends in place.
    Str(Arc<String>),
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
    /// `List<T>` or `Trace<M>`, an O(1)-clone and O(1)-tail shared window.
    List(ListVal),
    /// `Map<K, V>`, copy-on-write via `Arc` for O(1) store snapshots.
    Map(Arc<BTreeMap<Self, Self>>),
    /// `Set<T>`, copy-on-write via `Arc`; a unique set mutates in place.
    Set(Arc<BTreeSet<Self>>),
    /// `struct S { ... }` or `Tapes { ... }`
    Struct(Arc<StructVal>),
    /// `Enum::Variant` or `Enum::Variant(args...)`
    Ctor(Arc<CtorVal>),
    /// `Enum::Variant { fields... }`
    CtorStruct(Arc<CtorStructVal>),
    /// Trace step `{ machine, tapes, state, event }`.
    Step(Arc<StepVal>),
}

/// Shared payload of [`Val::Struct`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StructVal {
    /// Struct name.
    pub name: String,
    /// Field values.
    pub fields: BTreeMap<String, Val>,
}

/// Shared payload of [`Val::Ctor`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CtorVal {
    /// Enum name.
    pub enum_name: String,
    /// Variant name.
    pub variant: String,
    /// Positional arguments; empty for a unit variant.
    pub args: Vec<Val>,
}

/// Shared payload of [`Val::CtorStruct`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CtorStructVal {
    /// Enum name.
    pub enum_name: String,
    /// Variant name.
    pub variant: String,
    /// Field values.
    pub fields: BTreeMap<String, Val>,
}

/// Shared payload of [`Val::Step`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StepVal {
    /// Machine name.
    pub machine: String,
    /// Tape values.
    pub tapes: BTreeMap<String, Val>,
    /// Current machine state value (`Unit` if stateless).
    pub state: Val,
    /// Optional emitted event (`Option::Some(...)` or `Option::None`).
    pub event: Val,
}

/// Prints payload fields inline in their variant, without the shared payload structs.
impl std::fmt::Debug for Val {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unit => f.write_str("Unit"),
            Self::Bool(x) => f.debug_tuple("Bool").field(x).finish(),
            Self::Z(x) => f.debug_tuple("Z").field(x).finish(),
            Self::Int(w, x) => f.debug_tuple("Int").field(w).field(x).finish(),
            Self::U256(x) => f.debug_tuple("U256").field(x).finish(),
            Self::F32(x) => f.debug_tuple("F32").field(x).finish(),
            Self::F64(x) => f.debug_tuple("F64").field(x).finish(),
            Self::Bytes(x) => f.debug_tuple("Bytes").field(x).finish(),
            Self::Str(x) => f.debug_tuple("Str").field(x).finish(),
            Self::Some(x) => f.debug_tuple("Some").field(x).finish(),
            Self::None => f.write_str("None"),
            Self::Ok(x) => f.debug_tuple("Ok").field(x).finish(),
            Self::Err(x) => f.debug_tuple("Err").field(x).finish(),
            Self::Tuple(a, b) => f.debug_tuple("Tuple").field(a).field(b).finish(),
            Self::List(x) => f.debug_tuple("List").field(x).finish(),
            Self::Map(x) => f.debug_tuple("Map").field(x).finish(),
            Self::Set(x) => f.debug_tuple("Set").field(x).finish(),
            Self::Struct(s) => f
                .debug_tuple("Struct")
                .field(&s.name)
                .field(&s.fields)
                .finish(),
            Self::Ctor(c) => f
                .debug_tuple("Ctor")
                .field(&c.enum_name)
                .field(&c.variant)
                .field(&c.args)
                .finish(),
            Self::CtorStruct(c) => f
                .debug_tuple("CtorStruct")
                .field(&c.enum_name)
                .field(&c.variant)
                .field(&c.fields)
                .finish(),
            Self::Step(s) => f
                .debug_struct("Step")
                .field("machine", &s.machine)
                .field("tapes", &s.tapes)
                .field("state", &s.state)
                .field("event", &s.event)
                .finish(),
        }
    }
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
    /// Stopped at a value that its declared type does not admit.
    ///
    /// The checker or a transformation of the program is defective.
    /// Every checker must fail on this outcome, whatever other evidence it has.
    SoundnessFault {
        /// The place of the value and the violated declaration.
        reason: String,
    },
}

#[path = "val_prims.rs"]
pub mod prims;

/// Flat execution outcome `Out α`, tag-for-tag identical to `KayoPrelude.Out` in `KayoM.lean`.
///
/// Tags are `ok = 0`, `fail = 1`, `stuck = 2`, `undef = 3`;
/// `fail` carries an interned failure code and `undef` an interned UB label (see [`CodeInterner`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum KayoOut<T> {
    /// `ok v`
    Ok(T) = 0,
    /// `fail code`
    Fail(u16) = 1,
    /// `stuck`: no rule applies (`choose ∅ = {stuck}`).
    Stuck = 2,
    /// `undef label`
    Undef(u16) = 3,
}

impl<T> KayoOut<T> {
    /// Tag of `ok`.
    pub const TAG_OK: u8 = 0;
    /// Tag of `fail`.
    pub const TAG_FAIL: u8 = 1;
    /// Tag of `stuck`.
    pub const TAG_STUCK: u8 = 2;
    /// Tag of `undef`.
    pub const TAG_UNDEF: u8 = 3;

    /// The constructor tag, as `KayoPrelude.Out.tag`.
    #[must_use]
    pub const fn tag(&self) -> u8 {
        match self {
            Self::Ok(_) => Self::TAG_OK,
            Self::Fail(_) => Self::TAG_FAIL,
            Self::Stuck => Self::TAG_STUCK,
            Self::Undef(_) => Self::TAG_UNDEF,
        }
    }

    /// Whether this is `ok`.
    #[must_use]
    pub const fn is_ok(&self) -> bool {
        matches!(self, Self::Ok(_))
    }

    /// The `ok` payload, if any.
    #[must_use]
    pub fn ok(self) -> Option<T> {
        match self {
            Self::Ok(v) => Some(v),
            Self::Fail(_) | Self::Stuck | Self::Undef(_) => None,
        }
    }

    /// `Out.map`.
    #[must_use]
    pub fn map<U>(self, f: impl FnOnce(T) -> U) -> KayoOut<U> {
        match self {
            Self::Ok(v) => KayoOut::Ok(f(v)),
            Self::Fail(c) => KayoOut::Fail(c),
            Self::Stuck => KayoOut::Stuck,
            Self::Undef(l) => KayoOut::Undef(l),
        }
    }

    /// `Out.bind`.
    #[must_use]
    pub fn and_then<U>(self, f: impl FnOnce(T) -> KayoOut<U>) -> KayoOut<U> {
        match self {
            Self::Ok(v) => f(v),
            Self::Fail(c) => KayoOut::Fail(c),
            Self::Stuck => KayoOut::Stuck,
            Self::Undef(l) => KayoOut::Undef(l),
        }
    }

    /// Strict left-to-right sequencing: `rhs` is evaluated only when `self` is `ok`,
    /// so the leftmost `fail`/`stuck`/`undef` wins.
    #[must_use]
    pub fn then_ltr<U>(self, rhs: impl FnOnce() -> KayoOut<U>) -> KayoOut<(T, U)> {
        self.and_then(|a| rhs().map(|b| (a, b)))
    }

    /// Nondeterministic choice over `alternatives`; the empty choice is exactly `{stuck}`.
    #[must_use]
    pub fn choose(alternatives: impl IntoIterator<Item = T>) -> BTreeSet<Self>
    where
        T: Ord,
    {
        let mut outs: BTreeSet<Self> = alternatives.into_iter().map(Self::Ok).collect();
        if outs.is_empty() {
            outs.insert(Self::Stuck);
        }
        outs
    }
}

/// Why a run stopped without a semantic result (`KayoPrelude.ExhaustReason`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum ExhaustReason {
    /// Step fuel or call depth ran out.
    Fuel = 0,
    /// Wall-clock budget ran out.
    Timeout = 1,
    /// Memory or table capacity ran out.
    Oom = 2,
}

impl ExhaustReason {
    /// Classifies an [`EvalOutcome::Incomplete`] reason string.
    #[must_use]
    pub fn classify(reason: &str) -> Self {
        if reason.contains("timeout") {
            Self::Timeout
        } else if reason.contains("alloc") || reason.contains("oom") || reason.contains("memory") {
            Self::Oom
        } else {
            Self::Fuel
        }
    }

    /// Canonical `Incomplete` reason string for this class.
    #[must_use]
    pub const fn canonical_reason(self) -> &'static str {
        match self {
            Self::Fuel => "fuel-exhausted",
            Self::Timeout => "timeout",
            Self::Oom => "oom",
        }
    }
}

/// `Run α = done (Out α) | exhausted r | soundness_fault reason`.
///
/// Only `done` outcomes are semantic; `exhausted` is never compared across legs.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum KayoRun<T> {
    /// Finished with a comparable outcome.
    Done(KayoOut<T>),
    /// Stopped on a resource bound.
    Exhausted(ExhaustReason),
    /// Stopped at [`EvalOutcome::SoundnessFault`]; agrees with no run.
    SoundnessFault(String),
}

impl<T: PartialEq> KayoRun<T> {
    /// Semantic agreement of two runs: `Some(false)` when either run has a soundness fault, else
    /// `None` when either run is `exhausted`.
    #[must_use]
    pub fn semantic_eq(&self, other: &Self) -> Option<bool> {
        match (self, other) {
            (Self::SoundnessFault(_), _) | (_, Self::SoundnessFault(_)) => Some(false),
            (Self::Done(a), Self::Done(b)) => Some(a == b),
            (Self::Exhausted(_), _) | (_, Self::Exhausted(_)) => None,
        }
    }
}

impl KayoRun<Val> {
    /// Inverse of [`EvalOutcome::to_kayo_run`] under the same `interner`.
    ///
    /// `exhausted r` maps to the canonical reason of `r`;
    /// `None` when a code or label was not interned by `interner`.
    #[must_use]
    pub fn to_eval_outcome(&self, interner: &CodeInterner) -> Option<EvalOutcome> {
        Some(match self {
            Self::Done(KayoOut::Ok(v)) => EvalOutcome::Finished(v.clone()),
            Self::Done(KayoOut::Fail(c)) => {
                EvalOutcome::Refused(interner.fail_name(*c)?.to_owned())
            }
            Self::Done(KayoOut::Stuck) => EvalOutcome::Refused(STUCK_REFUSAL.to_owned()),
            Self::Done(KayoOut::Undef(l)) => EvalOutcome::Refused(format!(
                "{UNDEF_REFUSAL_PREFIX}{}",
                interner.undef_name(*l)?
            )),
            Self::Exhausted(r) => EvalOutcome::Incomplete {
                reason: r.canonical_reason().to_owned(),
            },
            Self::SoundnessFault(reason) => EvalOutcome::SoundnessFault {
                reason: reason.clone(),
            },
        })
    }
}

/// Refusal reason that denotes `stuck`.
pub const STUCK_REFUSAL: &str = "stuck";
/// Refusal prefix that denotes `undef(label)`.
pub const UNDEF_REFUSAL_PREFIX: &str = "undef:";
/// Refusal prefix that spells `fail(code)` explicitly; a bare refusal reason is the same code.
pub const FAIL_REFUSAL_PREFIX: &str = "fail:";

/// Deterministic interning of failure codes and UB labels to `u16`.
///
/// Codes below [`prims::codes::FIRST_DYNAMIC`] are the fixed well-known table
/// ([`prims::codes::WELL_KNOWN`] and [`prims::codes::UNDEF_WELL_KNOWN`]);
/// every other name receives the next free code in first-interned order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodeInterner {
    fail: CodeTable,
    undef: CodeTable,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CodeTable {
    by_name: BTreeMap<String, u16>,
    by_code: BTreeMap<u16, String>,
    next: Option<u16>,
}

impl CodeTable {
    fn seeded(well_known: &[(u16, &str)]) -> Self {
        let mut t = Self {
            by_name: BTreeMap::new(),
            by_code: BTreeMap::new(),
            next: Some(prims::codes::FIRST_DYNAMIC),
        };
        for (code, name) in well_known {
            t.by_name.insert((*name).to_owned(), *code);
            t.by_code.insert(*code, (*name).to_owned());
        }
        t
    }

    fn intern(&mut self, name: &str) -> Option<u16> {
        if let Some(c) = self.by_name.get(name) {
            return Some(*c);
        }
        let c = self.next?;
        self.next = c.checked_add(1);
        self.by_name.insert(name.to_owned(), c);
        self.by_code.insert(c, name.to_owned());
        Some(c)
    }
}

impl Default for CodeInterner {
    fn default() -> Self {
        Self::new()
    }
}

impl CodeInterner {
    /// An interner holding only the well-known codes and labels.
    #[must_use]
    pub fn new() -> Self {
        Self {
            fail: CodeTable::seeded(&prims::codes::WELL_KNOWN),
            undef: CodeTable::seeded(&prims::codes::UNDEF_WELL_KNOWN),
        }
    }

    /// The code of failure `name`, interning it if new; `None` once the `u16` space is exhausted.
    pub fn intern_fail(&mut self, name: &str) -> Option<u16> {
        self.fail.intern(name)
    }

    /// The code of UB label `name`, interning it if new; `None` once the `u16` space is exhausted.
    pub fn intern_undef(&mut self, name: &str) -> Option<u16> {
        self.undef.intern(name)
    }

    /// The failure name of `code`.
    #[must_use]
    pub fn fail_name(&self, code: u16) -> Option<&str> {
        self.fail.by_code.get(&code).map(String::as_str)
    }

    /// The UB label of `code`.
    #[must_use]
    pub fn undef_name(&self, code: u16) -> Option<&str> {
        self.undef.by_code.get(&code).map(String::as_str)
    }
}

impl EvalOutcome {
    /// Lossless bridge into the flat `Run (Out Val)`.
    ///
    /// `Refused("stuck")` is `stuck`, `Refused("undef:<l>")` is `undef l`,
    /// `Refused("fail:<c>")` and any other `Refused(c)` are `fail c`,
    /// `Incomplete` is `exhausted` (classified by [`ExhaustReason::classify`]),
    /// and `SoundnessFault` keeps its reason.
    /// When the interner's `u16` space is exhausted the run is `exhausted oom`.
    #[must_use]
    pub fn to_kayo_run(&self, interner: &mut CodeInterner) -> KayoRun<Val> {
        let out = match self {
            Self::Finished(v) => KayoOut::Ok(v.clone()),
            Self::Refused(r) if r == STUCK_REFUSAL => KayoOut::Stuck,
            Self::Refused(r) => {
                let code = if let Some(label) = r.strip_prefix(UNDEF_REFUSAL_PREFIX) {
                    interner.intern_undef(label).map(KayoOut::Undef)
                } else {
                    let name = r.strip_prefix(FAIL_REFUSAL_PREFIX).unwrap_or(r);
                    interner.intern_fail(name).map(KayoOut::Fail)
                };
                match code {
                    Some(out) => out,
                    None => return KayoRun::Exhausted(ExhaustReason::Oom),
                }
            }
            Self::Incomplete { reason } => {
                return KayoRun::Exhausted(ExhaustReason::classify(reason));
            }
            Self::SoundnessFault { reason } => return KayoRun::SoundnessFault(reason.clone()),
        };
        KayoRun::Done(out)
    }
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
    /// A value that its declared type does not admit ([`EvalOutcome::SoundnessFault`]).
    SoundnessFault(String),
}

#[derive(Clone, Default)]
struct Slot {
    val: Option<Val>,
    node: Option<u64>,
    movable: bool,
}

#[derive(Clone)]
struct Undo {
    slot: u32,
    prev: Slot,
}

/// Trail position returned by [`Env::mark`]; [`Env::undo_to`] restores every slot bound after it.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mark(usize);

/// Local variable binding environment shared by `const_eval` and `core_eval`.
///
/// Slots are indexed by the declaration-local `VarId::id`, which lowering numbers densely from
/// zero per declaration.
/// Every [`Env::bind`] records the overwritten slot on an undo trail,
/// so scoped constructs bind in place and restore with [`Env::undo_to`] instead of cloning.
#[doc(hidden)]
#[derive(Default, Clone)]
pub struct Env {
    slots: Vec<Slot>,
    trail: Vec<Undo>,
    /// Active `#[decreases(...)]` measure for recursive functions.
    pub measure: Option<(String, kayo_native_rt::KayoInt)>,
}

impl Env {
    /// Creates an empty environment.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Creates an empty environment with `len` preallocated slots.
    #[must_use]
    pub fn with_frame(len: u32) -> Self {
        Self {
            slots: vec![Slot::default(); len as usize],
            ..Self::default()
        }
    }

    /// Looks up a local binding by variable ID.
    #[must_use]
    pub fn get(&self, id: u32) -> Option<&Val> {
        self.slots.get(id as usize)?.val.as_ref()
    }

    /// Lets the next [`Env::read`] of the current binding of `id` move its value out.
    ///
    /// The permission belongs to the binding, not to the ID:
    /// a shadowing binding of the same ID does not have it, and undoing that binding restores it.
    /// The caller must ensure that the binding is read at most once more.
    pub fn allow_move(&mut self, id: u32) {
        if let Some(slot) = self.slots.get_mut(id as usize) {
            slot.movable = slot.val.is_some();
        }
    }

    /// The value of `id`, moved out if [`Env::allow_move`] permits it and cloned otherwise.
    pub fn read(&mut self, id: u32) -> Option<Val> {
        let slot = self.slots.get_mut(id as usize)?;
        if std::mem::take(&mut slot.movable) {
            slot.val.as_mut().map(|v| std::mem::replace(v, Val::Unit))
        } else {
            slot.val.clone()
        }
    }

    /// Looks up the CST provenance node ID associated with `id`.
    #[must_use]
    pub fn get_node_id(&self, id: u32) -> Option<u64> {
        self.slots.get(id as usize)?.node
    }

    /// Binds `id` to `v` with CST provenance `node`, recording the previous slot on the trail.
    pub fn bind(&mut self, id: u32, v: Val, node: Option<u64>) {
        let i = id as usize;
        if i >= self.slots.len() {
            self.slots.resize(i + 1, Slot::default());
        }
        let prev = std::mem::replace(&mut self.slots[i], Slot {
            val: Some(v),
            node,
            movable: false,
        });
        self.trail.push(Undo { slot: id, prev });
    }

    /// Binds `id` to `v`, keeping the slot's current CST node when `node` is `None`.
    ///
    /// This reproduces matching into a fresh environment and then merging it,
    /// where values and node IDs merge independently.
    pub fn bind_keep_node(&mut self, id: u32, v: Val, node: Option<u64>) {
        let node = node.or_else(|| self.get_node_id(id));
        self.bind(id, v, node);
    }

    /// Inserts a local binding, clearing any stale CST provenance node ID.
    pub fn insert(&mut self, id: u32, v: Val) {
        self.bind(id, v, None);
    }

    /// Inserts a local binding along with its optional CST provenance node ID.
    pub fn insert_with_node(&mut self, id: u32, v: Val, node_id: Option<u64>) {
        self.bind(id, v, node_id);
    }

    /// Current trail position.
    #[must_use]
    pub fn mark(&self) -> Mark {
        Mark(self.trail.len())
    }

    /// Restores every slot bound after `m`, newest first.
    pub fn undo_to(&mut self, m: Mark) {
        while self.trail.len() > m.0 {
            let Some(u) = self.trail.pop() else { break };
            self.slots[u.slot as usize] = u.prev;
        }
    }

    /// The binding of `id` if it was bound after `m` and is still live.
    #[must_use]
    pub fn get_since(&self, m: Mark, id: u32) -> Option<&Val> {
        if self.trail.get(m.0..)?.iter().any(|u| u.slot == id) {
            self.get(id)
        } else {
            None
        }
    }

    /// Merges bindings from `other`.
    ///
    /// Values and node IDs merge independently:
    /// a slot that `other` binds without a node keeps this environment's node for it.
    ///
    /// # Panics
    ///
    /// Panics if `other` has more than `u32::MAX` slots.
    pub fn absorb(&mut self, other: &Self) {
        for (i, s) in other.slots.iter().enumerate() {
            if let Some(v) = &s.val {
                let id = u32::try_from(i).expect("slot index fits VarId");
                let node = s.node.or_else(|| self.get_node_id(id));
                self.bind(id, v.clone(), node);
            }
        }
    }

    /// Merges bindings from `other`; see [`Env::absorb`].
    #[expect(clippy::needless_pass_by_value, reason = "preserves legacy owned-Env extend signature")]
    pub fn extend(&mut self, other: Self) {
        self.absorb(&other);
    }

    /// Runs `f` with a scope whose bindings are undone afterwards on every path.
    pub fn scoped<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let m = self.mark();
        let r = f(self);
        self.undo_to(m);
        r
    }

    /// Number of allocated slots.
    #[must_use]
    pub fn frame_len(&self) -> usize {
        self.slots.len()
    }
}

/// Number of local slots a declaration needs: one more than the largest `VarId::id` it binds or
/// references, or zero.
#[doc(hidden)]
#[must_use]
pub fn frame_len_of<'a>(
    params: impl IntoIterator<Item = u32>,
    exprs: impl IntoIterator<Item = &'a crate::lang::core_ir::Expr>,
) -> u32 {
    let mut max: Option<u32> = params.into_iter().max();
    let mut note = |id: u32| max = Some(max.map_or(id, |m| m.max(id)));
    for e in exprs {
        frame_expr(e, &mut note);
    }
    max.map_or(0, |m| m.saturating_add(1))
}

fn frame_expr(e: &crate::lang::core_ir::Expr, note: &mut dyn FnMut(u32)) {
    use crate::lang::core_ir::{Expr, QueryClause};
    match e {
        Expr::Var(v, _) => note(v.id),
        Expr::Quantifier { var, list_id, .. } => {
            note(var.id);
            note(list_id.id);
        }
        Expr::ListFold {
            acc_var, elem_var, ..
        } => {
            note(acc_var.id);
            note(elem_var.id);
        }
        Expr::Let { pat, .. } | Expr::IsPat { pat, .. } => frame_pat(pat, note),
        Expr::Match { arms, .. } => {
            for (p, _) in arms {
                frame_pat(p, note);
            }
        }
        Expr::TemporalMatch {
            s1, mid, s2, clauses, ..
        } => {
            note(s1.id);
            note(mid.id);
            note(s2.id);
            for c in clauses {
                match c {
                    QueryClause::Let(p, _) => frame_pat(p, note),
                    QueryClause::RequiresForall { var, list_id, .. } => {
                        note(var.id);
                        note(list_id.id);
                    }
                    QueryClause::Requires(_) => {}
                }
            }
        }
        _ => {}
    }
    crate::lang::core_ir::for_each_child(e, &mut |c| frame_expr(c, note));
}

fn frame_pat(p: &crate::lang::core_ir::Pat, note: &mut dyn FnMut(u32)) {
    use crate::lang::core_ir::{BitField, FieldPat, Pat};
    match p {
        Pat::Bind(v) | Pat::EqVar(v) => note(v.id),
        Pat::At(v, inner) => {
            note(v.id);
            frame_pat(inner, note);
        }
        Pat::Or(a, b) | Pat::Tuple(a, b) | Pat::ListCons { head: a, tail: b } => {
            frame_pat(a, note);
            frame_pat(b, note);
        }
        Pat::Some(x) | Pat::Ok(x) | Pat::Err(x) | Pat::ListSingle(x) => frame_pat(x, note),
        Pat::Ctor { args, .. } => {
            for a in args {
                frame_pat(a, note);
            }
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for f in fields {
                match f {
                    FieldPat::Named(_, p) => frame_pat(p, note),
                    FieldPat::Shorthand(v) => note(v.id),
                    FieldPat::Rest => {}
                }
            }
        }
        Pat::Bits(bfs) => {
            for bf in bfs {
                if let BitField::Var { name, .. } = bf {
                    note(name.id);
                }
            }
        }
        Pat::Wild
        | Pat::Int(_)
        | Pat::BigZ(_)
        | Pat::U256(_)
        | Pat::Float(..)
        | Pat::Bool(_)
        | Pat::Str(_)
        | Pat::None
        | Pat::ListEmpty => {}
    }
}

#[cfg(test)]
mod deep_value_tests {
    use super::{BTreeMap, BTreeSet, StepVal, Val, cmp_val_decl_order, variant_rank};
    use std::cmp::Ordering;

    fn some_chain(levels: usize) -> Val {
        let mut v = Val::Unit;
        for _ in 0..levels {
            v = Val::Some(Box::new(v));
        }
        v
    }

    #[test]
    fn deep_values_are_measured_and_dropped_without_recursion() {
        let deep = some_chain(1_000_000);
        assert!(deep.depth_exceeds(256));
        assert!(!deep.depth_exceeds(1_000_001));
        deep.drop_iteratively();

        let mut mixed = Val::Unit;
        for i in 0..200_000 {
            mixed = match i % 4 {
                0 => Val::ctor("E", "V", vec![mixed]),
                1 => Val::Tuple(Box::new(Val::Unit), Box::new(mixed)),
                2 => Val::List(vec![mixed].into()),
                _ => Val::structure("S", BTreeMap::from([("f".to_owned(), mixed)])),
            };
        }
        assert!(mixed.depth_exceeds(199_999));
        mixed.drop_iteratively();
    }

    fn nest(levels: usize, wrap: impl Fn(Val) -> Val) -> Val {
        (0..levels).fold(Val::Unit, |v, _| wrap(v))
    }

    fn field(v: Val) -> BTreeMap<String, Val> {
        BTreeMap::from([("f".to_owned(), v)])
    }

    fn step(tapes: BTreeMap<String, Val>, state: Val, event: Val) -> Val {
        Val::step(StepVal {
            machine: "M".to_owned(),
            tapes,
            state,
            event,
        })
    }

    #[test]
    fn deep_shared_payload_chains_drop_on_a_small_stack() {
        const LEVELS: usize = 50_000;
        type Wrap = fn(Val) -> Val;
        let wraps: [(&str, Wrap); 7] = [
            ("ctor", |v| Val::ctor("E", "V", vec![v])),
            ("struct", |v| Val::structure("S", field(v))),
            ("ctor_struct", |v| Val::ctor_struct("E", "V", field(v))),
            ("step_tapes", |v| step(field(v), Val::Unit, Val::None)),
            ("step_state", |v| step(BTreeMap::new(), v, Val::None)),
            ("step_event", |v| step(BTreeMap::new(), Val::Unit, v)),
            ("set", |v| Val::set(BTreeSet::from([v]))),
        ];
        for (name, wrap) in wraps {
            std::thread::Builder::new()
                .name(name.to_owned())
                .stack_size(2 * 1024 * 1024)
                .spawn(move || {
                    let deep = nest(LEVELS, wrap);
                    assert!(deep.depth_exceeds(LEVELS));
                    let shared = deep.clone();
                    deep.drop_iteratively();
                    assert!(shared.depth_exceeds(LEVELS));
                    shared.drop_iteratively();
                })
                .expect("spawn")
                .join()
                .expect("deep drop");
        }
    }

    #[test]
    fn concurrent_iterative_drops_of_one_chain_stay_flat() {
        for _ in 0..20 {
            let deep = nest(50_000, |v| Val::ctor("E", "V", vec![v]));
            let barrier = std::sync::Barrier::new(2);
            std::thread::scope(|s| {
                for v in [deep.clone(), deep] {
                    let barrier = &barrier;
                    std::thread::Builder::new()
                        .stack_size(2 * 1024 * 1024)
                        .spawn_scoped(s, move || {
                            barrier.wait();
                            v.drop_iteratively();
                        })
                        .expect("spawn");
                }
            });
        }
    }

    #[test]
    fn shallow_values_stay_within_small_limits() {
        assert!(!Val::Unit.depth_exceeds(1));
        assert!(Val::Unit.depth_exceeds(0));
        assert!(!some_chain(3).depth_exceeds(4));
        assert!(some_chain(4).depth_exceeds(4));
    }

    #[test]
    fn constructors_rank_by_declaration_order() {
        let core = crate::lang::elaborate_spec(
            "enum Color { Red, Green, Blue }\ntest ok { Color::Red == Color::Red }\n",
        )
        .expect("valid spec");
        let ctor = |v: &str| Val::ctor("Color", v, Vec::new());
        assert_eq!(variant_rank(&core, "Color", "Blue"), Some(2));
        assert_eq!(ctor("Green").variant_rank(&core), Some(1));
        assert_eq!(variant_rank(&core, "Color", "Purple"), None);
        assert_eq!(Val::Unit.variant_rank(&core), None);
        assert_eq!(
            cmp_val_decl_order(&ctor("Red"), &ctor("Blue"), &core),
            Ordering::Less
        );
    }

    #[test]
    fn builtin_span_orders_by_start_end_line_col() {
        let builtin = crate::lang::elaborate_spec("test ok { 1 == 1 }").expect("valid spec");
        let declared = crate::lang::elaborate_spec(
            "struct Span { col: Int, line: Int, end: Int, start: Int }\ntest ok { 1 == 1 }",
        );
        let span = |start: i128, end: i128, line: i128, col: i128| {
            Val::structure(
                "Span",
                [("start", start), ("end", end), ("line", line), ("col", col)]
                    .map(|(k, v)| (k.to_owned(), Val::Z(v.into())))
                    .into(),
            )
        };
        for (lo, hi) in [
            (span(1, 9, 9, 9), span(2, 0, 0, 0)),
            (span(1, 1, 9, 9), span(1, 2, 0, 0)),
            (span(1, 1, 1, 9), span(1, 1, 2, 0)),
            (span(1, 1, 1, 1), span(1, 1, 1, 2)),
        ] {
            assert_eq!(cmp_val_decl_order(&lo, &hi, &builtin), Ordering::Less);
            assert_eq!(cmp_val_decl_order(&hi, &lo, &builtin), Ordering::Greater);
        }
        let declared = declared.expect("user-declared Span");
        assert_eq!(
            cmp_val_decl_order(&span(1, 9, 9, 9), &span(2, 0, 0, 0), &declared),
            Ordering::Greater
        );
    }
}

#[cfg(test)]
mod element_tag_tests {
    use super::{Env, FixedIntTag, IntWidth, ListVal, Val};
    use std::hash::{DefaultHasher, Hash, Hasher};

    fn int(w: IntWidth, n: i128) -> Val {
        Val::Int(w, n)
    }

    fn tagged(w: IntWidth, ns: &[i128]) -> ListVal {
        let mut out = ListVal::new();
        for n in ns {
            out.push_val(int(w, *n));
        }
        out
    }

    #[test]
    fn push_val_starts_keeps_and_clears_the_tag() {
        for w in [IntWidth::U8, IntWidth::U16, IntWidth::U32, IntWidth::U64, IntWidth::I64] {
            let xs = tagged(w, &[1, 2, 3]);
            assert_eq!(xs.fixed_tag(), FixedIntTag::from_width(w));
            assert!(xs.fixed_tag().is_some());
        }
        for bad in [
            int(IntWidth::U16, 4),
            int(IntWidth::Int, 4),
            int(IntWidth::U8, 256),
            Val::Z(4_i128.into()),
        ] {
            let mut xs = tagged(IntWidth::U8, &[1]);
            xs.push_val(bad);
            assert_eq!(xs.fixed_tag(), None);
            xs.push_val(int(IntWidth::U8, 5));
            assert_eq!(xs.fixed_tag(), None);
        }
        assert_eq!(tagged(IntWidth::Int, &[1]).fixed_tag(), None);
        assert_eq!(tagged(IntWidth::U256, &[1]).fixed_tag(), None);
        let mut xs = tagged(IntWidth::U8, &[1]).slice(0, 0);
        xs.push_val(int(IntWidth::U16, 300));
        assert_eq!(xs.fixed_tag(), Some(FixedIntTag::U16));
    }

    #[test]
    fn generic_mutation_and_construction_have_no_tag() {
        let base = tagged(IntWidth::U8, &[1, 2, 3]);
        let mut pushed = base.clone();
        pushed.push(int(IntWidth::U8, 4));
        let mut indexed = base.clone();
        indexed[0] = Val::Z(9_i128.into());
        let mut extended = base.clone();
        extended.extend([int(IntWidth::U8, 4)]);
        let mut edited = base.clone();
        edited.with_vec(Vec::clear);
        let rebuilt: ListVal = base.iter().cloned().collect();
        for xs in [pushed, indexed, extended, edited, rebuilt, base.to_vec().into()] {
            assert_eq!(xs.fixed_tag(), None);
        }
        assert_eq!(base.fixed_tag(), Some(FixedIntTag::U8));
        assert_eq!(base.clone().fixed_tag(), Some(FixedIntTag::U8));
    }

    #[test]
    fn windows_keep_the_tag_and_concat_requires_agreement() {
        let a = tagged(IntWidth::U8, &[1, 2, 3]);
        let b = tagged(IntWidth::U16, &[4]);
        assert_eq!(a.slice(1, 2).fixed_tag(), Some(FixedIntTag::U8));
        assert_eq!(a.tail_from(1).fixed_tag(), Some(FixedIntTag::U8));
        let join = |x: &ListVal, y: &ListVal| {
            let mut out = x.clone();
            out.concat_val(y);
            let mut unique: ListVal = ListVal::from_coerced(x.to_vec(), x.fixed_tag());
            unique.concat_val(y);
            assert_eq!(out, unique);
            assert_eq!(out.fixed_tag(), unique.fixed_tag());
            assert_eq!(out.to_vec(), [x.to_vec(), y.to_vec()].concat());
            out.fixed_tag()
        };
        let empty = ListVal::new();
        let untagged: ListVal = vec![Val::Unit].into();
        assert_eq!(join(&a, &a.tail_from(2)), Some(FixedIntTag::U8));
        assert_eq!(join(&a, &empty), Some(FixedIntTag::U8));
        assert_eq!(join(&a.slice(0, 0), &b), Some(FixedIntTag::U16));
        assert_eq!(join(&empty, &a), Some(FixedIntTag::U8));
        assert_eq!(join(&a, &b), None);
        assert_eq!(join(&a, &untagged), None);
        assert_eq!(join(&untagged, &a), None);
    }

    #[test]
    fn comparisons_hash_and_serde_ignore_the_tag() {
        fn hash(v: &impl Hash) -> u64 {
            let mut h = DefaultHasher::new();
            v.hash(&mut h);
            h.finish()
        }
        let a = tagged(IntWidth::U8, &[1, 2]);
        let b: ListVal = a.to_vec().into();
        assert_ne!(a.fixed_tag(), b.fixed_tag());
        assert_eq!(a, b);
        assert_eq!(a.cmp(&b), std::cmp::Ordering::Equal);
        assert_eq!(a.partial_cmp(&b), Some(std::cmp::Ordering::Equal));
        assert_eq!(hash(&a), hash(&b));
        assert_eq!(format!("{a:?}"), format!("{b:?}"));
    }

    #[test]
    fn mutating_a_unique_suffix_window_resynchronizes_it() {
        let mut xs = tagged(IntWidth::U8, &[1, 2, 3]).tail_from(1);
        assert!(xs.is_unique());
        xs[0] = Val::Unit;
        assert_eq!(xs.to_vec(), [Val::Unit, int(IntWidth::U8, 3)]);
    }

    #[test]
    fn move_permission_belongs_to_one_binding() {
        let mut env = Env::new();
        env.allow_move(0);
        env.insert_with_node(0, Val::Bool(true), Some(7));
        assert_eq!(env.read(0), Some(Val::Bool(true)));
        assert_eq!(env.read(0), Some(Val::Bool(true)));
        env.allow_move(0);
        env.scoped(|e| {
            e.insert(0, Val::None);
            assert_eq!(e.read(0), Some(Val::None));
            assert_eq!(e.read(0), Some(Val::None));
        });
        assert_eq!(env.read(0), Some(Val::Bool(true)));
        assert_eq!(env.get(0), Some(&Val::Unit));
        assert_eq!(env.get_node_id(0), Some(7));
        assert_eq!(env.read(1), None);
    }
}

#[cfg(test)]
mod tests;
