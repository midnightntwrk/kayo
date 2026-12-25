//! Guard constants of a sealed Core-IR program and deterministic value generation for its types.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;
use std::sync::Arc;

use kayo_native_rt::{KayoF32, KayoF64, KayoInt};

use super::{Val, check_runtime_state_set};
use crate::lang::builtin::BuiltinOp;
use crate::lang::core_ir::{
    AdmittedStates, BinaryMode, BitField, CoreProgram, CoreTy, CtorOwner, Expr, FieldDecl, FieldPat, FloatWidth,
    IntWidth, Pat, QueryClause, StatePat, TypeExpr, VariantKind, WhereClause, for_each_child,
};
use crate::lang::resolve::member_type;
use crate::lang::u256::KayoU256;

/// Constants that guards of a program compare against, by type.
///
/// Guards are `if` and `assert` conditions, comparisons and patterns.
/// Each integer constant is stored with its two neighbors that fit the width.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct GuardDict {
    /// `Bool` constants.
    pub bool: BTreeSet<bool>,
    /// `U8` constants.
    pub u8: BTreeSet<u8>,
    /// `U16` constants.
    pub u16: BTreeSet<u16>,
    /// `U32` constants.
    pub u32: BTreeSet<u32>,
    /// `U64` constants.
    pub u64: BTreeSet<u64>,
    /// `I64` constants.
    pub i64: BTreeSet<i64>,
    /// `U256` constants.
    pub u256: BTreeSet<KayoU256>,
    /// Unbounded `Int` constants.
    pub int: BTreeSet<KayoInt>,
    /// `Str` constants.
    pub string: BTreeSet<String>,
    /// Characters of the `Str` constants.
    pub char: BTreeSet<char>,
    /// `Bytes` constants.
    pub bytes: BTreeSet<Vec<u8>>,
}

impl GuardDict {
    /// Collects the guard constants of every expression and rule pattern of `core`.
    #[must_use]
    pub fn from_core(core: &CoreProgram) -> Self {
        let mut walk = GuardWalk {
            core,
            dict: Self::default(),
            consts: BTreeSet::new(),
        };
        core.for_each_expr(|e| walk.guards(e));
        for m in &core.machines {
            for r in &m.rules {
                for d in &r.diffs {
                    let ty = m.tapes.iter().find(|t| t.name == d.tape).map(|t| &t.ty);
                    walk.pattern(&d.pat, ty);
                }
                match r.state_trans.as_ref().map(|t| &t.from) {
                    Some(StatePat::Tuple(state, args)) => {
                        walk.ctor_args(&m.name, CtorOwner::MachineState, state, args, None);
                    }
                    Some(StatePat::Struct(state, fields)) => {
                        walk.ctor_fields(&m.name, CtorOwner::MachineState, state, fields, None);
                    }
                    Some(StatePat::Unit(_)) | None => {}
                }
                for clause in &r.where_clauses {
                    if let WhereClause::Let(pat, value) = clause {
                        walk.pattern(pat, type_expr(value.ty()).as_ref());
                    }
                }
            }
        }
        walk.dict
    }

    /// Adds `n` and its neighbors that fit `width`.
    pub fn add_int(&mut self, width: IntWidth, n: &KayoInt) {
        for delta in [-1_i64, 0, 1] {
            let n = n.clone() + KayoInt::from(delta);
            match width {
                IntWidth::U8 => self.u8.extend(u8::try_from(n)),
                IntWidth::U16 => self.u16.extend(u16::try_from(n)),
                IntWidth::U32 => self.u32.extend(u32::try_from(n)),
                IntWidth::U64 => self.u64.extend(u64::try_from(n)),
                IntWidth::I64 => self.i64.extend(i64::try_from(n)),
                IntWidth::U256 => self.u256.extend(n.checked_words().map(KayoU256)),
                IntWidth::Int => {
                    self.int.insert(n);
                }
            }
        }
    }

    /// Adds `s` and its characters.
    pub fn add_str(&mut self, s: &str) {
        self.string.insert(s.to_owned());
        self.char.extend(s.chars());
    }

    /// Integer constants stored for `width`, in ascending order.
    #[must_use]
    pub fn ints(&self, width: IntWidth) -> Vec<KayoInt> {
        fn all<T: Copy + Into<KayoInt>>(set: &BTreeSet<T>) -> Vec<KayoInt> {
            set.iter().map(|n| (*n).into()).collect()
        }
        match width {
            IntWidth::U8 => all(&self.u8),
            IntWidth::U16 => all(&self.u16),
            IntWidth::U32 => all(&self.u32),
            IntWidth::U64 => all(&self.u64),
            IntWidth::I64 => all(&self.i64),
            IntWidth::U256 => self.u256.iter().map(|n| KayoInt::from_words(n.0)).collect(),
            IntWidth::Int => self.int.iter().cloned().collect(),
        }
    }
}

struct GuardWalk<'a> {
    core: &'a CoreProgram,
    dict: GuardDict,
    consts: BTreeSet<String>,
}

impl<'a> GuardWalk<'a> {
    fn guards(&mut self, e: &Expr) {
        match e {
            Expr::If { cond, .. } | Expr::Assert { cond, .. } => self.literals(cond),
            Expr::Binary {
                mode: BinaryMode::Comparison,
                lhs,
                rhs,
                ..
            } => {
                self.literals(lhs);
                self.literals(rhs);
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                let ty = type_expr(scrutinee.ty());
                for (pat, _) in arms {
                    self.pattern(pat, ty.as_ref());
                }
            }
            Expr::IsPat {
                expr: value, pat, ..
            }
            | Expr::Let { value, pat, .. } => self.pattern(pat, type_expr(value.ty()).as_ref()),
            Expr::TemporalMatch { clauses, .. } => {
                for clause in clauses {
                    if let QueryClause::Let(pat, value) = clause {
                        self.pattern(pat, type_expr(value.ty()).as_ref());
                    }
                }
            }
            _ => {}
        }
        for_each_child(e, &mut |child| self.guards(child));
    }

    fn literals(&mut self, e: &Expr) {
        match e {
            Expr::Int(n, ty) => self.dict.add_int(int_width(ty), &KayoInt::Small(*n)),
            Expr::BigInt(digits, ty) => {
                if let Some(n) = KayoInt::from_signed_decimal(digits) {
                    self.dict.add_int(int_width(ty), &n);
                }
            }
            Expr::Bool(b, _) => {
                self.dict.bool.insert(*b);
            }
            Expr::Str(s, _) => self.dict.add_str(s),
            Expr::Const(name, _) => {
                if self.consts.insert(name.clone())
                    && let Some(c) = self.core.consts.iter().find(|c| c.name == *name)
                {
                    self.literals(&c.value);
                }
            }
            Expr::QualCall { builtin, args, .. } => {
                self.dict
                    .bytes
                    .extend(bytes_literal(*builtin, args.as_deref().unwrap_or_default()));
            }
            _ => {}
        }
        for_each_child(e, &mut |child| self.literals(child));
    }

    #[deny(clippy::wildcard_enum_match_arm)]
    fn pattern(&mut self, pat: &Pat, ty: Option<&TypeExpr>) {
        match pat {
            Pat::Int(n) => {
                let width = ty.map_or(IntWidth::Int, IntWidth::from_type);
                self.dict.add_int(width, &KayoInt::Small(*n));
            }
            Pat::BigZ(n) => self.dict.add_int(IntWidth::Int, n),
            Pat::U256(n) => self.dict.add_int(IntWidth::U256, &KayoInt::from_words(n.0)),
            Pat::Bool(b) => {
                self.dict.bool.insert(*b);
            }
            Pat::Str(s) => self.dict.add_str(s),
            Pat::Bits(fields) => {
                let width = ty.map_or(IntWidth::Int, IntWidth::from_type);
                for n in bits_bounds(fields).into_iter().flatten() {
                    self.dict.add_int(width, &KayoInt::Small(n));
                }
            }
            Pat::At(_, p) => self.pattern(p, ty),
            Pat::Or(a, b) => {
                self.pattern(a, ty);
                self.pattern(b, ty);
            }
            Pat::Some(p) => {
                let inner = match ty {
                    Some(TypeExpr::Option(t)) => Some(&**t),
                    _ => None,
                };
                self.pattern(p, inner);
            }
            Pat::Ok(p) | Pat::Err(p) => {
                let inner = match (ty, pat) {
                    (Some(TypeExpr::Result(t, _)), Pat::Ok(_))
                    | (Some(TypeExpr::Result(_, t)), _) => Some(&**t),
                    _ => None,
                };
                self.pattern(p, inner);
            }
            Pat::Tuple(a, b) => {
                let (left, right) = match ty {
                    Some(TypeExpr::Tuple(l, r, _)) => (Some(&**l), Some(&**r)),
                    _ => (None, None),
                };
                self.pattern(a, left);
                self.pattern(b, right);
            }
            Pat::ListSingle(p) => self.pattern(p, list_item(ty)),
            Pat::ListCons { head, tail } => {
                self.pattern(head, list_item(ty));
                self.pattern(tail, ty);
            }
            Pat::Ctor {
                enum_name,
                owner,
                variant,
                args,
            } => self.ctor_args(enum_name, *owner, variant, args, ty),
            Pat::CtorStruct {
                enum_name,
                owner,
                variant,
                fields,
            } => self.ctor_fields(enum_name, *owner, variant, fields, ty),
            Pat::Struct { name, fields } => {
                let name = name.as_deref().or(match ty {
                    Some(TypeExpr::Named(n, _)) => Some(n),
                    _ => None,
                });
                let decl = self
                    .core
                    .structs
                    .iter()
                    .find(|s| Some(s.name.as_str()) == name);
                let (decls, params) =
                    decl.map_or((&[][..], Vec::new()), |s| (&s.fields[..], s.generic_param_names()));
                self.fields(fields, decls, &params, ty);
            }
            Pat::Wild
            | Pat::Float(..)
            | Pat::Bind(_)
            | Pat::EqVar(_)
            | Pat::None
            | Pat::ListEmpty => {}
        }
    }

    fn variant(
        &self,
        owner: &str,
        kind: CtorOwner,
        variant: &str,
    ) -> Option<(&'a VariantKind, Vec<String>)> {
        let core = self.core;
        let (variants, params) = match kind {
            CtorOwner::Enum => {
                let e = core.enums.iter().find(|e| e.name == owner)?;
                (&e.variants, e.generic_param_names())
            }
            CtorOwner::MachineState => {
                let m = core.machines.iter().find(|m| m.name == owner)?;
                (&m.states, Vec::new())
            }
        };
        let v = variants.iter().find(|v| v.name == variant)?;
        Some((&v.kind, params))
    }

    fn ctor_args(
        &mut self,
        owner: &str,
        kind: CtorOwner,
        variant: &str,
        args: &[Pat],
        ty: Option<&TypeExpr>,
    ) {
        let (tys, params) = match self.variant(owner, kind, variant) {
            Some((VariantKind::Tuple(tys), params)) => (&tys[..], params),
            _ => (&[][..], Vec::new()),
        };
        for (i, arg) in args.iter().enumerate() {
            let member = tys.get(i).map(|t| member_type(t, &params, type_args(ty)));
            self.pattern(arg, member.as_ref());
        }
    }

    fn ctor_fields(
        &mut self,
        owner: &str,
        kind: CtorOwner,
        variant: &str,
        fields: &[FieldPat],
        ty: Option<&TypeExpr>,
    ) {
        let (decls, params) = match self.variant(owner, kind, variant) {
            Some((VariantKind::Struct(decls), params)) => (&decls[..], params),
            _ => (&[][..], Vec::new()),
        };
        self.fields(fields, decls, &params, ty);
    }

    fn fields(
        &mut self,
        fields: &[FieldPat],
        decls: &[FieldDecl],
        params: &[String],
        ty: Option<&TypeExpr>,
    ) {
        for field in fields {
            if let FieldPat::Named(name, pat) = field {
                let member = decls
                    .iter()
                    .find(|d| d.name == *name)
                    .map(|d| member_type(&d.ty, params, type_args(ty)));
                self.pattern(pat, member.as_ref());
            }
        }
    }
}

fn int_width(ty: &CoreTy) -> IntWidth {
    match ty {
        CoreTy::Int(w) => *w,
        _ => IntWidth::Int,
    }
}

fn list_item(ty: Option<&TypeExpr>) -> Option<&TypeExpr> {
    match ty {
        Some(TypeExpr::List(t)) => Some(t),
        _ => None,
    }
}

fn type_args(ty: Option<&TypeExpr>) -> &[TypeExpr] {
    match ty {
        Some(TypeExpr::Named(_, args)) => args,
        _ => &[],
    }
}

fn bytes_literal(builtin: Option<BuiltinOp>, args: &[Expr]) -> Option<Vec<u8>> {
    let items = match (builtin?, args) {
        (BuiltinOp::BytesEmpty, []) => &[],
        (BuiltinOp::BytesFromU8, items) => items,
        (BuiltinOp::BytesFromList, [Expr::List(items, _)]) => &items[..],
        _ => return None,
    };
    items
        .iter()
        .map(|item| match item {
            Expr::Int(n, _) => u8::try_from(*n).ok(),
            _ => None,
        })
        .collect()
}

/// Smallest and largest integer that `bits![...]` matches.
fn bits_bounds(fields: &[BitField]) -> Option<[i128; 2]> {
    fields.iter().try_fold([0, 0], |[lo, hi], field| {
        let (width, low, high) = match field {
            BitField::Lit { value, width } => (*width, *value, *value),
            BitField::Var { width, .. } => (*width, 0, 1_i128.checked_shl(*width)?.checked_sub(1)?),
        };
        let scale = 1_i128.checked_shl(width)?;
        Some([
            i128::checked_mul(lo, scale)?.checked_add(low)?,
            i128::checked_mul(hi, scale)?.checked_add(high)?,
        ])
    })
}

/// Surface spelling of a checked type; `None` for machine observations.
fn type_expr(ty: &CoreTy) -> Option<TypeExpr> {
    let boxed = |t: &CoreTy| type_expr(t).map(Box::new);
    Some(match ty {
        CoreTy::Unit => TypeExpr::Unit,
        CoreTy::Bool => TypeExpr::Bool,
        CoreTy::Str => TypeExpr::Str,
        CoreTy::Bytes => TypeExpr::Bytes,
        CoreTy::Int(w) => w.to_type_expr(),
        CoreTy::Float(w) => w.to_type_expr(),
        CoreTy::Pair(a, b) => TypeExpr::Tuple(boxed(a)?, boxed(b)?, false),
        CoreTy::List(t) => TypeExpr::List(boxed(t)?),
        CoreTy::Option(t) => TypeExpr::Option(boxed(t)?),
        CoreTy::Result(a, b) => TypeExpr::Result(boxed(a)?, boxed(b)?),
        CoreTy::Map(a, b) => TypeExpr::Map(boxed(a)?, boxed(b)?),
        CoreTy::Set(t) => TypeExpr::Set(boxed(t)?),
        CoreTy::Struct(name, args) | CoreTy::Enum(name, args) => TypeExpr::Named(
            name.clone(),
            args.iter().map(type_expr).collect::<Option<_>>()?,
        ),
        CoreTy::MachineState(m) => TypeExpr::Named(m.name.clone(), Vec::new()),
        CoreTy::TypeParam(name) => TypeExpr::Named(name.clone(), Vec::new()),
        CoreTy::Nat(e) => TypeExpr::ConstNat(e.clone()),
        CoreTy::Trace(_) | CoreTy::Step(_) | CoreTy::Tapes(_) => return None,
    })
}

const FIELD_SAMPLES: usize = 8;
const COLLECTION_ITEMS: usize = 3;
const PRODUCT_LIMIT: usize = 1 << 16;

#[derive(Clone, Copy)]
enum Mode {
    Exhaustive,
    Sample(usize),
}

type FieldSamples = HashMap<(TypeExpr, usize), Rc<[Val]>>;

/// Deterministic generator of the values of Core-IR types, seeded by a [`GuardDict`].
pub struct TypeGen<'a> {
    core: &'a CoreProgram,
    guards: GuardDict,
    fields: RefCell<FieldSamples>,
}

impl<'a> TypeGen<'a> {
    /// Generator seeded by the guard constants of `core`.
    #[must_use]
    pub fn new(core: &'a CoreProgram) -> Self {
        Self::with_guards(core, GuardDict::from_core(core))
    }

    /// Generator seeded by `guards`.
    #[must_use]
    pub fn with_guards(core: &'a CoreProgram, guards: GuardDict) -> Self {
        Self {
            core,
            guards,
            fields: RefCell::default(),
        }
    }

    /// Up to `cap` distinct values of `ty` that nest at most `depth` levels.
    ///
    /// The result is empty when `ty` has no value within `depth`.
    #[must_use]
    pub fn samples(&self, ty: &TypeExpr, depth: usize, cap: usize) -> Vec<Val> {
        self.values(ty, depth, Mode::Sample(cap))
            .unwrap_or_default()
    }

    /// Every value of `ty`, or `None` when `ty` is unbounded or too large to enumerate.
    #[must_use]
    pub fn exhaustive(&self, ty: &TypeExpr) -> Option<Vec<Val>> {
        let depth = self.core.enums.len() + self.core.structs.len() + 8;
        self.values(ty, depth, Mode::Exhaustive)
    }

    fn child(&self, ty: &TypeExpr, depth: usize, mode: Mode) -> Option<Rc<[Val]>> {
        let depth = match (depth.checked_sub(1), mode) {
            (Some(depth), Mode::Exhaustive) => {
                return self.values(ty, depth, mode).map(Into::into);
            }
            (None, Mode::Exhaustive) => return None,
            (None, Mode::Sample(_)) => return Some(Rc::from([])),
            (Some(depth), Mode::Sample(_)) => depth,
        };
        let key = (ty.clone(), depth);
        if let Some(hit) = self.fields.borrow().get(&key) {
            return Some(Rc::clone(hit));
        }
        let values: Rc<[Val]> = self.samples(ty, depth, FIELD_SAMPLES).into();
        self.fields.borrow_mut().insert(key, Rc::clone(&values));
        Some(values)
    }

    fn rows<'t>(
        &self,
        tys: impl IntoIterator<Item = &'t TypeExpr>,
        depth: usize,
        mode: Mode,
    ) -> Option<Vec<Vec<Val>>> {
        let columns = tys
            .into_iter()
            .map(|t| self.child(t, depth, mode))
            .collect::<Option<Vec<_>>>()?;
        product(&columns, mode)
    }

    #[deny(clippy::wildcard_enum_match_arm)]
    fn values(&self, ty: &TypeExpr, depth: usize, mode: Mode) -> Option<Vec<Val>> {
        let groups = match (ty, mode) {
            (TypeExpr::Unit, _) => vec![vec![Val::Unit]],
            (TypeExpr::Bool, _) => vec![vec![Val::Bool(false), Val::Bool(true)]],
            (TypeExpr::U8 | TypeExpr::U16, Mode::Exhaustive) => {
                let width = IntWidth::from_type(ty);
                let end = 1_i128 << width.bit_width()?;
                vec![(0..end).map(|n| Val::Int(width, n)).collect()]
            }
            (TypeExpr::Option(t), _) => {
                let some = self.child(t, depth, mode)?;
                vec![vec![Val::None], wrap(&some, Val::Some)]
            }
            (TypeExpr::Result(t, e), _) => {
                let ok = self.child(t, depth, mode)?;
                let err = self.child(e, depth, mode)?;
                vec![wrap(&ok, Val::Ok), wrap(&err, Val::Err)]
            }
            (TypeExpr::Tuple(a, b, _), _) => {
                let pairs = pairs(self.rows([&**a, &**b], depth, mode)?);
                vec![
                    pairs
                        .map(|(a, b)| Val::Tuple(Box::new(a), Box::new(b)))
                        .collect(),
                ]
            }
            (TypeExpr::Named(name, args), _) => self.named(name, args, depth, mode)?,
            (TypeExpr::MachineStates(machine, states), _) => {
                self.in_states(machine, states, depth, mode)?
            }
            (_, Mode::Exhaustive) => return None,
            (
                TypeExpr::U8
                | TypeExpr::U16
                | TypeExpr::U32
                | TypeExpr::U64
                | TypeExpr::I64
                | TypeExpr::U256
                | TypeExpr::Int,
                Mode::Sample(_),
            ) => self.ints(IntWidth::from_type(ty)),
            (TypeExpr::F32, Mode::Sample(_)) => vec![floats(FloatWidth::F32)],
            (TypeExpr::F64, Mode::Sample(_)) => vec![floats(FloatWidth::F64)],
            (TypeExpr::Str, Mode::Sample(_)) => {
                let text = |s: &str| Val::str(s);
                vec![
                    ["a", "", "λ"].map(text).to_vec(),
                    self.guards.string.iter().map(|s| text(s)).collect(),
                    self.guards
                        .char
                        .iter()
                        .map(|c| Val::str(c.to_string()))
                        .collect(),
                ]
            }
            (TypeExpr::Bytes, Mode::Sample(_)) => {
                let bytes = |b: &[u8]| Val::Bytes(Arc::new(b.to_vec()));
                vec![
                    [&b""[..], b"A", b"AB"].map(bytes).to_vec(),
                    self.guards.bytes.iter().map(|b| bytes(b)).collect(),
                    self.guards.u8.iter().map(|b| bytes(&[*b])).collect(),
                ]
            }
            (TypeExpr::List(t), Mode::Sample(_)) => {
                collections(&self.child(t, depth, mode)?, |xs| {
                    Val::List(xs.to_vec().into())
                })
            }
            (TypeExpr::Set(t), Mode::Sample(_)) => {
                collections(&self.child(t, depth, mode)?, |xs| {
                    Val::set(xs.iter().cloned().collect())
                })
            }
            (TypeExpr::Map(k, v), Mode::Sample(_)) => {
                let entries: Vec<_> = pairs(self.rows([&**k, &**v], depth, mode)?).collect();
                collections(&entries, |xs| {
                    Val::Map(Arc::new(xs.iter().cloned().collect()))
                })
            }
            (
                TypeExpr::Trace(_)
                | TypeExpr::Pool(_)
                | TypeExpr::ConstNat(_),
                Mode::Sample(_),
            ) => vec![],
        };
        Some(match mode {
            Mode::Exhaustive => groups.concat(),
            Mode::Sample(cap) => interleave(groups, cap),
        })
    }

    /// Values of `machine` in one of `states`.
    fn in_states(
        &self,
        machine: &TypeExpr,
        states: &AdmittedStates,
        depth: usize,
        mode: Mode,
    ) -> Option<Vec<Vec<Val>>> {
        let ty = TypeExpr::MachineStates(Box::new(machine.clone()), states.clone());
        let decl = match machine {
            TypeExpr::Named(name, _) => self.core.structs.iter().find(|s| s.name == *name),
            _ => None,
        };
        let Some(decl) = decl else {
            return matches!(mode, Mode::Sample(_)).then(Vec::new);
        };
        // The state column has only the admitted states, so a sample does not spend its rows on
        // values that the check below rejects.
        let column = |field: &FieldDecl| -> Option<Rc<[Val]>> {
            let values = self.child(&field.ty, depth, mode)?;
            if field.name != "__state" || states.is_empty() {
                return Some(values);
            }
            let TypeExpr::Named(state_enum, args) = &field.ty else {
                return Some(values);
            };
            let Some(depth) = depth.checked_sub(1) else {
                return Some(values);
            };
            let variants = self.named(state_enum, args, depth, mode)?;
            let admitted = |group: &Vec<Val>| {
                let state = group.first().and_then(Val::variant_path);
                state.is_some_and(|(_, state)| states.contains(state))
            };
            let groups: Vec<_> = variants.into_iter().filter(admitted).collect();
            Some(match mode {
                Mode::Exhaustive => groups.concat().into(),
                Mode::Sample(_) => interleave(groups, FIELD_SAMPLES).into(),
            })
        };
        let columns = decl.fields.iter().map(column).collect::<Option<Vec<_>>>()?;
        let record = |row| decl.fields.iter().map(|f| f.name.clone()).zip(row).collect();
        let values = product(&columns, mode)?.into_iter();
        let values = values.map(|row| Val::structure(&decl.name, record(row)));
        let admitted = |v: &Val| check_runtime_state_set(v, &ty, self.core).is_ok();
        Some(vec![values.filter(admitted).collect()])
    }

    fn named(
        &self,
        name: &str,
        args: &[TypeExpr],
        depth: usize,
        mode: Mode,
    ) -> Option<Vec<Vec<Val>>> {
        let rows = |tys: Vec<&TypeExpr>, params: &[String]| {
            let tys: Vec<_> = tys.iter().map(|t| member_type(t, params, args)).collect();
            self.rows(&tys, depth, mode)
        };
        let records = |fields: &[FieldDecl], params: &[String]| {
            let rows = rows(fields.iter().map(|f| &f.ty).collect(), params)?;
            let record = |row| fields.iter().map(|f| f.name.clone()).zip(row).collect();
            Some(rows.into_iter().map(record).collect::<Vec<BTreeMap<_, _>>>())
        };
        if let Some(s) = self.core.structs.iter().find(|s| s.name == name) {
            let values = records(&s.fields, &s.generic_param_names())?.into_iter();
            return Some(vec![
                values.map(|r| Val::structure(name, r)).collect(),
            ]);
        }
        let Some(e) = self.core.enums.iter().find(|e| e.name == name) else {
            return match mode {
                Mode::Exhaustive => None,
                Mode::Sample(_) => Some(vec![]),
            };
        };
        e.variants
            .iter()
            .map(|v| {
                let ctor = |row| Val::ctor(name, v.name.clone(), row);
                Some(match &v.kind {
                    VariantKind::Unit => vec![ctor(vec![])],
                    VariantKind::Tuple(tys) => rows(tys.iter().collect(), &e.generic_param_names())?
                        .into_iter()
                        .map(ctor)
                        .collect(),
                    VariantKind::Struct(fields) => records(fields, &e.generic_param_names())?
                        .into_iter()
                        .map(|r| Val::ctor_struct(name, v.name.clone(), r))
                        .collect(),
                })
            })
            .collect()
    }

    fn ints(&self, width: IntWidth) -> Vec<Vec<Val>> {
        let pow2 = |bits: u32| (0..bits).fold(KayoInt::from(1_u8), |n, _| n.clone() + n);
        let small = |n: i64| KayoInt::from(n);
        let mut common = vec![small(0), small(1), small(2)];
        common.extend(match width {
            IntWidth::Int => vec![small(-1), pow2(64), pow2(128), -pow2(128)],
            IntWidth::I64 => vec![small(-1), small(i64::MAX), small(i64::MIN)],
            IntWidth::U256 => vec![pow2(128), KayoInt::from_words(KayoU256::MAX.0)],
            IntWidth::U8 | IntWidth::U16 | IntWidth::U32 | IntWidth::U64 => {
                let bits = width.bit_width().unwrap_or_default();
                vec![pow2(bits) + small(-1)]
            }
        });
        [common, self.guards.ints(width)]
            .into_iter()
            .map(|ns| ns.into_iter().filter_map(|n| int_val(width, n)).collect())
            .collect()
    }
}

fn int_val(width: IntWidth, n: KayoInt) -> Option<Val> {
    Some(match width {
        IntWidth::Int => Val::Z(n),
        IntWidth::U256 => Val::U256(KayoU256(n.checked_words()?)),
        IntWidth::U8 | IntWidth::U16 | IntWidth::U32 | IntWidth::U64 | IntWidth::I64 => {
            Val::Int(width, i128::try_from(n).ok()?)
        }
    })
}

fn floats(width: FloatWidth) -> Vec<Val> {
    match width {
        FloatWidth::F32 => [0.0_f32, -0.0, 1.0, -1.0, f32::NAN, f32::INFINITY, f32::NEG_INFINITY]
            .map(|x| Val::F32(KayoF32::from_bits(x.to_bits())))
            .to_vec(),
        FloatWidth::F64 => [0.0_f64, -0.0, 1.0, -1.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY]
            .map(|x| Val::F64(KayoF64::from_bits(x.to_bits())))
            .to_vec(),
    }
}

fn wrap(values: &[Val], ctor: fn(Box<Val>) -> Val) -> Vec<Val> {
    values.iter().map(|v| ctor(Box::new(v.clone()))).collect()
}

fn pairs(rows: Vec<Vec<Val>>) -> impl Iterator<Item = (Val, Val)> {
    rows.into_iter().filter_map(|row| {
        let [a, b] = <[Val; 2]>::try_from(row).ok()?;
        Some((a, b))
    })
}

/// The empty collection, one collection per item, and one with several items.
fn collections<T>(items: &[T], build: impl Fn(&[T]) -> Val) -> Vec<Vec<Val>> {
    vec![
        vec![build(&[])],
        items.chunks(1).map(&build).collect(),
        vec![build(&items[..items.len().min(COLLECTION_ITEMS)])],
    ]
}

/// First `cap` distinct values, taking one from each group in turn.
fn interleave(groups: Vec<Vec<Val>>, cap: usize) -> Vec<Val> {
    let mut groups: Vec<_> = groups.into_iter().map(Vec::into_iter).collect();
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    while !groups.is_empty() {
        groups.retain_mut(|group| {
            let Some(v) = group.next() else {
                return false;
            };
            if out.len() < cap && seen.insert(v.clone()) {
                out.push(v);
            }
            out.len() < cap
        });
    }
    out
}

/// Position in column `c` of row `k` of a sample over columns of at most `widest` items.
///
/// Each column is a permutation of `0..widest`, so the first `widest` rows cover every item.
/// From three items up, the first two columns differ in some rows, and from four items up they
/// are equal in the even rows.
const fn covering_index(widest: usize, k: usize, c: usize) -> usize {
    let odd = widest / 2;
    if k % 2 == 1 {
        2 * ((k / 2 + c) % odd) + 1
    } else {
        let shift = match c.checked_div(odd) {
            Some(shift) => shift,
            None => 0,
        };
        2 * ((k / 2 + shift) % widest.div_ceil(2))
    }
}

/// Cartesian product of `columns`; a sample covers every item of every column, with equal and
/// unequal positions, before it combines them in lexicographic order.
fn product(columns: &[Rc<[Val]>], mode: Mode) -> Option<Vec<Vec<Val>>> {
    let total = columns
        .iter()
        .try_fold(1_usize, |n, c| n.checked_mul(c.len()));
    let lexicographic = |mut k: usize| {
        let mut row: Vec<usize> = columns
            .iter()
            .rev()
            .map(|c| {
                let i = k % c.len();
                k /= c.len();
                i
            })
            .collect();
        row.reverse();
        row
    };
    let pick = |row: Vec<usize>| -> Vec<Val> {
        columns.iter().zip(row).map(|(c, i)| c[i].clone()).collect()
    };
    match mode {
        Mode::Exhaustive => {
            let total = total.filter(|n| *n <= PRODUCT_LIMIT)?;
            Some((0..total).map(lexicographic).map(pick).collect())
        }
        Mode::Sample(cap) => {
            let total = total.unwrap_or(usize::MAX);
            if total == 0 {
                return Some(vec![]);
            }
            let widest = columns.iter().map(|c| c.len()).max().unwrap_or(0);
            let row = |index: &dyn Fn(usize) -> usize| -> Vec<usize> {
                let positions = columns.iter().enumerate();
                positions.map(|(c, items)| index(c) % items.len()).collect()
            };
            let covering = (0..widest).map(|k| row(&|c| covering_index(widest, k, c)));
            let shifted = (0..widest).map(|k| row(&|c| k + c));
            let mut seen = BTreeSet::new();
            Some(
                covering
                    .chain(shifted)
                    .chain((0..total).map(lexicographic))
                    .filter(|row: &Vec<usize>| seen.insert(row.clone()))
                    .take(cap.min(total))
                    .map(pick)
                    .collect(),
            )
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::lang::val::{CtorStructVal, CtorVal, StructVal};
    use super::*;

    fn elaborate(src: &str) -> CoreProgram {
        crate::lang::elaborate_spec(src).expect("elaborate")
    }

    fn named(name: &str) -> TypeExpr {
        TypeExpr::Named(name.to_owned(), vec![])
    }

    const GUARDS: &str = r#"
enum Cmd { Put(U16, Str), Move { to: I64 }, Nop }
struct Point { x: U32, y: Option<U8> }
const LIMIT: U64 = 9223372036854775809;
fn wide(x: U256) -> Bool { x == 340282366920938463463374607431768211456 }
fn huge(x: Int) -> Bool { x < 340282366920938463463374607431768211456 }
fn limit(x: U64) -> Bool { x < LIMIT }
fn signed(x: I64) -> Bool { if (x < -5) { true } else { false } }
fn flag(x: Bool) -> Bool { x == true }
fn wire(x: Bytes) -> Bool { x == Bytes::from_list([202, 254]) }
fn cmd(c: Cmd) -> Int {
    match (c) {
        Cmd::Put(700, "λq") => 1,
        Cmd::Move { to: 40 } => 2,
        _ => 123456,
    }
}
fn point(p: Point) -> Bool { p is Point { x: 70000, y: Option::Some(9) } }
machine M { tapes { pc: U16, } rule go { pc: 500 => 0, } }
"#;

    #[test]
    fn guard_dict_collects_typed_constants_from_core_ir() {
        let d = GuardDict::from_core(&elaborate(GUARDS));
        let two_128 = KayoU256([0, 0, 1, 0]);
        assert_eq!(
            d.u256.iter().copied().collect::<Vec<_>>(),
            [
                KayoU256([u64::MAX, u64::MAX, 0, 0]),
                two_128,
                KayoU256([1, 0, 1, 0])
            ]
        );
        assert!(d.int.contains(&KayoInt::from_words(two_128.0)));
        assert_eq!(d.u64, BTreeSet::from([1 << 63, (1 << 63) + 1, (1 << 63) + 2]));
        assert_eq!(d.i64, BTreeSet::from([-6, -5, -4, 39, 40, 41]));
        assert_eq!(d.u16, BTreeSet::from([499, 500, 501, 699, 700, 701]));
        assert_eq!(d.u32, BTreeSet::from([69_999, 70_000, 70_001]));
        assert!(d.u8.is_superset(&BTreeSet::from([8, 9, 10])));
        assert_eq!(d.string, BTreeSet::from(["λq".to_owned()]));
        assert_eq!(d.char, BTreeSet::from(['q', 'λ']));
        assert_eq!(d.bytes, BTreeSet::from([vec![202, 254]]));
        assert!(d.bool.contains(&true));
    }

    #[test]
    fn guard_dict_ignores_results_and_keeps_patterns_out_of_int() {
        let d = GuardDict::from_core(&elaborate(GUARDS));
        assert!(!d.int.contains(&KayoInt::from(123_456)));
        assert!(!d.int.contains(&KayoInt::from(700)));
        assert!(!d.int.contains(&KayoInt::from(40)));
    }

    #[test]
    fn guard_dict_neighbors_stay_in_range() {
        let mut d = GuardDict::default();
        d.add_int(IntWidth::U8, &KayoInt::from(255));
        d.add_int(IntWidth::U256, &KayoInt::from_words(KayoU256::MAX.0));
        d.add_int(IntWidth::I64, &KayoInt::from(i64::MIN));
        assert_eq!(d.u8, BTreeSet::from([254, 255]));
        assert_eq!(d.u256.len(), 2);
        assert_eq!(d.i64, BTreeSet::from([i64::MIN, i64::MIN + 1]));
    }

    #[test]
    fn bits_pattern_bounds_cover_the_free_fields() {
        let core = elaborate(
            "fn hi(x: U8) -> U8 { match (x) { bits![2:2, lo:6] => lo, _ => 0 } }",
        );
        let d = GuardDict::from_core(&core);
        assert!(d.u8.is_superset(&BTreeSet::from([127, 128, 191, 192])));
    }

    fn inhabits(core: &CoreProgram, val: &Val, ty: &TypeExpr) -> bool {
        let all = |vs: &[Val], tys: &[TypeExpr]| {
            vs.len() == tys.len() && vs.iter().zip(tys).all(|(v, t)| inhabits(core, v, t))
        };
        let record = |rec: &BTreeMap<String, Val>, fields: &[FieldDecl]| {
            rec.len() == fields.len()
                && fields
                    .iter()
                    .all(|f| rec.get(&f.name).is_some_and(|v| inhabits(core, v, &f.ty)))
        };
        let variant = |enum_name: &str, var_name: &str| {
            let decl = core.enums.iter().find(|d| d.name == enum_name)?;
            decl.variants
                .iter()
                .find(|d| d.name == var_name)
                .map(|d| &d.kind)
        };
        match (val, ty) {
            (Val::Unit, TypeExpr::Unit)
            | (Val::Bool(_), TypeExpr::Bool)
            | (Val::Z(_), TypeExpr::Int)
            | (Val::U256(_), TypeExpr::U256)
            | (Val::F32(_), TypeExpr::F32)
            | (Val::F64(_), TypeExpr::F64)
            | (Val::Str(_), TypeExpr::Str)
            | (Val::Bytes(_), TypeExpr::Bytes)
            | (Val::None, TypeExpr::Option(_)) => true,
            (Val::Int(w, n), _) => {
                *w == IntWidth::from_type(ty)
                    && *w != IntWidth::Int
                    && crate::lang::val::mask_width(*w, *n) == *n
            }
            (Val::Some(v), TypeExpr::Option(t))
            | (Val::Ok(v), TypeExpr::Result(t, _))
            | (Val::Err(v), TypeExpr::Result(_, t)) => inhabits(core, v, t),
            (Val::Tuple(a, b), TypeExpr::Tuple(l, r, _)) => {
                inhabits(core, a, l) && inhabits(core, b, r)
            }
            (Val::List(xs), TypeExpr::List(t)) => xs.iter().all(|x| inhabits(core, x, t)),
            (Val::Set(xs), TypeExpr::Set(t)) => xs.iter().all(|x| inhabits(core, x, t)),
            (Val::Map(m), TypeExpr::Map(k, t)) => m
                .iter()
                .all(|(a, b)| inhabits(core, a, k) && inhabits(core, b, t)),
            (Val::Struct(sv), TypeExpr::Named(name, _)) => {
                let StructVal { name: n, fields: r } = &**sv;
                n == name
                    && core
                        .structs
                        .iter()
                        .any(|s| s.name == *n && record(r, &s.fields))
            }
            (Val::Ctor(cv), TypeExpr::Named(name, _)) => {
                let CtorVal { enum_name: e, variant: v, args } = &**cv;
                e == name
                    && match variant(e, v) {
                        Some(VariantKind::Unit) => args.is_empty(),
                        Some(VariantKind::Tuple(tys)) => all(args, tys),
                        _ => false,
                    }
            }
            (Val::CtorStruct(csv), TypeExpr::Named(name, _)) => {
                let CtorStructVal { enum_name: e, variant: v, fields: r } = &**csv;
                e == name
                    && matches!(variant(e, v), Some(VariantKind::Struct(fs)) if record(r, fs))
            }
            _ => false,
        }
    }

    #[test]
    fn a_state_set_restricts_the_generated_machine_values() {
        fn states(vals: &[Val]) -> BTreeSet<String> {
            let state = |v: &Val| match v {
                Val::Struct(s) => s.fields["__state"].variant_path().expect("state").1.to_owned(),
                other => panic!("{other:?} is not a machine value"),
            };
            vals.iter().map(state).collect()
        }
        let core = elaborate(
            "machine Conn {
                 tapes { b: Bool }
                 states { Closed, S1, S2, S3, S4, S5, S6, S7, S8, S9, Open }
                 rule open(): Closed -> Open { b: x => x }
             }
             machine Sw<T> { tapes { v: T } }
             fn any(c: Conn) -> Bool { c.b }
             fn open(c: Conn::Open) -> Bool { c.b }
             fn two(c: Conn::{Closed, Open}) -> Bool { c.b }
             fn nested(c: Option<Conn::Open>) -> Bool { true }
             fn arg(s: Sw<Conn::Closed>) -> Bool { true }",
        );
        let core = core.executable().expect("closed");
        let param = |f: &str| {
            let f = core.fns.iter().find(|d| d.name == f).expect("declared");
            f.params[0].ty.clone()
        };
        let types = TypeGen::new(core);
        let set = |names: &[&str]| names.iter().map(|s| (*s).to_owned()).collect::<BTreeSet<_>>();
        let all = types.exhaustive(&param("open")).expect("finite type");
        for vals in [types.samples(&param("open"), 4, 32), all] {
            assert_eq!(states(&vals), set(&["Open"]));
            assert_eq!(vals.len(), 2, "both values of the tape: {vals:?}");
        }
        assert_eq!(states(&types.samples(&param("two"), 4, 32)), set(&["Closed", "Open"]));
        assert!(states(&types.samples(&param("any"), 4, 32)).len() > 2);
        let nested: Vec<_> = (types.samples(&param("nested"), 5, 32).into_iter())
            .filter_map(|v| match v {
                Val::Some(v) => Some(*v),
                _ => None,
            })
            .collect();
        assert_eq!(states(&nested), set(&["Open"]));
        let args: Vec<_> = (types.samples(&param("arg"), 5, 32).into_iter())
            .map(|v| match v {
                Val::Struct(s) => s.fields["v"].clone(),
                other => panic!("{other:?}"),
            })
            .collect();
        assert_eq!(states(&args), set(&["Closed"]));
    }

    const TYPES: &str = "
struct Wide { a: U256, b: I64, c: Int, d: U64 }
struct Bag { m: Map<Str, U8>, s: Set<U16>, b: Bytes, l: List<Bool> }
struct Pair<T> { l: T, r: T }
enum Tree { Leaf, Node(Tree, Tree), Tag { w: Wide, r: Result<U32, Str> } }
fn pair(p: Pair<U8>) -> U8 { p.l }
";

    #[test]
    fn samples_are_distinct_deterministic_inhabitants() {
        let core = elaborate(TYPES);
        for name in ["Wide", "Bag", "Tree"] {
            let ty = named(name);
            let values = TypeGen::new(&core).samples(&ty, 4, 64);
            assert!(values.len() > 3, "{name}: {values:?}");
            assert!(values.len() <= 64);
            for v in &values {
                assert!(inhabits(&core, v, &ty), "{v:?} is not a {name}");
            }
            assert_eq!(values.iter().collect::<BTreeSet<_>>().len(), values.len());
            assert_eq!(values, TypeGen::new(&core).samples(&ty, 4, 64));
        }
        let trees = TypeGen::new(&core).samples(&named("Tree"), 4, 3);
        let shapes: Vec<_> = trees
            .iter()
            .map(|v| v.variant_path().map_or("", |(_, v)| v))
            .collect();
        assert_eq!(shapes, ["Leaf", "Node", "Tag"]);
    }

    #[test]
    fn nested_products_have_equal_and_unequal_fields_and_every_item() {
        let core = elaborate("struct P { a: Int, b: Int } fn p(x: P) -> Int { x.a }");
        let mut guards = GuardDict::default();
        guards.add_int(IntWidth::Int, &KayoInt::from(700));
        let generator = TypeGen::with_guards(&core, guards);
        let int = || Box::new(TypeExpr::Int);
        let items = generator.child(&TypeExpr::Int, 1, Mode::Sample(8)).expect("items");
        assert_eq!(items.len(), FIELD_SAMPLES);
        for ty in [TypeExpr::Tuple(int(), int(), false), named("P")] {
            let nested = generator.child(&ty, 2, Mode::Sample(64)).expect("samples");
            assert_eq!(nested.len(), FIELD_SAMPLES);
            let fields: Vec<(&Val, &Val)> = nested
                .iter()
                .map(|v| match v {
                    Val::Tuple(a, b) => (&**a, &**b),
                    Val::Struct(sv) => {
                        let r = &sv.fields;
                        (&r["a"], &r["b"])
                    }
                    v => panic!("not a product: {v:?}"),
                })
                .collect();
            assert!(fields.iter().any(|(a, b)| a != b), "{ty:?}: {fields:?}");
            assert!(fields.iter().any(|(a, b)| a == b), "{ty:?}: {fields:?}");
            for item in items.iter() {
                assert!(fields.iter().any(|(a, _)| *a == item), "{item:?}");
                assert!(fields.iter().any(|(_, b)| *b == item), "{item:?}");
            }
        }
    }

    #[test]
    fn product_samples_separate_every_pair_of_columns() {
        for (len, width) in [(2, 2), (3, 3), (4, 4), (7, 6), (8, 8), (8, 12)] {
            let items: Rc<[Val]> = (0..len).map(|n| Val::Int(IntWidth::U8, n)).collect();
            let columns = vec![items; width];
            let rows = product(&columns, Mode::Sample(FIELD_SAMPLES)).expect("rows");
            for a in 0..width {
                for b in 0..a {
                    assert!(rows.iter().any(|r| r[a] != r[b]), "{len} items, columns {b} and {a}");
                }
            }
        }
    }

    #[test]
    fn float_samples_include_signed_zeros_infinities_and_nan() {
        let core = elaborate(TYPES);
        let generator = TypeGen::new(&core);
        for depth in [0, 1] {
            let f64s = generator.samples(&TypeExpr::F64, depth, FIELD_SAMPLES);
            for x in [0.0, -0.0, 1.0, -1.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
                assert!(f64s.contains(&Val::F64(KayoF64::from_bits(x.to_bits()))), "{x}");
            }
            let f32s = generator.samples(&TypeExpr::F32, depth, FIELD_SAMPLES);
            for x in [0.0, -0.0, 1.0, -1.0, f32::NAN, f32::INFINITY, f32::NEG_INFINITY] {
                assert!(f32s.contains(&Val::F32(KayoF32::from_bits(x.to_bits()))), "{x}");
            }
        }
    }

    #[test]
    fn collections_have_non_empty_samples() {
        let core = elaborate(TYPES);
        let generator = TypeGen::new(&core);
        let u8s = || Box::new(TypeExpr::U8);
        let maps = generator.samples(&TypeExpr::Map(u8s(), u8s()), 1, 64);
        assert!(maps.iter().any(|v| matches!(v, Val::Map(m) if m.len() > 1)));
        let sets = generator.samples(&TypeExpr::Set(u8s()), 1, 64);
        assert!(sets.iter().any(|v| matches!(v, Val::Set(s) if s.len() > 1)));
        assert!(sets.contains(&Val::set(BTreeSet::new())));
    }

    #[test]
    fn guard_constants_seed_nested_samples() {
        let core = elaborate(TYPES);
        let mut guards = GuardDict::default();
        guards.add_int(IntWidth::U256, &KayoInt::from(987_654));
        guards.add_str("halt");
        guards.bytes.insert(vec![0xca, 0xfe]);
        let seeded = TypeGen::with_guards(&core, guards);
        let plain = TypeGen::with_guards(&core, GuardDict::default());
        let wide = Val::U256(KayoU256::from_u64(987_654));
        let has = |g: &TypeGen<'_>| {
            g.samples(&named("Wide"), 2, 32)
                .iter()
                .any(|v| matches!(v, Val::Struct(sv) if sv.fields["a"] == wide))
        };
        assert!(has(&seeded));
        assert!(!has(&plain));
        let strings = seeded.samples(&TypeExpr::Str, 0, 32);
        assert!(strings.contains(&Val::str("halt")));
        assert!(strings.contains(&Val::str("h")));
        assert!(
            seeded
                .samples(&TypeExpr::Bytes, 0, 32)
                .contains(&Val::Bytes(Arc::new(vec![0xca, 0xfe])))
        );
    }

    #[test]
    fn exhaustive_enumerates_finite_types_and_refuses_the_rest() {
        let core = elaborate(TYPES);
        let generator = TypeGen::new(&core);
        let flags = TypeExpr::Option(Box::new(TypeExpr::Bool));
        assert_eq!(generator.exhaustive(&flags).expect("finite").len(), 3);
        assert_eq!(generator.exhaustive(&TypeExpr::U8).expect("U8").len(), 256);
        let bytes = TypeExpr::Named("Pair".to_owned(), vec![TypeExpr::U8]);
        assert_eq!(generator.exhaustive(&bytes).expect("Pair<U8>").len(), 1 << 16);
        let wide = TypeExpr::Named("Pair".to_owned(), vec![TypeExpr::U16]);
        assert_eq!(generator.exhaustive(&wide), None);
        for ty in [TypeExpr::U32, TypeExpr::Str, named("Tree"), named("Wide")] {
            assert_eq!(generator.exhaustive(&ty), None, "{ty:?}");
        }
    }
}
