//! Lower checked declarations while the node identities in the type table are live.
#![expect(
    clippy::many_single_char_names,
    reason = "short names for terms and patterns in syntax-directed lowering"
)]
use super::{
    LangError, Span, ast as a,
    core_ir::{
        BinOp, BinaryMode, BitField, BuiltinOp, CalleeTarget, CoreConst, CoreGrammar,
        CoreGrammarRule, CoreMachine, CoreModule, CoreNonTerm, CoreProgram, CoreProgramData,
        CoreTape, CoreTy, CovSite, CtorOwner, ElseOrigin, EnumDecl, Expr, FieldDecl, FieldPat,
        FloatWidth,
        FnDecl, FnOrigin, CoreAbiRuleSig, CoreCrashClause, CoreGenericArg, CoreGenericParam, CoreLawGroup, CoreRefinement,
        MachineRef,
        CoreRelation, CoreUseLawGroup, CoreUsingLawGroup,
        GrammarItem, GrammarOp, HandleArm, HookBind, HookDecl, HookFnSig, IntWidth, LawBody,
        LawDecl, MappingArm, MappingDecl, MappingDir, OverlapSummary, Param, Pat, QualTarget,
        QueryClause, QueryDecl, RuleDecl, StatePat, StateTrans, StructDecl, TapeDiff, TestDecl,
        TryKind, TypeExpr, VarId, VariantDecl, VariantKind, WhereClause,
    },
    stage::StageGrammar,
    resolve::{NatBounds, nat_at_least},
    typed_ir::{
        Ty, TypeTable, TypedProgram, expr_id, instance_name, machine_of_pool_repr, machine_repr,
        machine_repr_name, mentioned_params, pool_repr_name,
    },
    usefulness::EnumSigs,
};
use CoreTy as T;
use a::{Expr as X, Pat as P, TopItem as I};
use std::collections::{BTreeMap, BTreeSet};

impl CoreTy {
    fn from_ty(t: &Ty) -> Self {
        let bx = |t: &Ty| Box::new(Self::from_ty(t));
        match t {
            Ty::Int(w) => Self::Int(*w),
            Ty::Float(w) => Self::Float(*w),
            Ty::Unit
            | Ty::Var(_)
            | Ty::Discarded
            | Ty::Update(..)
            | Ty::Fn(..)
            | Ty::Effect(_) => Self::Unit,
            Ty::Bool => Self::Bool,
            Ty::Str => Self::Str,
            Ty::Bytes => Self::Bytes,
            Ty::Tuple(xs) => xs
                .iter()
                .rev()
                .map(Self::from_ty)
                .reduce(|r, l| Self::Pair(l.into(), r.into()))
                .unwrap_or(Self::Unit),
            Ty::Option(x) => Self::Option(bx(x)),
            Ty::List(x) => Self::List(bx(x)),
            Ty::Set(x) => Self::Set(bx(x)),
            Ty::Map(k, v) => Self::Map(bx(k), bx(v)),
            Ty::Result(k, v) => Self::Result(bx(k), bx(v)),
            Ty::Struct(n, ts) => Self::Struct(n.clone(), ts.iter().map(Self::from_ty).collect()),
            Ty::Enum(n, ts) => Self::Enum(n.clone(), ts.iter().map(Self::from_ty).collect()),
            Ty::Trace(n, ts, _) => Self::Trace(machine_ref(n, ts)),
            Ty::Step(n, ts) => Self::Step(machine_ref(n, ts)),
            Ty::Tapes(n, ts) => Self::Tapes(machine_ref(n, ts)),
            Ty::Machine(n, ts, _) => Self::Struct(
                machine_repr(n, ts),
                mentioned_params(ts).iter().map(Self::from_ty).collect(),
            ),
            Ty::Pool(x) => {
                if let Ty::Machine(n, ts, _) = x.as_ref() {
                    Self::Struct(pool_repr_name(&instance_name(n, ts)), vec![])
                } else {
                    Self::Unit
                }
            }
            Ty::Cst(x) => Self::Struct("Cst".into(), vec![Self::from_ty(x)]),
            Ty::Param(n) => Self::TypeParam(n.clone()),
            // An index without a value in `i64` is refused with `const-nat-out-of-range`.
            Ty::Nat(n) => n.to_expr().map_or(Self::Unit, Self::Nat),
        }
    }
    #[doc(hidden)]
    #[must_use]
    pub fn repr(&self) -> Option<TypeExpr> {
        use TypeExpr as R;
        let bx = |t: &Self| t.repr().map(Box::new);
        let named = |n: String| R::Named(n, vec![]);
        Some(match self {
            T::Unit => R::Unit,
            T::Bool => R::Bool,
            T::Str => R::Str,
            T::Bytes => R::Bytes,
            T::Int(w) => Ty::Int(*w).surface(),
            T::Float(w) => w.to_type_expr(),
            T::Pair(a, b) => R::pair(bx(a)?, bx(b)?),
            T::List(a) => R::List(bx(a)?),
            T::Option(a) => R::Option(bx(a)?),
            T::Set(a) => R::Set(bx(a)?),
            T::Map(a, b) => R::Map(bx(a)?, bx(b)?),
            T::Result(a, b) => R::Result(bx(a)?, bx(b)?),
            T::Struct(n, ts) | T::Enum(n, ts) => {
                R::Named(n.clone(), ts.iter().map(Self::repr).collect::<Option<_>>()?)
            }
            T::Trace(m) => R::Trace(Box::new(named(m.name.clone()))),
            T::Step(m) => named(format!("{}__Step", m.name)),
            T::Tapes(m) => named(format!("{}Tapes", m.name)),
            T::MachineState(m) => named(format!("{}State", m.name)),
            T::TypeParam(n) => named(n.clone()),
            T::Nat(e) => R::ConstNat(e.clone()),
        })
    }
}
type Scope = BTreeMap<String, VarId>;

fn machine_ref(name: &str, args: &[Ty]) -> MachineRef {
    MachineRef {
        args: args.iter().map(generic_arg).collect(),
        ..MachineRef::plain(name.to_owned())
    }
}

fn generic_arg(t: &Ty) -> CoreGenericArg {
    match CoreTy::from_ty(t) {
        CoreTy::Nat(e) => CoreGenericArg::Nat(e),
        t => CoreGenericArg::Type(t),
    }
}

/// What an else twin shares with its source rule at clause `k`.
struct TwinCtx<'c> {
    m: &'c CoreMachine,
    r: &'c a::RuleDecl,
    k: usize,
    inputs: &'c BTreeMap<String, u32>,
    diffs: &'c [TapeDiff],
    from: Option<&'c StatePat>,
    prefix: &'c [WhereClause],
}

/// `Some(p)` / `Ok(p)` / `p` for the carrier a stripped top-level `?` unwrapped.
fn wrap_try_pat(p: Pat, wrap: Option<TryKind>) -> Pat {
    match wrap {
        Some(TryKind::Option) => Pat::Some(Box::new(p)),
        Some(TryKind::Result) => Pat::Ok(Box::new(p)),
        None => p,
    }
}

struct Lower<'a> {
    types: &'a TypeTable,
    enums: &'a EnumSigs,
    constants: &'a BTreeMap<&'a str, &'a TypeExpr>,
    const_tys: BTreeMap<&'a str, CoreTy>,
    functions: BTreeSet<&'a str>,
    queries: BTreeSet<&'a str>,
    laws: BTreeSet<&'a str>,
    effects: BTreeSet<&'a str>,
    effect_ops: BTreeMap<&'a str, BTreeSet<&'a str>>,
    current_effect: Option<&'a str>,
    machine_generics: &'a BTreeMap<&'a str, &'a [a::GenericParam]>,
    /// Const `Nat` parameters of the declaration being lowered.
    const_params: BTreeSet<&'a str>,
    grammars: BTreeSet<&'a str>,
    mappings: BTreeSet<&'a str>,
    alternatives: Scope,
    next: u32,
    fresh_counter: u32,
    error: Option<LangError>,
}
impl<'a> Lower<'a> {
    fn new(
        checked: &'a TypedProgram<'a>,
        enums: &'a EnumSigs,
        grammars: &'a [StageGrammar],
        mappings: &'a [a::MappingDecl],
    ) -> Self {
        Self {
            types: checked.types(),
            constants: &checked.decls.constants,
            const_tys: checked
                .program
                .items
                .iter()
                .filter_map(|item| match item {
                    I::Const { name, value, .. } => checked
                        .types()
                        .expr(value)
                        .map(|t| (name.as_str(), T::from_ty(t))),
                    _ => None,
                })
                .collect(),
            functions: checked.decls.functions.keys().copied().collect(),
            queries: checked.decls.queries.keys().copied().collect(),
            laws: checked
                .decls
                .laws
                .keys()
                .chain(checked.decls.relations.keys())
                .copied()
                .collect(),
            effects: checked.decls.effects.keys().copied().collect(),
            effect_ops: checked
                .decls
                .effects
                .iter()
                .map(|(&n, h)| (n, h.fns.iter().map(|f| f.name.as_str()).collect()))
                .collect(),
            current_effect: None,
            machine_generics: &checked.decls.machine_generics,
            const_params: BTreeSet::new(),
            grammars: grammars.iter().map(|g| g.name.as_str()).collect(),
            mappings: mappings.iter().map(|m| m.name.as_str()).collect(),
            enums,
            alternatives: Scope::new(),
            next: 0,
            fresh_counter: 0,
            error: None,
        }
    }

    fn enter_const_params(&mut self, params: &'a [a::GenericParam]) {
        self.const_params = params
            .iter()
            .filter(|p| matches!(p, a::GenericParam::ConstNat { .. }))
            .map(a::GenericParam::name)
            .collect();
    }

    fn resolve_callee(&mut self, callee: &str, span: Span) -> CalleeTarget {
        if callee == super::resolve::SPAN_OF {
            return CalleeTarget::Builtin(BuiltinOp::SpanOf);
        }
        for (suffix, dir) in [
            ("_encode", MappingDir::Encode),
            ("_decode", MappingDir::Decode),
        ] {
            if let Some(base) = callee.strip_suffix(suffix)
                && self.mappings.contains(base)
            {
                return CalleeTarget::Mapping {
                    mapping: base.to_owned(),
                    dir,
                };
            }
        }
        for suffix in super::resolve::GRAMMAR_SUFFIXES {
            if let Some(base) = callee.strip_suffix(suffix)
                && self.grammars.contains(base)
                && let Some(op) = GrammarOp::from_suffix(suffix)
            {
                return CalleeTarget::Grammar {
                    grammar: base.to_owned(),
                    op,
                };
            }
        }
        if self.functions.contains(callee) {
            return CalleeTarget::Fn(callee.to_owned());
        }
        if self.queries.contains(callee) {
            return CalleeTarget::Query(callee.to_owned());
        }
        if self.laws.contains(callee) {
            return CalleeTarget::Law(callee.to_owned());
        }
        self.error.get_or_insert_with(|| {
            LangError::refusal("invalid-core", span, format!("unresolved callee `{callee}`"))
        });
        CalleeTarget::Fn(callee.to_owned())
    }

    fn resolve_qual(
        &mut self,
        ns: &str,
        op: &str,
        builtin: Option<BuiltinOp>,
        owner: Option<CtorOwner>,
        span: Span,
    ) -> QualTarget {
        if let Some(b) = builtin {
            return QualTarget::Builtin(b);
        }
        if let Some(owner) = owner {
            return QualTarget::Ctor {
                enum_name: ns.to_owned(),
                owner,
                variant: op.to_owned(),
            };
        }
        if self.effects.contains(ns) {
            return QualTarget::Hook {
                effect: ns.to_owned(),
                op: op.to_owned(),
            };
        }
        self.error.get_or_insert_with(|| {
            LangError::refusal(
                "invalid-core",
                span,
                format!("unresolved qualified call `{ns}::{op}`"),
            )
        });
        QualTarget::Hook {
            effect: ns.to_owned(),
            op: op.to_owned(),
        }
    }
    fn fresh(&mut self, n: &str) -> VarId {
        let id = self.next;
        self.next += 1;
        VarId {
            id,
            name_hint: n.into(),
        }
    }
    fn temp(&mut self, n: &str, scope: &Scope, params: &[String]) -> VarId {
        let i = self.fresh_counter;
        self.fresh_counter += 1;
        let mut v = self.fresh(&format!("__{n}_{i}"));
        // Native and KORE encode locals by spelling. Avoid both directions of
        // capture when a callback moves underneath synthetic fold binders.
        while scope.contains_key(&v.name_hint)
            || params.contains(&v.name_hint)
            || self.constants.contains_key(v.name_hint.as_str())
            || self.const_params.contains(v.name_hint.as_str())
        {
            use std::fmt::Write as _;
            let _ = write!(v.name_hint, "__{}", v.id);
        }
        v
    }
    fn bind(&mut self, s: &mut Scope, n: &str) -> VarId {
        let v = self
            .alternatives
            .get(n)
            .cloned()
            .unwrap_or_else(|| self.fresh(n));
        s.insert(n.into(), v.clone());
        v
    }
    fn params(&mut self, ps: &[a::Param], s: &mut Scope) -> Vec<Param> {
        ps.iter()
            .map(|p| Param {
                name: p.name.clone(),
                ty: p.ty.clone(),
                id: self.bind(s, &p.name).id,
            })
            .collect()
    }
    fn ty(&mut self, x: &X) -> T {
        if let Some(t) = self.types.expr(x) {
            T::from_ty(t)
        } else {
            self.error.get_or_insert_with(|| {
                LangError::refusal("invalid-core", x.span(), "untyped expression in lowering")
            });
            T::Unit
        }
    }
    /// Solved generic arguments of the call, machine `init` or machine `run` `x`.
    fn generic_args(&self, x: &X) -> Vec<CoreGenericArg> {
        let args = self.types.call_args.get(&expr_id(x));
        args.into_iter().flatten().map(generic_arg).collect()
    }
    fn fields_pat(&mut self, fs: &[a::FieldPat], s: &mut Scope) -> Vec<FieldPat> {
        fs.iter()
            .map(|f| match f {
                a::FieldPat::Named(n, p) => FieldPat::Named(n.clone(), self.pat(p, s)),
                a::FieldPat::Shorthand(n) => {
                    if let Some(v) = s.get(n) {
                        FieldPat::Named(n.clone(), Pat::EqVar(v.clone()))
                    } else {
                        FieldPat::Shorthand(self.bind(s, n))
                    }
                }
                a::FieldPat::Rest => FieldPat::Rest,
            })
            .collect()
    }
    fn big_pat(&mut self, p: &P, n: &str, sp: Span) -> Pat {
        let lowered = match (n.parse::<kayo_native_rt::KayoInt>(), self.types.pat(p)) {
            (Err(()), _) => Err(format!("invalid bigint pattern literal `{n}`")),
            (Ok(z), Some(Ty::Int(IntWidth::U256))) => z
                .checked_words()
                .map(|w| Pat::U256(super::u256::KayoU256(w)))
                .ok_or_else(|| format!("bigint pattern literal {n} out of range for U256")),
            (Ok(z), Some(Ty::Int(IntWidth::Int) | Ty::Var(_)) | None) => Ok(Pat::BigZ(z)),
            (Ok(_), Some(other)) => Err(format!(
                "bigint pattern literal {n} at non-bigint type {other:?}"
            )),
        };
        lowered.unwrap_or_else(|msg| {
            self.error
                .get_or_insert_with(|| LangError::refusal("invalid-core", sp, msg));
            Pat::Wild
        })
    }
    #[expect(clippy::too_many_lines, reason = "exhaustive pattern lowering")]
    fn pat(&mut self, p: &P, s: &mut Scope) -> Pat {
        match p {
            P::Neg(inner, _) => {
                let d = super::desugar::desugar_pat(p);
                if matches!(d, P::Neg(..)) {
                    self.pat(inner, s)
                } else {
                    self.pat(&d, s)
                }
            }
            P::TupleList(..) => {
                let d = super::desugar::desugar_pat(p);
                self.pat(&d, s)
            }
            P::Wild(_) => Pat::Wild,
            P::Int(n, _) => Pat::Int(*n),
            P::BigInt(n, sp) => self.big_pat(p, n, *sp),
            P::Float(raw, sp) => {
                let fw = match self.types.pat(p) {
                    Some(Ty::Float(w)) => *w,
                    _ => FloatWidth::from_literal_suffix(raw).unwrap_or(FloatWidth::F64),
                };
                let bits = match fw.parse_decimal_bits(raw) {
                    Ok(b) => b,
                    Err(msg) => {
                        self.error.get_or_insert_with(|| {
                            LangError::refusal("invalid-float-literal", *sp, msg)
                        });
                        0
                    }
                };
                Pat::Float(fw, bits)
            }
            P::Bool(b, _) => Pat::Bool(*b),
            P::Str(n, _) => Pat::Str(n.clone()),
            P::Var(n, _) => {
                if let Some(v) = s.get(n) {
                    Pat::EqVar(v.clone())
                } else {
                    Pat::Bind(self.bind(s, n))
                }
            }
            P::At(n, p, _) => {
                let v = if let Some(v) = s.get(n) {
                    v.clone()
                } else {
                    self.bind(s, n)
                };
                Pat::At(v, self.pat(p, s).into())
            }
            P::Or(l, r, _) => {
                let mut right = s.clone();
                // Both alternatives introduce the same names, potentially in a different order.
                let l = self.pat(l, s);
                let saved = self.alternatives.clone();
                self.alternatives.extend(s.clone());
                let r = self.pat(r, &mut right);
                self.alternatives = saved;
                Pat::Or(l.into(), r.into())
            }
            P::Some(p, _) => Pat::Some(self.pat(p, s).into()),
            P::None(_) => Pat::None,
            P::Ok(p, _) => Pat::Ok(self.pat(p, s).into()),
            P::Err(p, _) => Pat::Err(self.pat(p, s).into()),
            P::Tuple(l, r, ..) => Pat::Tuple(self.pat(l, s).into(), self.pat(r, s).into()),
            P::Ctor {
                enum_name,
                variant,
                args,
                ..
            } => Pat::Ctor {
                owner: CtorOwner::Enum,
                enum_name: enum_name.clone(),
                variant: variant.clone(),
                args: args.iter().map(|p| self.pat(p, s)).collect(),
            },
            P::CtorStruct {
                enum_name,
                variant,
                fields,
                ..
            } => Pat::CtorStruct {
                owner: CtorOwner::Enum,
                enum_name: enum_name.clone(),
                variant: variant.clone(),
                fields: self.fields_pat(fields, s),
            },
            P::Struct { name, fields, .. } => Pat::Struct {
                name: name.clone(),
                fields: self.fields_pat(fields, s),
            },
            P::ListEmpty(_) => Pat::ListEmpty,
            P::ListSingle(p, _) => Pat::ListSingle(self.pat(p, s).into()),
            P::ListCons { head, tail, .. } => Pat::ListCons {
                head: self.pat(head, s).into(),
                tail: self.pat(tail, s).into(),
            },
            P::Bits(bs, _) => Pat::Bits(
                bs.iter()
                    .map(|b| match b {
                        a::BitField::Lit { value, width, .. } => BitField::Lit {
                            value: *value,
                            width: *width,
                        },
                        a::BitField::Var { name, width, .. } => BitField::Var {
                            name: if let Some(v) = s.get(name) {
                                v.clone()
                            } else {
                                self.bind(s, name)
                            },
                            width: *width,
                        },
                    })
                    .collect(),
            ),
        }
    }
    fn local(&mut self, p: &P, s: &mut Scope) -> Pat {
        let mut bound = Scope::new();
        let p = self.pat(p, &mut bound);
        s.extend(bound);
        p
    }
    fn state_pat(&mut self, p: &a::StatePat, s: &mut Scope) -> StatePat {
        match p {
            a::StatePat::Unit(n) => StatePat::Unit(n.clone()),
            a::StatePat::Tuple(n, ps) => {
                StatePat::Tuple(n.clone(), ps.iter().map(|p| self.pat(p, s)).collect())
            }
            a::StatePat::Struct(n, fs) => StatePat::Struct(n.clone(), self.fields_pat(fs, s)),
        }
    }
    fn fields(&mut self, fs: &[(String, X)], s: &Scope) -> Vec<(String, Expr)> {
        fs.iter()
            .map(|(n, x)| (n.clone(), self.expr(x, s)))
            .collect()
    }
    fn args(&mut self, xs: &[X], s: &Scope) -> Vec<Expr> {
        xs.iter().map(|x| self.expr(x, s)).collect()
    }
    fn hooks(&mut self, hs: &[a::HookBind], s: &Scope) -> Vec<HookBind> {
        hs.iter()
            .map(|h| HookBind {
                hook: h.hook.clone(),
                op: h.op.clone(),
                args: self.args(&h.args, s),
                result: self.expr(&h.result, s),
            })
            .collect()
    }
    fn state(&mut self, m: &str, x: &a::StateExpr, s: &Scope) -> Expr {
        use a::StateExpr as S;
        let result_ty = T::MachineState(MachineRef::plain(m.into()));
        match x {
            S::Unit(n) | S::Tuple(n, _) => Expr::QualCall {
                ns: m.into(),
                owner: Some(CtorOwner::MachineState),
                op: n.clone(),
                builtin: None,
                target: QualTarget::Ctor {
                    enum_name: m.into(),
                    owner: CtorOwner::MachineState,
                    variant: n.clone(),
                },
                args: if let S::Tuple(_, xs) = x {
                    Some(self.args(xs, s))
                } else {
                    None
                },
                result_ty,
            },
            S::Struct(n, fs) => Expr::CtorStruct {
                enum_name: m.into(),
                owner: CtorOwner::MachineState,
                variant: n.clone(),
                fields: self.fields(fs, s),
                result_ty,
            },
            S::If {
                cond,
                then_st,
                else_st,
            } => Expr::If {
                cond: self.expr(cond, s).into(),
                then_br: self.state(m, then_st, s).into(),
                else_br: self.state(m, else_st, s).into(),
                result_ty,
                site: CovSite::UNASSIGNED,
            },
            S::Match { scrutinee, arms } => Expr::Match {
                scrutinee: self.expr(scrutinee, s).into(),
                arms: arms
                    .iter()
                    .map(|(p, x)| {
                        let mut a = s.clone();
                        (self.local(p, &mut a), self.state(m, x, &a))
                    })
                    .collect(),
                result_ty,
                site: CovSite::UNASSIGNED,
            },
        }
    }
    fn const_list(&mut self, s: &Scope, n: &str) -> Option<(Pat, Expr, VarId)> {
        if s.contains_key(n) || self.const_params.contains(n) {
            return None;
        }
        let ty = self.const_tys.get(n)?.clone();
        let v = self.temp(n, s, &[]);
        Some((Pat::Bind(v.clone()), Expr::Const(n.into(), ty), v))
    }
    fn lookup(&mut self, s: &Scope, n: &str) -> VarId {
        s.get(n).cloned().unwrap_or_else(|| {
            self.error = Some(LangError::refusal(
                "invalid-core",
                Span::default(),
                format!("unbound quantifier list `{n}`"),
            ));
            self.fresh(n)
        })
    }
    #[expect(clippy::too_many_lines, reason = "exhaustive syntax-directed lowering")]
    #[expect(
        clippy::large_stack_frames,
        reason = "construction of typed core nodes in exhaustive surface traversal"
    )]
    fn expr(&mut self, x: &X, s: &Scope) -> Expr {
        let result_ty = self.ty(x);
        match x {
            X::Unit(_) => Expr::Unit(result_ty),
            X::Int(n, _) => Expr::Int(*n, result_ty),
            X::BigInt(n, _) => Expr::BigInt(n.clone(), result_ty),
            X::Float(raw, sp) => {
                let fw = match result_ty {
                    T::Float(w) => w,
                    _ => FloatWidth::from_literal_suffix(raw).unwrap_or(FloatWidth::F64),
                };
                let bits = match fw.parse_decimal_bits(raw) {
                    Ok(b) => b,
                    Err(msg) => {
                        self.error.get_or_insert_with(|| {
                            LangError::refusal("invalid-float-literal", *sp, msg)
                        });
                        0
                    }
                };
                Expr::Float(fw, bits, T::Float(fw))
            }
            X::Bool(b, _) => Expr::Bool(*b, result_ty),
            X::Str(n, _) => Expr::Str(n.clone(), result_ty),
            X::Var(n, sp) => match s.get(n) {
                Some(v) => Expr::Var(v.clone(), result_ty),
                None if self.const_params.contains(n.as_str()) => Expr::ConstParam {
                    name: n.clone(),
                    ty: result_ty,
                },
                None if self.constants.contains_key(n.as_str()) => {
                    Expr::Const(n.clone(), result_ty)
                }
                None => {
                    self.error.get_or_insert_with(|| {
                        LangError::refusal(
                            "invalid-core",
                            *sp,
                            format!("lowering scope miss for `{n}`"),
                        )
                    });
                    Expr::Const(n.clone(), result_ty)
                }
            },
            X::Pipe { .. } | X::TupleList(..) => {
                let d = super::desugar::desugar_expr(x).unwrap_or_else(|_| X::Unit(x.span()));
                self.expr(&d, s)
            }
            X::Tuple(l, r, ..) => {
                Expr::Tuple(self.expr(l, s).into(), self.expr(r, s).into(), result_ty)
            }
            X::Some(v, _) => Expr::Some(self.expr(v, s).into(), result_ty),
            X::None(_) => Expr::None(result_ty),
            X::Ok(v, _) => Expr::Ok(self.expr(v, s).into(), result_ty),
            X::Err(v, _) => Expr::Err(self.expr(v, s).into(), result_ty),
            X::List(xs, _) => Expr::List(self.args(xs, s), result_ty),
            X::ListCons { head, tail, .. } => Expr::ListCons {
                head: self.expr(head, s).into(),
                tail: self.expr(tail, s).into(),
                result_ty,
            },
            X::Field { base, field, .. } => {
                let mut b = self.expr(base, s);
                if let Ok(i) = field.parse::<usize>()
                    && let Some(Ty::Tuple(ts)) = self.types.expr(base)
                {
                    for _ in 0..i {
                        let T::Pair(_, r) = b.ty() else { break };
                        let ty = *r.clone();
                        b = Expr::Field {
                            base: b.into(),
                            field: "1".into(),
                            result_ty: ty,
                        };
                    }
                    if i + 1 == ts.len() {
                        return b;
                    }
                    return Expr::Field {
                        base: b.into(),
                        field: "0".into(),
                        result_ty,
                    };
                }
                Expr::Field {
                    base: b.into(),
                    field: field.clone(),
                    result_ty,
                }
            }
            X::IsPat { expr, pat, .. } => Expr::IsPat {
                expr: self.expr(expr, s).into(),
                pat: self.pat(pat, &mut Scope::new()),
                result_ty,
            },
            X::Try(v, _) => Expr::Try(
                self.expr(v, s).into(),
                if matches!(self.types.expr(v), Some(Ty::Result(..))) {
                    TryKind::Result
                } else {
                    TryKind::Option
                },
                result_ty,
            ),
            X::Assert { cond, rest, .. } => Expr::Assert {
                cond: self.expr(cond, s).into(),
                rest: rest.as_ref().map(|r| self.expr(r, s).into()),
                result_ty,
            },
            X::If {
                cond,
                then_br,
                else_br,
                ..
            } => Expr::If {
                cond: self.expr(cond, s).into(),
                then_br: self.expr(then_br, s).into(),
                else_br: self.expr(else_br, s).into(),
                result_ty,
                site: CovSite::UNASSIGNED,
            },
            X::Match {
                scrutinee, arms, ..
            } => Expr::Match {
                scrutinee: self.expr(scrutinee, s).into(),
                arms: arms
                    .iter()
                    .map(|(p, x)| {
                        let mut a = s.clone();
                        (self.local(p, &mut a), self.expr(x, &a))
                    })
                    .collect(),
                result_ty,
                site: CovSite::UNASSIGNED,
            },
            X::Let {
                pat,
                ty,
                value,
                body,
                ..
            } => {
                let mut a = s.clone();
                Expr::Let {
                    value: self.expr(value, s).into(),
                    pat: self.local(pat, &mut a),
                    ty: ty.clone(),
                    body: self.expr(body, &a).into(),
                    result_ty,
                }
            }
            X::Discard(v, _) => let_in(Pat::Wild, self.expr(v, s), Expr::Unit(T::Unit)),
            X::Unary { op, expr, .. } => Expr::Unary {
                op: *op,
                expr: self.expr(expr, s).into(),
                result_ty,
            },
            X::Binary { op, lhs, rhs, .. } => Expr::Binary {
                op: *op,
                mode: match op {
                    BinOp::And | BinOp::Or | BinOp::Implies => BinaryMode::Logical,
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        BinaryMode::Comparison
                    }
                    BinOp::Concat => BinaryMode::Concat,
                    _ => match result_ty {
                        T::Float(fw) => BinaryMode::Float(fw),
                        T::Int(w) => BinaryMode::Numeric(w),
                        _ => BinaryMode::Numeric(IntWidth::Int),
                    },
                },
                lhs: self.expr(lhs, s).into(),
                rhs: self.expr(rhs, s).into(),
                result_ty,
            },
            X::MachineInit {
                machine,
                fields,
                hook_binds,
                ..
            } => Expr::MachineInit {
                generic_args: self.generic_args(x),
                machine: machine.clone(),
                fields: self.fields(fields, s),
                hook_binds: self.hooks(hook_binds, s),
                result_ty,
            },
            X::MachineRun {
                machine,
                fields,
                hook_binds,
                handle_arms,
                ..
            } => Expr::MachineRun {
                generic_args: self.generic_args(x),
                machine: machine.clone(),
                fields: self.fields(fields, s),
                hook_binds: self.hooks(hook_binds, s),
                handle_arms: handle_arms
                    .iter()
                    .map(|a| {
                        // The arm's state pattern is its own pattern group: its binders always
                        // shadow outer bindings and never compare against them.
                        let mut bound = Scope::new();
                        let state_pat = self.state_pat(&a.state_pat, &mut bound);
                        let state_bound: BTreeSet<u32> = bound.values().map(|v| v.id).collect();
                        let mut local = s.clone();
                        local.extend(bound);
                        let arg = self.expr(&a.arg, &local);
                        let outer: BTreeSet<u32> = s.values().map(|v| v.id).collect();
                        let mut refs = BTreeMap::new();
                        expr_var_refs(&arg, &mut refs);
                        let captures = refs
                            .into_values()
                            .filter(|v| outer.contains(&v.id) && !state_bound.contains(&v.id))
                            .collect();
                        HandleArm {
                            state_pat,
                            rule_name: a.rule_name.clone(),
                            arg,
                            captures,
                        }
                    })
                    .collect(),
                result_ty,
            },
            X::CtorStruct {
                enum_name,
                variant,
                fields,
                ..
            } => Expr::CtorStruct {
                enum_name: enum_name.clone(),
                owner: CtorOwner::Enum,
                variant: variant.clone(),
                fields: self.fields(fields, s),
                result_ty,
            },
            X::StructLit {
                name, base, fields, ..
            } => Expr::StructLit {
                name: name.clone(),
                base: base.as_ref().map(|v| self.expr(v, s).into()),
                fields: self.fields(fields, s),
                result_ty,
            },
            X::QualCall {
                explicit_type_args,
                ns,
                op,
                args,
                ..
            } if !explicit_type_args.is_empty()
                && matches!(
                    (ns.as_str(), op.as_str()),
                    ("Option", "None" | "Some") | ("Result", "Ok" | "Err")
                ) =>
            {
                match (op.as_str(), args.as_deref()) {
                    ("Some", Some([v])) => Expr::Some(self.expr(v, s).into(), result_ty),
                    ("Ok", Some([v])) => Expr::Ok(self.expr(v, s).into(), result_ty),
                    ("Err", Some([v])) => Expr::Err(self.expr(v, s).into(), result_ty),
                    _ => Expr::None(result_ty),
                }
            }
            X::QualCall {
                ns, op, args, span, ..
            } => {
                if let Some(xs) = args
                    && let Some(node) = self.soac(ns, op, xs, s, &result_ty)
                {
                    return node;
                }
                let builtin = BuiltinOp::resolve(ns, op);
                if let (Some(BuiltinOp::IntCast(src, dst)), Some([arg])) =
                    (builtin, args.as_deref())
                    && !matches!(arg, X::Int(..) | X::BigInt(..))
                {
                    return Expr::Coerce {
                        src,
                        ns: ns.clone(),
                        op: op.clone(),
                        value: self.expr(arg, s).into(),
                        result_ty: T::Int(dst),
                    };
                }
                let owner = self.enums.contains_key(ns).then_some(CtorOwner::Enum);
                let target = self.resolve_qual(ns, op, builtin, owner, *span);
                Expr::QualCall {
                    ns: ns.clone(),
                    owner,
                    op: op.clone(),
                    builtin,
                    target,
                    args: args.as_ref().map(|xs| self.args(xs, s)),
                    result_ty,
                }
            }
            X::Unconstrained(..) => Expr::Unconstrained(result_ty),
            X::Call { callee, args, .. }
                if callee == super::resolve::UNDEF
                    && let Some(label) = super::resolve::undef_literal(args) =>
            {
                Expr::QualCall {
                    ns: callee.clone(),
                    owner: None,
                    op: label.to_owned(),
                    builtin: None,
                    target: QualTarget::Hook {
                        effect: callee.clone(),
                        op: label.to_owned(),
                    },
                    args: Some(Vec::new()),
                    result_ty,
                }
            }
            X::Call {
                callee, args, span, ..
            } => {
                if let Some(eff) = self.current_effect
                    && self
                        .effect_ops
                        .get(eff)
                        .is_some_and(|ops| ops.contains(callee.as_str()))
                {
                    return Expr::QualCall {
                        ns: eff.to_owned(),
                        owner: None,
                        op: callee.clone(),
                        builtin: None,
                        target: QualTarget::Hook {
                            effect: eff.to_owned(),
                            op: callee.clone(),
                        },
                        args: Some(self.args(args, s)),
                        result_ty,
                    };
                }
                let target = self.resolve_callee(callee, *span);
                Expr::Call {
                    generic_args: self.generic_args(x),
                    builtin: (callee == super::resolve::SPAN_OF).then_some(BuiltinOp::SpanOf),
                    target,
                    callee: callee.clone(),
                    args: self.args(args, s),
                    result_ty,
                }
            }
            X::MethodCall {
                base, method, args, ..
            } => Expr::MethodCall {
                base: self.expr(base, s).into(),
                method: method.clone(),
                args: self.args(args, s),
                result_ty,
            },
            X::ListFold {
                list,
                init,
                acc_var,
                elem_var,
                body,
                ..
            } => {
                let mut a = s.clone();
                Expr::ListFold {
                    list: self.expr(list, s).into(),
                    init: self.expr(init, s).into(),
                    acc_var: self.bind(&mut a, acc_var),
                    elem_var: self.bind(&mut a, elem_var),
                    body: self.expr(body, &a).into(),
                    result_ty,
                }
            }
            X::Forall {
                var, list_id, pred, ..
            }
            | X::Exists {
                var, list_id, pred, ..
            } => {
                let mut a = s.clone();
                let list = self.const_list(s, list_id);
                let list_id = match &list {
                    Some((.., v)) => v.clone(),
                    None => self.lookup(s, list_id),
                };
                let var = self.bind(&mut a, var);
                let pred = self.expr(pred, &a).into();
                let quantifier = Expr::Quantifier {
                    universal: matches!(x, X::Forall { .. }),
                    var,
                    list_id,
                    pred,
                    result_ty: result_ty.clone(),
                };
                match list {
                    Some((pat, value, _)) => Expr::Let {
                        pat,
                        ty: None,
                        value: value.into(),
                        body: quantifier.into(),
                        result_ty,
                    },
                    None => quantifier,
                }
            }
            X::TemporalMatch {
                trace,
                s1,
                mid,
                s2,
                clauses,
                then_br,
                else_br,
                ..
            } => {
                let mut a = s.clone();
                let trace = self.expr(trace, s).into();
                let s1 = self.bind(&mut a, s1);
                let mid = self.bind(&mut a, mid);
                let s2 = self.bind(&mut a, s2);
                let mut lowered = Vec::with_capacity(clauses.len());
                for c in clauses {
                    match c {
                        a::QueryClause::Let(p, v, _) => {
                            let v = self.expr(v, &a);
                            lowered.push(QueryClause::Let(self.local(p, &mut a), v));
                        }
                        a::QueryClause::Requires(v, _) => {
                            lowered.push(QueryClause::Requires(self.expr(v, &a)));
                        }
                        a::QueryClause::RequiresForall {
                            var, list_id, pred, ..
                        } => {
                            let mut b = a.clone();
                            let var = self.bind(&mut b, var);
                            let list_id = match self.const_list(&a, list_id) {
                                Some((pat, value, v)) => {
                                    lowered.push(QueryClause::Let(pat, value));
                                    v
                                }
                                None => self.lookup(&a, list_id),
                            };
                            let pred = self.expr(pred, &b);
                            lowered.push(QueryClause::RequiresForall { var, list_id, pred });
                        }
                    }
                }
                Expr::TemporalMatch {
                    trace,
                    s1,
                    mid,
                    s2,
                    clauses: lowered,
                    then_br: self.expr(then_br, &a).into(),
                    else_br: self.expr(else_br, s).into(),
                    result_ty,
                }
            }
            X::HandleEffect { .. } | X::Lambda { .. } => {
                self.error = Some(LangError::refusal(
                    "unlowered-expression",
                    x.span(),
                    "unsupported effect or lambda position",
                ));
                Expr::Unit(T::Unit)
            }
        }
    }
    fn lambda(&mut self, params: &[P], s: &mut Scope) -> Pat {
        let mut bound = Scope::new();
        let mut ps = params.iter().map(|p| self.pat(p, &mut bound));
        let first = ps.next().unwrap_or(Pat::Wild);
        let p = if let Some(q) = ps.next() {
            Pat::Tuple(first.into(), q.into())
        } else {
            first
        };
        s.extend(bound);
        p
    }
    #[expect(clippy::too_many_lines, reason = "exhaustive syntax-directed lowering")]
    #[expect(
        clippy::large_stack_frames,
        reason = "construction of first-order folds from nonrecursive combinators"
    )]
    fn soac(&mut self, ns: &str, op: &str, args: &[X], s: &Scope, ty: &T) -> Option<Expr> {
        let call = |ns: &str, op: &str, args: Vec<Expr>, ty: T| {
            let builtin = BuiltinOp::resolve(ns, op);
            let target = builtin.map_or_else(
                || QualTarget::Hook {
                    effect: ns.into(),
                    op: op.into(),
                },
                QualTarget::Builtin,
            );
            Expr::QualCall {
                ns: ns.into(),
                op: op.into(),
                owner: None,
                builtin,
                target,
                args: Some(args),
                result_ty: ty,
            }
        };
        let xs = args.first()?;
        if ns == "List" && matches!(op, "first" | "head" | "last") {
            let mut list = self.expr(xs, s);
            if op == "last" {
                let t = list.ty().clone();
                list = call("List", "reverse", vec![list], t);
            }
            return Some(call(
                "List",
                "get",
                vec![list, Expr::Int(0, T::Int(IntWidth::U64))],
                ty.clone(),
            ));
        }
        if ns == "Pool" && matches!(op, "entries" | "len") {
            let base = self.expr(xs, s);
            let elem_ty = match base.ty() {
                T::Struct(pool_name, _) => machine_of_pool_repr(pool_name)
                    .map_or(T::Unit, |m| T::Struct(machine_repr_name(m), vec![])),
                _ => T::Unit,
            };
            let pair_ty = T::Pair(T::Int(IntWidth::U64).into(), elem_ty.clone().into());
            let items = Expr::Field {
                base: base.into(),
                field: "items".into(),
                result_ty: T::Map(T::Int(IntWidth::U64).into(), elem_ty.into()),
            };
            let entries = call(
                "Map",
                "entries",
                vec![items],
                if op == "len" {
                    T::List(pair_ty.into())
                } else {
                    ty.clone()
                },
            );
            return Some(if op == "len" {
                call("List", "len", vec![entries], ty.clone())
            } else {
                entries
            });
        }
        let X::Lambda { params, body, .. } = args.last()? else {
            return None;
        };
        let mut list = self.expr(xs, s);
        let mut a = s.clone();
        let mut reserved = Vec::new();
        for arg in args {
            if let X::Lambda { params, .. } = arg {
                for p in params {
                    if let Err(err) = super::usefulness::collect_binders(
                        p,
                        &mut reserved,
                        &mut false,
                        &|_| Ok(()),
                    ) {
                        self.error = Some(err);
                        return None;
                    }
                }
            }
        }
        let acc = self.temp("fold_acc", s, &reserved);
        let elem = self.temp("fold_el", s, &reserved);
        let acc_ref = || Expr::Var(acc.clone(), ty.clone());
        let init;
        let step;
        if ns == "List" {
            let T::List(it) = list.ty() else { return None };
            let el = || Expr::Var(elem.clone(), *it.clone());
            let pat = self.lambda(params, &mut a);
            let b = self.expr(body, &a);
            let push = |v| call("List", "push", vec![acc_ref(), v], ty.clone());
            let action = match op {
                "map" => push(b),
                "filter" => Expr::If {
                    cond: b.into(),
                    then_br: push(el()).into(),
                    else_br: acc_ref().into(),
                    result_ty: ty.clone(),
                    site: CovSite::UNASSIGNED,
                },
                "filter_map" => {
                    let v = self.temp("fm_val", s, &reserved);
                    let T::List(t) = ty else { return None };
                    Expr::Match {
                        scrutinee: b.into(),
                        arms: vec![
                            (
                                Pat::Some(Box::new(Pat::Bind(v.clone()))),
                                push(Expr::Var(v, *t.clone())),
                            ),
                            (Pat::None, acc_ref()),
                        ],
                        result_ty: ty.clone(),
                        site: CovSite::UNASSIGNED,
                    }
                }
                _ => return None,
            };
            step = let_in(pat, el(), action);
            init = Expr::List(vec![], ty.clone());
        } else if ns == "Map" {
            let T::Map(k, v) = ty else { return None };
            init = call("Map", "empty", vec![], ty.clone());
            let key = self.temp("key", s, &reserved);
            let val = self.temp("val", s, &reserved);
            let key_ref = || Expr::Var(key.clone(), *k.clone());
            let val_ref = || Expr::Var(val.clone(), *v.clone());
            let insert = |b| call("Map", "insert", vec![acc_ref(), key_ref(), b], ty.clone());
            let pair_ty = T::Pair(k.clone(), v.clone());
            if op == "retain" {
                list = call(
                    "Map",
                    "entries",
                    vec![list],
                    T::List(pair_ty.clone().into()),
                );
                let pk = self.local(&params[0], &mut a);
                let pv = self.local(&params[1], &mut a);
                let branch = Expr::If {
                    cond: self.expr(body, &a).into(),
                    then_br: insert(val_ref()).into(),
                    else_br: acc_ref().into(),
                    result_ty: ty.clone(),
                    site: CovSite::UNASSIGNED,
                };
                step = let_in(
                    Pat::Tuple(Pat::Bind(key.clone()).into(), Pat::Bind(val.clone()).into()),
                    Expr::Var(elem.clone(), pair_ty),
                    let_in(pk, key_ref(), let_in(pv, val_ref(), branch)),
                );
            } else if op == "reduce_by_key" {
                let T::List(t) = list.ty() else { return None };
                let el = || Expr::Var(elem.clone(), *t.clone());
                let (pat, value, arg) = if let [_, X::Lambda { params, body, .. }, _, _] = args {
                    let mut b = s.clone();
                    let p = self.lambda(params, &mut b);
                    (
                        Pat::Bind(key.clone()),
                        let_in(p, el(), self.expr(body, &b)),
                        el(),
                    )
                } else {
                    let T::Pair(_, it) = &**t else { return None };
                    (
                        Pat::Tuple(Pat::Bind(key.clone()).into(), Pat::Bind(val.clone()).into()),
                        el(),
                        Expr::Var(val.clone(), *it.clone()),
                    )
                };
                let old = call(
                    "Map",
                    "get_or",
                    vec![acc_ref(), key_ref(), self.expr(&args[args.len() - 2], s)],
                    *v.clone(),
                );
                let p = self.local(&params[0], &mut a);
                let q = self.local(&params[1], &mut a);
                step = let_in(
                    pat,
                    value,
                    let_in(p, old, let_in(q, arg, insert(self.expr(body, &a)))),
                );
            } else {
                return None;
            }
        } else {
            return None;
        }
        Some(Expr::ListFold {
            list: list.into(),
            init: init.into(),
            acc_var: acc,
            elem_var: elem,
            body: step.into(),
            result_ty: ty.clone(),
        })
    }
    /// A law over the steps or runs of a generic machine ranges over the parameters of the machine.
    fn enter_machine_params(&mut self, machine: &str) {
        let params = self.machine_generics.get(machine).copied();
        self.enter_const_params(params.unwrap_or_default());
    }

    fn law(&mut self, l: &'a a::LawDecl) -> LawDecl {
        let mut s = Scope::new();
        self.enter_const_params(&[]);
        let body = match &l.body {
            a::LawBody::Expr(x) => LawBody::Expr(self.expr(x, &s)),
            a::LawBody::ForallVal { params, body } => LawBody::ForallVal {
                params: self.params(params, &mut s),
                body: self.expr(body, &s),
            },
            a::LawBody::Steps {
                s1,
                s2,
                machine,
                kind,
                body,
                ..
            } => {
                self.enter_machine_params(machine);
                self.bind(&mut s, s1);
                self.bind(&mut s, s2);
                LawBody::Steps {
                    s1: s1.clone(),
                    s2: s2.clone(),
                    machine: machine.clone(),
                    kind: kind.clone(),
                    body: self.expr(body, &s),
                }
            }
            a::LawBody::Runs {
                first,
                mid,
                last,
                machine,
                kind,
                body,
                ..
            } => {
                self.enter_machine_params(machine);
                for n in [first, last].into_iter().chain(mid) {
                    self.bind(&mut s, n);
                }
                LawBody::Runs {
                    first: first.clone(),
                    mid: mid.clone(),
                    last: last.clone(),
                    machine: machine.clone(),
                    kind: kind.clone(),
                    body: self.expr(body, &s),
                }
            }
        };
        LawDecl {
            name: l.name.clone(),
            is_premise: l.is_premise,
            inputs: ids(&s),
            body,
            using_groups: l
                .using_groups
                .iter()
                .map(CoreUsingLawGroup::from_ast)
                .collect(),
            type_refs: BTreeSet::new(),
        }
    }
    /// Lower one sealed rule to `[R, twin_0, twin_1, …]` (one twin per else clause).
    fn rule(&mut self, m: &CoreMachine, r: &a::RuleDecl) -> Vec<RuleDecl> {
        self.next = 0;
        self.fresh_counter = 0;
        let mut s = Scope::new();
        for t in &m.tapes {
            self.bind(&mut s, &t.name);
        }
        let mut head = Scope::new();
        let from = r
            .state_trans
            .as_ref()
            .map(|st| self.state_pat(&st.from, &mut head));
        let mut diffs: Vec<_> = r
            .diffs
            .iter()
            .map(|d| TapeDiff {
                tape: d.tape.clone(),
                pat: self.pat(&d.pat, &mut head),
                after: None,
            })
            .collect();
        let mut inputs = ids(&s);
        s.extend(head);
        for (n, _) in r.input.iter().chain(&r.extra_inputs) {
            inputs.insert(n.clone(), self.bind(&mut s, n).id);
        }
        let (where_clauses, twins) =
            self.lower_where_clauses(m, r, &inputs, &diffs, from.as_ref(), &mut s);
        for (d, src) in diffs.iter_mut().zip(&r.diffs) {
            d.after = src.after.as_ref().map(|x| self.expr(x, &s));
        }
        let state_trans = from
            .zip(r.state_trans.as_ref())
            .map(|(from, st)| StateTrans {
                from,
                to: self.state(&m.name, &st.to, &s),
            });
        let mut out = vec![RuleDecl {
            name: r.name.clone(),
            inputs,
            has_input_parens: r.has_input_parens,
            input: r.input.clone(),
            extra_inputs: r.extra_inputs.clone(),
            ret_ty: r.ret_ty.clone(),
            state_trans,
            diffs,
            where_clauses,
            ret_expr: r.ret_expr.as_ref().map(|x| self.expr(x, &s)),
            else_of: None,
        }];
        out.extend(twins);
        out
    }

    /// Lower a rule's `where` clauses; each else clause also yields its twin rule.
    fn lower_where_clauses(
        &mut self,
        m: &CoreMachine,
        r: &a::RuleDecl,
        inputs: &BTreeMap<String, u32>,
        diffs: &[TapeDiff],
        from: Option<&StatePat>,
        s: &mut Scope,
    ) -> (Vec<WhereClause>, Vec<RuleDecl>) {
        let mut where_clauses = Vec::with_capacity(r.where_clauses.len());
        let mut twins = Vec::new();
        for (k, w) in r.where_clauses.iter().enumerate() {
            match w {
                a::WhereClause::Let(p, x, _) => {
                    let v = self.expr(x, s);
                    where_clauses.push(WhereClause::Let(self.local(p, s), v));
                }
                a::WhereClause::Emit(x, _) => where_clauses.push(WhereClause::Emit(self.expr(x, s))),
                a::WhereClause::Requires(x, _) => {
                    where_clauses.push(WhereClause::Requires(self.expr(x, s)));
                }
                a::WhereClause::RequiresElse(x, arm, _) => {
                    let c = self.expr(x, s);
                    let fail = Expr::Unary {
                        op: a::UnOp::Not,
                        expr: Box::new(c.clone()),
                        result_ty: T::Bool,
                    };
                    let ctx = TwinCtx {
                        m,
                        r,
                        k,
                        inputs,
                        diffs,
                        from,
                        prefix: &where_clauses,
                    };
                    twins.push(self.else_twin(&ctx, fail, arm, s));
                    where_clauses.push(WhereClause::Requires(c));
                }
                a::WhereClause::LetElse(p, x, arm, _) => {
                    let (root, wrap) = self.let_else_root(x, s);
                    let fail = self.let_else_fail(p, root.clone(), wrap, s);
                    let ctx = TwinCtx {
                        m,
                        r,
                        k,
                        inputs,
                        diffs,
                        from,
                        prefix: &where_clauses,
                    };
                    twins.push(self.else_twin(&ctx, fail, arm, s));
                    // `R` binds `Some(p)` / `Ok(p)` against the stripped root: the same guard as
                    // `let p = root?`, without a Result `?` reaching the rule backends.
                    let pat = self.local(p, s);
                    where_clauses.push(WhereClause::Let(wrap_try_pat(pat, wrap), root));
                }
            }
        }
        (where_clauses, twins)
    }

    /// Lower the operand of `let p = x else { … }` with one top-level `?` stripped, returning the
    /// stripped root and which carrier (`Option`/`Result`) the `?` unwrapped.
    fn let_else_root(&mut self, x: &X, s: &Scope) -> (Expr, Option<TryKind>) {
        match x {
            X::Try(inner, _) => {
                let root = self.expr(inner, s);
                let wrap = match root.ty() {
                    T::Result(..) => TryKind::Result,
                    _ => TryKind::Option,
                };
                (root, Some(wrap))
            }
            _ => (self.expr(x, s), None),
        }
    }

    /// Guard under which the else twin of `let p = x else { … }` fires: the outermost
    /// `x` (with one top-level `?` stripped) does not match `p`.
    fn let_else_fail(&mut self, p: &P, root: Expr, wrap: Option<TryKind>, s: &Scope) -> Expr {
        let mut scratch = s.clone();
        let pat = wrap_try_pat(self.local(p, &mut scratch), wrap);
        Expr::Match {
            scrutinee: Box::new(root),
            arms: vec![
                (pat, Expr::Bool(false, T::Bool)),
                (Pat::Wild, Expr::Bool(true, T::Bool)),
            ],
            result_ty: T::Bool,
            site: CovSite::UNASSIGNED,
        }
    }

    /// Build the twin rule for else clause `ctx.k`: the shared prefix (with `emit` turned into a
    /// discarded `let`), `requires fail`, the arm's `let`/`emit` items, its tape updates and its
    /// state target.
    fn else_twin(
        &mut self,
        ctx: &TwinCtx<'_>,
        fail: Expr,
        arm: &a::ElseArm,
        s: &Scope,
    ) -> RuleDecl {
        let mut clauses: Vec<WhereClause> = ctx
            .prefix
            .iter()
            .map(|w| match w {
                WhereClause::Emit(e) => WhereClause::Let(Pat::Wild, e.clone()),
                other => other.clone(),
            })
            .collect();
        clauses.push(WhereClause::Requires(fail));
        let mut arm_s = s.clone();
        for item in &arm.items {
            match item {
                a::ElseItem::Let(p, x, _) => {
                    let v = self.expr(x, &arm_s);
                    clauses.push(WhereClause::Let(self.local(p, &mut arm_s), v));
                }
                a::ElseItem::Emit(x, _) => clauses.push(WhereClause::Emit(self.expr(x, &arm_s))),
                a::ElseItem::Update(..) | a::ElseItem::Goto(..) => {}
            }
        }
        let mut diffs: Vec<TapeDiff> = ctx.diffs.to_vec();
        let mut target = None;
        for item in &arm.items {
            match item {
                a::ElseItem::Update(tape, x, _) => {
                    let after = Some(self.expr(x, &arm_s));
                    if let Some(d) = diffs.iter_mut().find(|d| d.tape == *tape) {
                        d.after = after;
                    } else {
                        diffs.push(TapeDiff {
                            tape: tape.clone(),
                            pat: Pat::Wild,
                            after,
                        });
                    }
                }
                a::ElseItem::Goto(st, _) => target = Some(self.state(&ctx.m.name, st, &arm_s)),
                a::ElseItem::Let(..) | a::ElseItem::Emit(..) => {}
            }
        }
        let state_trans = ctx
            .from
            .cloned()
            .zip(target)
            .map(|(from, to)| StateTrans { from, to });
        RuleDecl {
            name: arm
                .name
                .clone()
                .unwrap_or_else(|| format!("{}__else{}", ctx.r.name, ctx.k)),
            inputs: ctx.inputs.clone(),
            has_input_parens: false,
            input: None,
            extra_inputs: Vec::new(),
            ret_ty: None,
            state_trans,
            diffs,
            where_clauses: clauses,
            ret_expr: None,
            else_of: Some(ElseOrigin {
                rule: ctx.r.name.clone(),
                index: u32::try_from(ctx.k).unwrap_or(u32::MAX),
            }),
        }
    }
    #[expect(clippy::too_many_lines, reason = "exhaustive syntax-directed lowering")]
    fn grammar(&mut self, g: &StageGrammar) -> CoreGrammar {
        use a::GrammarItem as G;
        let nonterms: Vec<_> = g
            .nonterms
            .iter()
            .map(|nt| {
                let mut outer = Scope::new();
                let params = self.params(&nt.params, &mut outer);
                let rules = nt
                    .rules
                    .iter()
                    .map(|r| {
                        let mut s = outer.clone();
                        let items = r
                            .items
                            .iter()
                            .map(|i| match i {
                                G::Lit(n) => GrammarItem::Lit(n.clone()),
                                G::TokCap { tok_name, var } => {
                                    self.bind(&mut s, var);
                                    GrammarItem::TokCap {
                                        tok_name: tok_name.clone(),
                                        var: var.clone(),
                                    }
                                }
                                G::TokVariant {
                                    enum_name,
                                    variant,
                                    vars,
                                } => {
                                    for n in vars {
                                        self.bind(&mut s, n);
                                    }
                                    GrammarItem::TokVariant {
                                        enum_name: enum_name.clone(),
                                        variant: variant.clone(),
                                        vars: vars.clone(),
                                    }
                                }
                                G::NonTerm(n) => {
                                    self.bind(&mut s, n);
                                    GrammarItem::NonTerm(n.clone())
                                }
                                G::TypedNonTerm {
                                    var,
                                    nonterm,
                                    args,
                                    repeat,
                                } => {
                                    let args = self.args(args, &s);
                                    self.bind(&mut s, var);
                                    GrammarItem::TypedNonTerm {
                                        var: var.clone(),
                                        nonterm: nonterm.clone(),
                                        args,
                                        repeat: repeat.clone(),
                                    }
                                }
                                G::ByteRead {
                                    var,
                                    kind,
                                    len_expr,
                                } => {
                                    let len_expr =
                                        len_expr.as_ref().map(|x| self.expr(x, &s).into());
                                    self.bind(&mut s, var);
                                    GrammarItem::ByteRead {
                                        var: var.clone(),
                                        kind: *kind,
                                        len_expr,
                                    }
                                }
                            })
                            .collect();
                        CoreGrammarRule {
                            level: r.level,
                            assoc: r.assoc,
                            items,
                            rhs: r.rhs.clone(),
                            guard: r.guard.as_ref().map(|x| self.expr(x, &s)),
                            bindings: ids(&s),
                        }
                    })
                    .collect();
                CoreNonTerm {
                    name: nt.name.clone(),
                    params,
                    ast_ty: nt.ast_ty.clone(),
                    rules,
                }
            })
            .collect();
        let token_dfas: BTreeMap<String, crate::lang::grammar_lr::TokenDfa> =
            kayo_par::map_chunks(&g.tokens, 12, 4, |chunk| {
                chunk
                    .iter()
                    .filter_map(|tok| {
                        crate::lang::grammar_lr::compile_token_dfa(&tok.pattern)
                            .ok()
                            .map(|dfa| (tok.name.clone(), dfa))
                    })
                    .collect::<Vec<_>>()
            })
            .into_iter()
            .flatten()
            .collect();
        let mut cg = CoreGrammar {
            name: g.name.clone(),
            source_kind: g.source_kind.clone(),
            ast_ty: g.ast_ty.clone(),
            tokens: g.tokens.clone(),
            nonterms,
            token_dfas,
            lr_table: None,
            format: g.format.clone(),
            runtime_cache: crate::lang::cst_runtime::CoreGrammarCache::default(),
        };
        cg.lr_table = Some(crate::lang::grammar_lr::cached_lalr1_table(&cg));
        cg
    }
}
fn let_in(pat: Pat, value: Expr, body: Expr) -> Expr {
    Expr::Let {
        pat,
        ty: None,
        value: value.into(),
        result_ty: body.ty().clone(),
        body: body.into(),
    }
}
fn ids(s: &Scope) -> BTreeMap<String, u32> {
    s.iter().map(|(n, v)| (n.clone(), v.id)).collect()
}
fn fields(fs: &[a::FieldDecl]) -> Vec<FieldDecl> {
    fs.iter()
        .map(|f| FieldDecl {
            name: f.name.clone(),
            ty: f.ty.clone(),
        })
        .collect()
}
fn variants(vs: &[a::VariantDecl]) -> Vec<VariantDecl> {
    vs.iter()
        .map(|v| VariantDecl {
            name: v.name.clone(),
            is_terminal: v.is_terminal,
            kind: match &v.kind {
                a::VariantKind::Unit => VariantKind::Unit,
                a::VariantKind::Tuple(ts) => VariantKind::Tuple(ts.clone()),
                a::VariantKind::Struct(fs) => VariantKind::Struct(fields(fs)),
            },
        })
        .collect()
}

#[expect(clippy::too_many_lines, reason = "exhaustive syntax-directed lowering")]
pub(super) fn lower_to_core(
    checked: &TypedProgram<'_>,
    enums: &EnumSigs,
    grammars: &[StageGrammar],
    mappings: &[a::MappingDecl],
    source_fns: &BTreeSet<String>,
    tape_groups: BTreeMap<String, Vec<CoreTape>>,
    modules: Vec<CoreModule>,
) -> Result<CoreProgramData, LangError> {
    let mut core = CoreProgramData {
        semantic_digest: String::new(),
        smt: super::smt_ir::Plan::default(),
        structs: vec![],
        enums: vec![],
        fns: vec![],
        consts: vec![],
        machines: vec![],
        hooks: vec![],
        abis: vec![],
        mappings: vec![],
        grammars: vec![],
        laws: vec![],
        law_groups: vec![],
        use_law_groups: vec![],
        relations: vec![],
        refinements: vec![],
        queries: vec![],
        tests: vec![],
        tape_groups,
        modules,
        decl_modules: checked.program.decl_modules.clone(),
        pub_decls: checked.program.pub_decls.clone(),
        origins: Box::default(),
        other_type_refs: BTreeSet::new(),
        overlaps: OverlapSummary::default(),
        fn_effects: BTreeMap::new(),
        fn_recursion: BTreeMap::new(),
        cov_site_digest: [0; 32],
    };
    let mapping_names: BTreeSet<&str> = mappings.iter().map(|m| m.name.as_str()).collect();
    let new = || Lower::new(checked, enums, grammars, mappings);
    let lower_grammars = || -> Result<Vec<CoreGrammar>, LangError> {
        let mut out = Vec::with_capacity(grammars.len());
        for g in grammars {
            let mut l = new();
            out.push(l.grammar(g));
            if let Some(e) = l.error {
                return Err(e);
            }
        }
        Ok(out)
    };
    let lower_fn_decl = |f: &a::FnDecl| -> Result<FnDecl, LangError> {
        let mut l = new();
        l.enter_const_params(&f.generic_params);
        let mut s = Scope::new();
        let origin = if let Some(base) = f.name.strip_suffix("_encode")
            && mapping_names.contains(base)
        {
            FnOrigin::Mapping {
                mapping: base.to_owned(),
                dir: MappingDir::Encode,
            }
        } else if let Some(base) = f.name.strip_suffix("_decode")
            && mapping_names.contains(base)
        {
            FnOrigin::Mapping {
                mapping: base.to_owned(),
                dir: MappingDir::Decode,
            }
        } else if !source_fns.contains(&f.name) {
            FnOrigin::Synthesized
        } else {
            FnOrigin::Source
        };
        let decl = FnDecl {
            name: f.name.clone(),
            origin,
            is_transparent: f.is_transparent,
            is_partial: f.is_partial,
            generic_params: f.generic_params.iter().map(CoreGenericParam::from_ast).collect(),
            params: l.params(&f.params, &mut s),
            ret_ty: f.ret_ty.clone(),
            decreases: f.decreases.as_ref().map(|x| l.expr(x, &s)),
            decreases_owner: None,
            requires: f.requires.as_ref().map(|x| l.expr(x, &s)),
            body: l.expr(&f.body, &s),
            type_refs: BTreeSet::new(),
        };
        if let Some(e) = l.error {
            return Err(e);
        }
        Ok(decl)
    };
    let lower_fns = || -> Result<Vec<FnDecl>, LangError> {
        let fn_refs: Vec<&a::FnDecl> = checked
            .program
            .items
            .iter()
            .filter_map(|i| match i {
                I::Fn(f) => Some(f.as_ref()),
                _ => None,
            })
            .collect();
        let parts = kayo_par::map_chunks(&fn_refs, 64, 3, |chunk| {
            chunk
                .iter()
                .map(|f| lower_fn_decl(f))
                .collect::<Result<Vec<FnDecl>, LangError>>()
        });
        let mut out = Vec::with_capacity(fn_refs.len());
        for part in parts {
            out.extend(part?);
        }
        Ok(out)
    };
    let lower_rest = |core: &mut CoreProgramData| -> Result<(), LangError> {
        for i in &checked.program.items {
        let mut l = new();
        let mut s = Scope::new();
        match i {
            I::Struct(d) => core.structs.push(StructDecl {
                name: d.name.clone(),
                linearity: d.linearity,
                generic_params: d.generic_params.iter().map(CoreGenericParam::from_ast).collect(),
                fields: fields(&d.fields),
                type_refs: BTreeSet::new(),
            }),
            I::Enum(d) => core.enums.push(EnumDecl {
                name: d.name.clone(),
                generic_params: d.generic_params.iter().map(CoreGenericParam::from_ast).collect(),
                variants: variants(&d.variants),
                type_refs: BTreeSet::new(),
            }),
            I::Const {
                name, ty, value, ..
            } => core.consts.push(CoreConst {
                name: name.clone(),
                ty: ty.clone(),
                value: l.expr(value, &s),
                nat_value: None,
                type_refs: BTreeSet::new(),
            }),
            I::Query(q) => core.queries.push(QueryDecl {
                name: q.name.clone(),
                params: l.params(&q.params, &mut s),
                ret_ty: q.ret_ty.clone(),
                body: l.expr(&q.body, &s),
                type_refs: BTreeSet::new(),
            }),
            I::Law(law) => core.laws.push(l.law(law)),
            I::LawGroup(g) => core.law_groups.push(CoreLawGroup {
                name: g.name.clone(),
                version: g.version.clone(),
                laws: g.laws.iter().map(|law| l.law(law)).collect(),
            }),
            I::UseLawGroup(u) => core.use_law_groups.push(CoreUseLawGroup {
                package: u.package.clone(),
                module: u.module.clone(),
                name: u.name.clone(),
                version: u.version.clone(),
            }),
            I::Relation(r) => core.relations.push(CoreRelation {
                name: r.name.clone(),
                params: l.params(&r.params, &mut s),
                proof_only: r.proof_only,
            }),
            I::Refinement(r) => core.refinements.push(CoreRefinement {
                name: r.name.clone(),
                generic_params: r
                    .generic_params
                    .iter()
                    .map(CoreGenericParam::from_ast)
                    .collect(),
                impl_ty: r.impl_ty.clone(),
                spec_ty: r.spec_ty.clone(),
                map_expr: r.map_expr.as_ref().map(lower_refinement_map).transpose()?,
                observes: r.observes.clone(),
                allow_undef: r.allow_undef.clone(),
                crash: r.crash.as_ref().map(CoreCrashClause::from_ast),
                using_groups: r
                    .using_groups
                    .iter()
                    .map(CoreUsingLawGroup::from_ast)
                    .collect(),
                type_refs: BTreeSet::new(),
            }),
            I::Abi(h) => core.abis.push(HookDecl {
                name: h.name.clone(),
                kind: h.kind,
                generic_params: h
                    .generic_params
                    .iter()
                    .map(CoreGenericParam::from_ast)
                    .collect(),
                fns: h
                    .fns
                    .iter()
                    .map(|f| HookFnSig {
                        name: f.name.clone(),
                        params: new().params(&f.params, &mut Scope::new()),
                        ret_ty: f.ret_ty.clone(),
                    })
                    .collect(),
                rules: h
                    .rules
                    .iter()
                    .map(|r| CoreAbiRuleSig {
                        name: r.name.clone(),
                        params: new().params(&r.params, &mut Scope::new()),
                        ret_ty: r.ret_ty.clone(),
                    })
                    .collect(),
                laws: h.laws.iter().map(|law| new().law(law)).collect(),
                type_refs: BTreeSet::new(),
            }),
            I::Effect(h) => {
                let mut laws = Vec::with_capacity(h.laws.len());
                for law in &h.laws {
                    let mut el = new();
                    el.current_effect = Some(&h.name);
                    laws.push(el.law(law));
                    if let Some(e) = el.error {
                        return Err(e);
                    }
                }
                core.hooks.push(HookDecl {
                    name: h.name.clone(),
                    kind: h.kind,
                    generic_params: h
                        .generic_params
                        .iter()
                        .map(CoreGenericParam::from_ast)
                        .collect(),
                    rules: Vec::new(),
                    fns: h
                        .fns
                        .iter()
                        .map(|f| HookFnSig {
                            name: f.name.clone(),
                            params: new().params(&f.params, &mut Scope::new()),
                            ret_ty: f.ret_ty.clone(),
                        })
                        .collect(),
                    laws,
                    type_refs: BTreeSet::new(),
                });
            }
            I::Machine(m) => {
                l.enter_const_params(&m.generic_params);
                let mut out = CoreMachine {
                    name: m.name.clone(),
                    template: None,
                    generic_params: m
                        .generic_params
                        .iter()
                        .map(CoreGenericParam::from_ast)
                        .collect(),
                    ifaces: m.ifaces.clone(),
                    hooks: m.hooks.clone(),
                    emits: m.emits.clone(),
                    tapes: vec![],
                    states: vec![],
                    rules: vec![],
                    type_refs: BTreeSet::new(),
                };
                for i in &m.items {
                    match i {
                        a::MachineItem::Tapes(ds, _) => {
                            out.tapes = super::check::expand_tape_decls(ds, &core.tape_groups)?;
                        }
                        a::MachineItem::States(vs, _) => out.states = variants(vs),
                        a::MachineItem::Rule(r) => {
                            // `[R, twin_0, twin_1, …]`: else twins sit right after their rule.
                            let rules = l.rule(&out, r);
                            out.rules.extend(rules);
                        }
                    }
                }
                core.machines.push(out);
            }
            _ => {}
        }
        if let Some(e) = l.error {
            return Err(e);
        }
    }
        for t in &checked.program.tests {
            let mut l = new();
            let s = Scope::new();
            core.tests.push(TestDecl {
                name: t.name.clone(),
                hook_binds: l.hooks(&t.hook_binds, &s),
                body: l.expr(&t.body, &s),
            });
            if let Some(e) = l.error {
                return Err(e);
            }
        }
        for m in mappings {
            let mut l = new();
            core.mappings.push(MappingDecl {
                name: m.name.clone(),
                src_ty: m.src_ty.clone(),
                dst_ty: m.dst_ty.clone(),
                arms: m
                    .arms
                    .iter()
                    .map(|a| MappingArm {
                        lhs: l.pat(&a.lhs, &mut Scope::new()),
                        rhs: l.pat(&a.rhs, &mut Scope::new()),
                    })
                    .collect(),
            });
        }
        Ok(())
    };
    let (rest_res, (fns_res, gram_res)) =
        if !grammars.is_empty() && checked.program.items.len() >= 32 {
            kayo_par::join(
                || lower_rest(&mut core),
                || kayo_par::join(lower_fns, lower_grammars),
            )
        } else {
            (lower_rest(&mut core), (lower_fns(), lower_grammars()))
        };
    rest_res?;
    core.fns = fns_res?;
    core.grammars = gram_res?;
    synthesize_stateless_effect_tool_fns(&mut core)?;
    Ok(core)
}

/// For any stateless machine implementing at least one `IfaceKind::Effect`, lowers each unguarded
/// rule `op` into a deterministic synthetic [`FnDecl`] using the injective
/// [`crate::lang::core_ir::synthesized_tool_fn_name`] encoding so `CoreEval`, Native, and Wasm can
/// invoke stateless tool rules through the standard `fn` pipeline.
fn synthesize_stateless_effect_tool_fns(core: &mut CoreProgramData) -> Result<(), LangError> {
    let mut existing: BTreeSet<String> = core.fns.iter().map(|f| f.name.clone()).collect();
    let mut synth: Vec<(FnDecl, Option<String>)> = Vec::new();
    for m in &core.machines {
        if !m.is_stateless() || !m.has_effect_iface(core) {
            continue;
        }
        let owner = core
            .decl_modules
            .get(a::DeclNamespace::Machine, &m.name)
            .cloned();
        for r in &m.rules {
            if r.else_of.is_some()
                || r.where_clauses
                    .iter()
                    .any(|w| !matches!(w, WhereClause::Let(..)))
            {
                continue;
            }
            let fn_name = crate::lang::core_ir::synthesized_tool_fn_name(&m.name, &r.name);
            if !existing.insert(fn_name.clone()) {
                return Err(LangError::refusal(
                    "duplicate-core-function",
                    Span::default(),
                    format!(
                        "synthesized tool function `{fn_name}` for `{}::{}` collides with an existing function",
                        m.name, r.name
                    ),
                ));
            }
            let params: Vec<Param> = r
                .input
                .iter()
                .chain(&r.extra_inputs)
                .filter_map(|(pname, ty)| {
                    r.inputs.get(pname).map(|&id| Param {
                        name: pname.clone(),
                        id,
                        ty: ty.clone(),
                    })
                })
                .collect();
            let ret_ty = r.ret_ty.clone().unwrap_or(TypeExpr::Unit);
            let mut body = r.ret_expr.clone().unwrap_or(Expr::Unit(T::Unit));
            let result_ty = body.ty().clone();
            for clause in r.where_clauses.iter().rev() {
                if let WhereClause::Let(pat, value) = clause {
                    body = Expr::Let {
                        pat: pat.clone(),
                        value: Box::new(value.clone()),
                        ty: None,
                        body: Box::new(body),
                        result_ty: result_ty.clone(),
                    };
                }
            }
            synth.push((
                FnDecl {
                    name: fn_name,
                    origin: FnOrigin::Synthesized,
                    generic_params: m.generic_params.clone(),
                    is_transparent: false,
                    is_partial: false,
                    decreases: None,
                    decreases_owner: None,
                    requires: None,
                    params,
                    ret_ty,
                    body,
                    type_refs: BTreeSet::new(),
                },
                owner.clone(),
            ));
        }
    }
    for (f, owner) in synth {
        if let Some(owner) = owner {
            core.decl_modules
                .insert((a::DeclNamespace::Value, f.name.clone()), owner);
        }
        core.fns.push(f);
    }
    Ok(())
}

/// Lowers a checked `refinement` `map = R;` naming a declared `relation` or `fn` to the named
/// reference `Const(R, Bool)`: the map is a predicate over `(Impl, Spec)` states, never a value.
fn lower_refinement_map(e: &X) -> Result<Expr, LangError> {
    match e {
        X::Var(name, _) => Ok(Expr::Const(name.clone(), T::Bool)),
        other => Err(LangError::refusal(
            "refinement-invalid-map",
            other.span(),
            "`map` must name a declared `relation` or `fn` over `(Impl, Spec)` states",
        )),
    }
}

/// Topologically order `data.consts` by direct and transitive (`fn`) constant dependencies,
/// rejecting cyclic constant definitions with `cyclic-const`.
pub(super) fn order_and_check_const_cycles(data: &mut CoreProgramData) -> Result<(), LangError> {
    let deps_map = super::analyze::const_dependencies(data);

    // DFS topological sort preserving source order where independent.
    let mut state: BTreeMap<String, u8> = BTreeMap::new(); // 0=unvisited, 1=visiting, 2=done
    let mut order: Vec<String> = Vec::with_capacity(data.consts.len());

    let names_in_order: Vec<String> = data.consts.iter().map(|c| c.name.clone()).collect();
    for name in &names_in_order {
        visit_const_dep(name, &deps_map, &mut state, &mut order)?;
    }

    let mut by_name: BTreeMap<String, CoreConst> = data
        .consts
        .drain(..)
        .map(|c| (c.name.clone(), c))
        .collect();
    for name in order {
        if let Some(c) = by_name.remove(&name) {
            data.consts.push(c);
        }
    }
    Ok(())
}

fn visit_const_dep(
    name: &str,
    deps_map: &BTreeMap<String, BTreeSet<String>>,
    state: &mut BTreeMap<String, u8>,
    order: &mut Vec<String>,
) -> Result<(), LangError> {
    match state.get(name).copied().unwrap_or(0) {
        2 => return Ok(()),
        1 => {
            return Err(LangError::refusal(
                "cyclic-const",
                Span::default(),
                format!("cyclic constant definition involving `{name}`"),
            ));
        }
        _ => {}
    }
    state.insert(name.to_owned(), 1);
    if let Some(deps) = deps_map.get(name) {
        for dep in deps {
            visit_const_dep(dep, deps_map, state, order)?;
        }
    }
    state.insert(name.to_owned(), 2);
    order.push(name.to_owned());
    Ok(())
}

fn note_var_ref(v: &VarId, out: &mut BTreeMap<u32, VarId>) {
    out.entry(v.id).or_insert_with(|| v.clone());
}

fn pat_var_refs(p: &Pat, out: &mut BTreeMap<u32, VarId>) {
    match p {
        Pat::EqVar(v) => note_var_ref(v, out),
        Pat::At(_, q) | Pat::Some(q) | Pat::Ok(q) | Pat::Err(q) | Pat::ListSingle(q) => {
            pat_var_refs(q, out);
        }
        Pat::Or(x, y) | Pat::Tuple(x, y) | Pat::ListCons { head: x, tail: y } => {
            pat_var_refs(x, out);
            pat_var_refs(y, out);
        }
        Pat::Ctor { args, .. } => {
            for q in args {
                pat_var_refs(q, out);
            }
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for f in fields {
                if let FieldPat::Named(_, q) = f {
                    pat_var_refs(q, out);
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
        | Pat::Bind(_)
        | Pat::None
        | Pat::Bits(_)
        | Pat::ListEmpty => {}
    }
}

/// Every variable that `e` reads, keyed by binder id.
fn expr_var_refs(e: &Expr, out: &mut BTreeMap<u32, VarId>) {
    match e {
        Expr::Var(v, _) | Expr::Quantifier { list_id: v, .. } => note_var_ref(v, out),
        Expr::Let { pat, .. } | Expr::IsPat { pat, .. } => pat_var_refs(pat, out),
        Expr::Match { arms, .. } => {
            for (p, _) in arms {
                pat_var_refs(p, out);
            }
        }
        Expr::TemporalMatch { clauses, .. } => {
            for c in clauses {
                match c {
                    QueryClause::RequiresForall { list_id, .. } => note_var_ref(list_id, out),
                    QueryClause::Let(p, _) => pat_var_refs(p, out),
                    QueryClause::Requires(_) => {}
                }
            }
        }
        _ => {}
    }
    super::core_ir::for_each_child(e, &mut |child| expr_var_refs(child, out));
}

/// Evaluate all top-level `const` initializers at elaboration time in topological order,
/// refusing any initializer that fails to evaluate.
pub(super) fn eval_and_seal_consts(core: &CoreProgram) -> Result<(), LangError> {
    if core.consts.is_empty() {
        return Ok(());
    }
    super::const_eval::eval_consts_for_elaboration(core)
}

struct VerifyCtx<'a> {
    structs: BTreeMap<&'a str, &'a [CoreGenericParam]>,
    enums: BTreeMap<&'a str, &'a [CoreGenericParam]>,
    machines: BTreeMap<&'a str, &'a [CoreGenericParam]>,
    fn_generics: BTreeMap<&'a str, &'a [CoreGenericParam]>,
    consts: BTreeSet<&'a str>,
    fn_arities: BTreeMap<&'a str, usize>,
    query_arities: BTreeMap<&'a str, usize>,
    law_arities: BTreeMap<&'a str, usize>,
    grammars: BTreeSet<&'a str>,
    mappings: BTreeSet<&'a str>,
    hook_ops: BTreeMap<(&'a str, &'a str), usize>,
    ctors: BTreeMap<(CtorOwner, &'a str, &'a str), Option<usize>>,
}

/// Check the contracts relied on by all consumers before computing a digest.
#[doc(hidden)]
pub fn verify_core(core: &CoreProgramData) -> Result<(), LangError> {
    verify_core_with_tests(core, &core.tests)
}

/// Perform the same complete verification as replacing the test vector in a clone.
#[doc(hidden)]
#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "exhaustive core invariant verifier across all declaration namespaces"
)]
pub fn verify_core_with_tests(core: &CoreProgramData, tests: &[TestDecl]) -> Result<(), LangError> {
    let mut fn_arities = BTreeMap::new();
    let mut fn_generics = BTreeMap::new();
    for f in &core.fns {
        if fn_arities.insert(f.name.as_str(), f.params.len()).is_some() {
            return Err(LangError::refusal(
                "duplicate-core-function",
                Span::default(),
                &f.name,
            ));
        }
    }
    for f in core.fns.iter().filter(|f| !f.generic_params.is_empty()) {
        fn_generics.insert(f.name.as_str(), f.generic_params.as_slice());
    }
    for h in &core.hooks {
        if h.kind != a::IfaceKind::Effect || !h.rules.is_empty() {
            return Err(invalid(&format!(
                "core effect `{}` is not a valid effect interface",
                h.name
            )));
        }
    }
    let mut abis = BTreeSet::new();
    for h in &core.abis {
        if h.kind != a::IfaceKind::Abi {
            return Err(invalid(&format!(
                "core abi `{}` is not an abi interface",
                h.name
            )));
        }
        if !abis.insert(h.name.as_str()) {
            return Err(invalid(&format!("duplicate core abi `{}`", h.name)));
        }
    }
    let mut consts = BTreeSet::new();
    for c in &core.consts {
        if !consts.insert(c.name.as_str()) {
            return Err(invalid(&format!("duplicate core const `{}`", c.name)));
        }
    }
    let mut query_arities = BTreeMap::new();
    for q in &core.queries {
        if query_arities.insert(q.name.as_str(), q.params.len()).is_some() {
            return Err(invalid(&format!("duplicate core query `{}`", q.name)));
        }
    }
    let mut law_arities = BTreeMap::new();
    for l in &core.laws {
        let arity = match &l.body {
            LawBody::Expr(_) => 0,
            LawBody::ForallVal { params, .. } => params.len(),
            LawBody::Steps { .. } | LawBody::Runs { .. } => 1,
        };
        if law_arities.insert(l.name.as_str(), arity).is_some() {
            return Err(invalid(&format!("duplicate core law `{}`", l.name)));
        }
    }
    for r in &core.relations {
        if law_arities.insert(r.name.as_str(), r.params.len()).is_some() {
            return Err(invalid(&format!(
                "core relation `{}` collides with a law or relation",
                r.name
            )));
        }
    }
    let mut grammars = BTreeSet::new();
    for g in &core.grammars {
        if !grammars.insert(g.name.as_str()) {
            return Err(invalid(&format!("duplicate core grammar `{}`", g.name)));
        }
        if let Some(table) = &g.lr_table
            && table.state_limit_exceeded
        {
            return Err(invalid(&format!(
                "grammar `{}` exceeded LR(1) state limit ({} states)",
                g.name, table.state_count
            )));
        }
        for tok in &g.tokens {
            if !g.token_dfas.contains_key(&tok.name)
                && crate::lang::grammar_lr::validate_token_regex_hybrid(&tok.pattern).is_err()
            {
                return Err(invalid(&format!(
                    "grammar `{}` token `{}` missing valid token regex/DFA",
                    g.name, tok.name
                )));
            }
        }
    }
    let mut mappings = BTreeSet::new();
    for m in &core.mappings {
        if !mappings.insert(m.name.as_str()) {
            return Err(invalid(&format!("duplicate core mapping `{}`", m.name)));
        }
    }
    let mut hook_names = BTreeSet::new();
    let mut hook_ops = BTreeMap::new();
    for h in &core.hooks {
        if !hook_names.insert(h.name.as_str()) {
            return Err(invalid(&format!("duplicate core hook `{}`", h.name)));
        }
        for f in &h.fns {
            if hook_ops
                .insert((h.name.as_str(), f.name.as_str()), f.params.len())
                .is_some()
            {
                return Err(invalid(&format!(
                    "duplicate core hook operation `{}.{}`",
                    h.name, f.name
                )));
            }
        }
    }
    let mut structs = BTreeMap::new();
    for s in &core.structs {
        if structs.insert(s.name.as_str(), s.generic_params.as_slice()).is_some() {
            return Err(invalid(&format!("duplicate core struct `{}`", s.name)));
        }
    }
    let mut enums = BTreeMap::new();
    let mut ctors = BTreeMap::new();
    for e in &core.enums {
        if enums.insert(e.name.as_str(), e.generic_params.as_slice()).is_some() {
            return Err(invalid(&format!("duplicate core enum `{}`", e.name)));
        }
        if structs.contains_key(e.name.as_str()) {
            return Err(invalid(&format!(
                "core type name `{}` collides across struct and enum",
                e.name
            )));
        }
        for v in &e.variants {
            let arity = match &v.kind {
                VariantKind::Unit => Some(0),
                VariantKind::Tuple(ts) => Some(ts.len()),
                VariantKind::Struct(_) => None,
            };
            if ctors
                .insert((CtorOwner::Enum, e.name.as_str(), v.name.as_str()), arity)
                .is_some()
            {
                return Err(invalid(&format!(
                    "duplicate core enum variant `{}::{}`",
                    e.name, v.name
                )));
            }
        }
    }
    let mut machines = BTreeMap::new();
    for m in &core.machines {
        if machines.insert(m.name.as_str(), m.generic_params.as_slice()).is_some() {
            return Err(invalid(&format!("duplicate core machine `{}`", m.name)));
        }
        for v in &m.states {
            let arity = match &v.kind {
                VariantKind::Unit => Some(0),
                VariantKind::Tuple(ts) => Some(ts.len()),
                VariantKind::Struct(_) => None,
            };
            if ctors
                .insert(
                    (CtorOwner::MachineState, m.name.as_str(), v.name.as_str()),
                    arity,
                )
                .is_some()
            {
                return Err(invalid(&format!(
                    "duplicate core machine state `{}::{}`",
                    m.name, v.name
                )));
            }
        }
    }
    let ctx = VerifyCtx {
        structs,
        enums,
        machines,
        fn_generics,
        consts,
        fn_arities,
        query_arities,
        law_arities,
        grammars,
        mappings,
        hook_ops,
        ctors,
    };

    verify_core_decl_types(core, &ctx)?;

    for f in &core.fns {
        let generics = &f.generic_params;
        let mut scope = BTreeSet::new();
        for p in &f.params {
            verify_type_expr(&p.ty, generics, &ctx)?;
            if !scope.insert(p.id) {
                return Err(invalid(&format!("duplicate param id in fn `{}`", f.name)));
            }
        }
        verify_type_expr(&f.ret_ty, generics, &ctx)?;
        for e in f.requires.iter().chain(&f.decreases).chain([&f.body]) {
            verify_expr(e, generics, &scope, &ctx)?;
        }
    }
    for c in &core.consts {
        verify_type_expr(&c.ty, &[], &ctx)?;
        verify_expr(&c.value, &[], &BTreeSet::new(), &ctx)?;
    }
    for q in &core.queries {
        let mut scope = BTreeSet::new();
        for p in &q.params {
            verify_type_expr(&p.ty, &[], &ctx)?;
            if !scope.insert(p.id) {
                return Err(invalid(&format!(
                    "duplicate param id in query `{}`",
                    q.name
                )));
            }
        }
        verify_type_expr(&q.ret_ty, &[], &ctx)?;
        verify_expr(&q.body, &[], &scope, &ctx)?;
    }
    for t in tests {
        let empty = BTreeSet::new();
        verify_hook_binds(&t.hook_binds, &[], &empty, &ctx)?;
        verify_expr(&t.body, &[], &empty, &ctx)?;
    }
    verify_core_v2(core, &ctx)?;
    for (l, owner_generics) in core
        .laws
        .iter()
        .map(|l| (l, &[][..]))
        .chain(
            core.hooks
                .iter()
                .flat_map(|h| h.laws.iter().map(move |l| (l, h.generic_params.as_slice()))),
        )
        .chain(
            core.abis
                .iter()
                .flat_map(|h| h.laws.iter().map(move |l| (l, h.generic_params.as_slice()))),
        )
        .chain(
            core.law_groups
                .iter()
                .flat_map(|g| g.laws.iter().map(|l| (l, &[][..]))),
        )
    {
        let mut scope: BTreeSet<u32> = l.inputs.values().copied().collect();
        match &l.body {
            LawBody::ForallVal { params, body } => {
                for p in params {
                    verify_type_expr(&p.ty, owner_generics, &ctx)?;
                    scope.insert(p.id);
                }
                verify_expr(body, owner_generics, &scope, &ctx)?;
            }
            LawBody::Expr(e) => verify_expr(e, owner_generics, &scope, &ctx)?,
            LawBody::Steps { machine, body, .. } | LawBody::Runs { machine, body, .. } => {
                let params = ctx.machines.get(machine.as_str()).copied().unwrap_or_default();
                verify_expr(body, params, &scope, &ctx)?;
            }
        }
    }
    for m in &core.machines {
        let mparams = &m.generic_params;
        for r in &m.rules {
            let mut scope: BTreeSet<u32> = r.inputs.values().copied().collect();
            if let Some(st) = &r.state_trans {
                verify_state_pat(&st.from, &mut scope)?;
            }
            for d in &r.diffs {
                verify_pat(&d.pat, &mut scope)?;
            }
            for c in &r.where_clauses {
                match c {
                    WhereClause::Requires(e) | WhereClause::Emit(e) => {
                        verify_expr(e, mparams, &scope, &ctx)?;
                    }
                    WhereClause::Let(p, e) => {
                        verify_expr(e, mparams, &scope, &ctx)?;
                        let mut bound = BTreeSet::new();
                        verify_pat(p, &mut bound)?;
                        scope.extend(bound);
                    }
                }
            }
            for e in r
                .diffs
                .iter()
                .filter_map(|d| d.after.as_ref())
                .chain(&r.ret_expr)
            {
                verify_expr(e, mparams, &scope, &ctx)?;
            }
            if let Some(st) = &r.state_trans {
                if !matches!(st.to.ty(), T::MachineState(n) if n.name == m.name) {
                    return Err(invalid("transition belongs to another machine"));
                }
                verify_expr(&st.to, mparams, &scope, &ctx)?;
            }
        }
    }
    for g in &core.grammars {
        for nt in &g.nonterms {
            let param_ids: BTreeSet<u32> = nt.params.iter().map(|p| p.id).collect();
            for r in &nt.rules {
                let mut scope = param_ids.clone();
                scope.extend(r.bindings.values().copied());
                for item in &r.items {
                    match item {
                        GrammarItem::ByteRead {
                            len_expr: Some(e), ..
                        } => verify_expr(e, &[], &scope, &ctx)?,
                        GrammarItem::TypedNonTerm { args, .. } => {
                            for e in args {
                                verify_expr(e, &[], &scope, &ctx)?;
                            }
                        }
                        GrammarItem::ByteRead { len_expr: None, .. }
                        | GrammarItem::NonTerm(_)
                        | GrammarItem::TokCap { .. }
                        | GrammarItem::Lit(_)
                        | GrammarItem::TokVariant { .. } => {}
                    }
                }
                if let Some(e) = &r.guard {
                    verify_expr(e, &[], &scope, &ctx)?;
                }
            }
        }
    }
    Ok(())
}

/// Verify only `tests` against the declarations of the sealed `program`.
///
/// Returns the same result as [`verify_core_with_tests`], whose declaration checks already
/// succeeded when `program` was sealed.
///
/// # Errors
/// Returns [`LangError`] if a test violates a Core-IR invariant.
pub fn verify_tests_against_sealed(
    program: &CoreProgram,
    tests: &[TestDecl],
) -> Result<(), LangError> {
    let ctx = sealed_verify_ctx(program);
    let empty = BTreeSet::new();
    for t in tests {
        verify_hook_binds(&t.hook_binds, &[], &empty, &ctx)?;
        verify_expr(&t.body, &[], &empty, &ctx)?;
    }
    Ok(())
}

fn sealed_verify_ctx(core: &CoreProgram) -> VerifyCtx<'_> {
    let arity = |kind: &VariantKind| match kind {
        VariantKind::Unit => Some(0),
        VariantKind::Tuple(ts) => Some(ts.len()),
        VariantKind::Struct(_) => None,
    };
    let enum_ctors = core.enums.iter().flat_map(|e| {
        e.variants.iter().map(move |v| {
            ((CtorOwner::Enum, e.name.as_str(), v.name.as_str()), arity(&v.kind))
        })
    });
    let state_ctors = core.machines.iter().flat_map(|m| {
        m.states.iter().map(move |v| {
            ((CtorOwner::MachineState, m.name.as_str(), v.name.as_str()), arity(&v.kind))
        })
    });
    let law_arities = core.laws.iter().map(|l| {
        let arity = match &l.body {
            LawBody::Expr(_) => 0,
            LawBody::ForallVal { params, .. } => params.len(),
            LawBody::Steps { .. } | LawBody::Runs { .. } => 1,
        };
        (l.name.as_str(), arity)
    });
    VerifyCtx {
        structs: core
            .structs
            .iter()
            .map(|s| (s.name.as_str(), s.generic_params.as_slice()))
            .collect(),
        enums: core
            .enums
            .iter()
            .map(|e| (e.name.as_str(), e.generic_params.as_slice()))
            .collect(),
        machines: core
            .machines
            .iter()
            .map(|m| (m.name.as_str(), m.generic_params.as_slice()))
            .collect(),
        fn_generics: core
            .fns
            .iter()
            .filter(|f| !f.generic_params.is_empty())
            .map(|f| (f.name.as_str(), f.generic_params.as_slice()))
            .collect(),
        consts: core.consts.iter().map(|c| c.name.as_str()).collect(),
        fn_arities: core.fns.iter().map(|f| (f.name.as_str(), f.params.len())).collect(),
        query_arities: core.queries.iter().map(|q| (q.name.as_str(), q.params.len())).collect(),
        law_arities: law_arities
            .chain(core.relations.iter().map(|r| (r.name.as_str(), r.params.len())))
            .collect(),
        grammars: core.grammars.iter().map(|g| g.name.as_str()).collect(),
        mappings: core.mappings.iter().map(|m| m.name.as_str()).collect(),
        hook_ops: core
            .hooks
            .iter()
            .flat_map(|h| {
                h.fns
                    .iter()
                    .map(move |f| ((h.name.as_str(), f.name.as_str()), f.params.len()))
            })
            .collect(),
        ctors: enum_ctors.chain(state_ctors).collect(),
    }
}

fn verify_state_pat(sp: &StatePat, scope: &mut BTreeSet<u32>) -> Result<(), LangError> {
    match sp {
        StatePat::Unit(_) => Ok(()),
        StatePat::Tuple(_, ps) => ps.iter().try_for_each(|p| verify_pat(p, scope)),
        StatePat::Struct(_, fs) => verify_field_pats(fs, scope),
    }
}

fn verify_field_pats(fs: &[FieldPat], scope: &mut BTreeSet<u32>) -> Result<(), LangError> {
    for f in fs {
        match f {
            FieldPat::Rest => {}
            FieldPat::Shorthand(v) => {
                scope.insert(v.id);
            }
            FieldPat::Named(_, p) => verify_pat(p, scope)?,
        }
    }
    Ok(())
}

fn verify_pat(p: &Pat, scope: &mut BTreeSet<u32>) -> Result<(), LangError> {
    match p {
        Pat::Wild
        | Pat::Int(_)
        | Pat::BigZ(_)
        | Pat::U256(_)
        | Pat::Float(_, _)
        | Pat::Bool(_)
        | Pat::Str(_)
        | Pat::None
        | Pat::ListEmpty => Ok(()),
        Pat::Bind(v) => {
            scope.insert(v.id);
            Ok(())
        }
        Pat::EqVar(v) => {
            if scope.contains(&v.id) {
                Ok(())
            } else {
                Err(invalid(&format!("unbound EqVar `{}` (#{})", v.name_hint, v.id)))
            }
        }
        Pat::At(v, inner) => {
            scope.insert(v.id);
            verify_pat(inner, scope)
        }
        Pat::Or(a, b) => {
            let mut left = scope.clone();
            let mut right = scope.clone();
            verify_pat(a, &mut left)?;
            verify_pat(b, &mut right)?;
            scope.extend(left);
            scope.extend(right);
            Ok(())
        }
        Pat::Some(q) | Pat::Ok(q) | Pat::Err(q) | Pat::ListSingle(q) => verify_pat(q, scope),
        Pat::Tuple(a, b)
        | Pat::ListCons {
            head: a,
            tail: b,
        } => {
            verify_pat(a, scope)?;
            verify_pat(b, scope)
        }
        Pat::Ctor { args, .. } => args.iter().try_for_each(|q| verify_pat(q, scope)),
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            verify_field_pats(fields, scope)
        }
        Pat::Bits(bfs) => {
            for bf in bfs {
                if let BitField::Var { name, .. } = bf {
                    scope.insert(name.id);
                }
            }
            Ok(())
        }
    }
}

fn invalid(detail: &str) -> LangError {
    LangError::refusal("invalid-core", Span::default(), detail)
}

#[inline(never)]
/// Invariants of the v2 `abi`, `relation`, `law_group` and `refinement` declarations.
fn verify_core_v2(core: &CoreProgramData, ctx: &VerifyCtx<'_>) -> Result<(), LangError> {
    for h in &core.abis {
        let params = &h.generic_params;
        let mut members = BTreeSet::new();
        for (name, tys) in h
            .fns
            .iter()
            .map(|f| (&f.name, f.params.iter().map(|p| &p.ty).chain([&f.ret_ty]).collect()))
            .chain(h.rules.iter().map(|r| {
                (
                    &r.name,
                    r.params.iter().map(|p| &p.ty).chain(&r.ret_ty).collect::<Vec<_>>(),
                )
            }))
        {
            if !members.insert(name.as_str()) {
                return Err(invalid(&format!("duplicate member `{name}` in core abi `{}`", h.name)));
            }
            tys.into_iter()
                .try_for_each(|t| verify_type_expr(t, params, ctx))?;
        }
    }
    for r in &core.relations {
        for p in &r.params {
            verify_type_expr(&p.ty, &[], ctx)?;
        }
    }
    let mut groups = BTreeSet::new();
    for g in &core.law_groups {
        if !groups.insert(g.name.as_str()) {
            return Err(invalid(&format!("duplicate core law_group `{}`", g.name)));
        }
        let mut members = BTreeSet::new();
        for l in &g.laws {
            if !members.insert(l.name.as_str()) {
                return Err(invalid(&format!(
                    "duplicate member `{}` in core law_group `{}`",
                    l.name, g.name
                )));
            }
        }
    }
    let relations: BTreeSet<&str> = core.relations.iter().map(|r| r.name.as_str()).collect();
    let mut refinements = BTreeSet::new();
    for r in &core.refinements {
        if !refinements.insert(r.name.as_str()) {
            return Err(invalid(&format!("duplicate core refinement `{}`", r.name)));
        }
        match &r.map_expr {
            None => {}
            Some(Expr::Const(name, T::Bool))
                if relations.contains(name.as_str())
                    || ctx.fn_arities.contains_key(name.as_str()) => {}
            Some(_) => {
                return Err(invalid(&format!(
                    "core refinement `{}` map is not a named relation or fn",
                    r.name
                )));
            }
        }
    }
    Ok(())
}

fn verify_core_decl_types(core: &CoreProgramData, ctx: &VerifyCtx<'_>) -> Result<(), LangError> {
    for s in &core.structs {
        let generics = &s.generic_params;
        for f in &s.fields {
            verify_type_expr(&f.ty, generics, ctx)?;
        }
    }
    for e in &core.enums {
        let generics = &e.generic_params;
        for v in &e.variants {
            match &v.kind {
                VariantKind::Unit => {}
                VariantKind::Tuple(ts) => {
                    for t in ts {
                        verify_type_expr(t, generics, ctx)?;
                    }
                }
                VariantKind::Struct(fs) => {
                    for f in fs {
                        verify_type_expr(&f.ty, generics, ctx)?;
                    }
                }
            }
        }
    }
    for g in &core.grammars {
        verify_named_type_ref(&g.ast_ty, &[], ctx)?;
        for tok in &g.tokens {
            verify_type_expr(&tok.ty, &[], ctx)?;
        }
        for nt in &g.nonterms {
            if !nt.ast_ty.is_empty() {
                verify_named_type_ref(&nt.ast_ty, &[], ctx)?;
            }
        }
    }
    Ok(())
}

fn verify_named_type_ref(
    name: &str,
    params: &[CoreGenericParam],
    ctx: &VerifyCtx<'_>,
) -> Result<(), LangError> {
    if matches!(
        name,
        "Unit"
            | "Bool"
            | "Str"
            | "Bytes"
            | "Int"
            | "U8"
            | "U16"
            | "U32"
            | "U64"
            | "I64"
            | "U256"
            | "F32"
            | "F64"
            | "Span"
            | "Cst"
            | "SyntaxArena"
            | "Step"
            | "Tapes"
            | "State"
    ) || params.iter().any(|p| p.name() == name)
        || ctx.structs.contains_key(name)
        || ctx.enums.contains_key(name)
        || ctx.machines.contains_key(name)
    {
        Ok(())
    } else {
        Err(invalid(&format!("dangling type reference `{name}`")))
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn verify_type_expr(
    ty: &TypeExpr,
    params: &[CoreGenericParam],
    ctx: &VerifyCtx<'_>,
) -> Result<(), LangError> {
    match ty {
        TypeExpr::Unit
        | TypeExpr::Bool
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256
        | TypeExpr::Int
        | TypeExpr::F32
        | TypeExpr::F64
        | TypeExpr::Str
        | TypeExpr::Bytes => Ok(()),
        TypeExpr::ConstNat(expr) => {
            Err(invalid(&format!("const `Nat` {expr} is used where a type is expected")))
        }
        TypeExpr::Option(t)
        | TypeExpr::List(t)
        | TypeExpr::Set(t)
        | TypeExpr::Trace(t)
        | TypeExpr::Pool(t)
        | TypeExpr::MachineStates(t, _) => verify_type_expr(t, params, ctx),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            verify_type_expr(a, params, ctx)?;
            verify_type_expr(b, params, ctx)
        }
        TypeExpr::Named(name, args) => {
            if let Some(p) = params.iter().find(|p| p.name() == name) {
                return if args.is_empty() && !matches!(p, CoreGenericParam::ConstNat { .. }) {
                    Ok(())
                } else {
                    Err(invalid(&format!("parameter `{name}` is not a type")))
                };
            }
            verify_named_type_ref(name, params, ctx)?;
            let Some(decl) = ctx.type_params(name) else {
                return args.iter().try_for_each(|a| verify_type_expr(a, params, ctx));
            };
            verify_arity(name, decl, args.len())?;
            decl.iter().zip(args).try_for_each(|(p, a)| {
                let nat = if let TypeExpr::ConstNat(e) = a {
                    Some(e.clone())
                } else if let TypeExpr::Named(n, ts) = a
                    && ts.is_empty()
                    && is_const_param(n, params)
                {
                    Some(a::ConstNatExpr::var(n.clone()))
                } else {
                    None
                };
                match nat {
                    Some(e) => verify_nat(&e, p, params),
                    None if matches!(p, CoreGenericParam::ConstNat { .. }) => Err(ill_kinded(p)),
                    None => verify_type_expr(a, params, ctx),
                }
            })
        }
    }
}

impl<'a> VerifyCtx<'a> {
    /// Generic parameters of the `struct`, `enum` or machine `name`.
    fn type_params(&self, name: &str) -> Option<&'a [CoreGenericParam]> {
        [&self.structs, &self.enums, &self.machines]
            .into_iter()
            .find_map(|decls| decls.get(name).copied())
    }
}

fn is_const_param(name: &str, params: &[CoreGenericParam]) -> bool {
    params
        .iter()
        .any(|p| matches!(p, CoreGenericParam::ConstNat { name: n, .. } if n == name))
}

fn verify_arity(name: &str, decl: &[CoreGenericParam], found: usize) -> Result<(), LangError> {
    if decl.len() == found {
        Ok(())
    } else {
        Err(invalid(&format!(
            "`{name}` takes {} generic argument(s), found {found}",
            decl.len()
        )))
    }
}

fn ill_kinded(p: &CoreGenericParam) -> LangError {
    invalid(&format!("ill-kinded argument of generic parameter `{}`", p.name()))
}

/// Checks the const argument `e` of the parameter `p` in the scope of `params`.
fn verify_nat(
    e: &a::ConstNatExpr,
    p: &CoreGenericParam,
    params: &[CoreGenericParam],
) -> Result<(), LangError> {
    let CoreGenericParam::ConstNat { name, min } = p else {
        return Err(ill_kinded(p));
    };
    if let Some(v) = e.vars().find(|v| !is_const_param(v, params)) {
        return Err(invalid(&format!("unbound const parameter {v}")));
    }
    let bounds: NatBounds = params
        .iter()
        .filter_map(|p| match p {
            CoreGenericParam::ConstNat { name, min } => Some((name.clone(), *min)),
            CoreGenericParam::Type { .. } | CoreGenericParam::RefBound { .. } => None,
        })
        .collect();
    if nat_at_least(e, *min, &bounds) {
        Ok(())
    } else {
        Err(invalid(&format!("const argument {e} of `{name}` can be less than {min}")))
    }
}

/// Checks the argument type `t` of the parameter `p` in the scope of `params`.
fn verify_type_arg(
    t: &T,
    p: &CoreGenericParam,
    params: &[CoreGenericParam],
    ctx: &VerifyCtx<'_>,
) -> Result<(), LangError> {
    match t {
        T::Nat(e) => verify_nat(e, p, params),
        _ if matches!(p, CoreGenericParam::ConstNat { .. }) => Err(ill_kinded(p)),
        _ => verify_type(t, params, ctx),
    }
}

fn verify_type_args(
    name: &str,
    decl: &[CoreGenericParam],
    args: &[T],
    params: &[CoreGenericParam],
    ctx: &VerifyCtx<'_>,
) -> Result<(), LangError> {
    verify_arity(name, decl, args.len())?;
    decl.iter()
        .zip(args)
        .try_for_each(|(p, t)| verify_type_arg(t, p, params, ctx))
}

fn verify_type(
    ty: &T,
    params: &[CoreGenericParam],
    ctx: &VerifyCtx<'_>,
) -> Result<(), LangError> {
    match ty {
        T::TypeParam(p) => {
            if params.iter().any(|q| q.name() == p) && !is_const_param(p, params) {
                Ok(())
            } else {
                Err(invalid(&format!("unbound type parameter {p}")))
            }
        }
        T::List(t) | T::Option(t) | T::Set(t) => verify_type(t, params, ctx),
        T::Pair(a, b) | T::Map(a, b) | T::Result(a, b) => {
            verify_type(a, params, ctx)?;
            verify_type(b, params, ctx)
        }
        T::Struct(name, args) => match ctx.structs.get(name.as_str()) {
            Some(decl) => verify_type_args(name, decl, args, params, ctx),
            None if matches!(name.as_str(), "Span" | "Cst" | "SyntaxArena") => {
                args.iter().try_for_each(|t| verify_type(t, params, ctx))
            }
            None => Err(invalid(&format!("dangling struct type `{name}`"))),
        },
        T::Enum(name, args) => match ctx.enums.get(name.as_str()) {
            Some(decl) => verify_type_args(name, decl, args, params, ctx),
            None => match ctx.machines.get(name.as_str()) {
                Some(decl) => verify_type_args(name, decl, args, params, ctx),
                None => Err(invalid(&format!("dangling enum type `{name}`"))),
            },
        },
        T::MachineState(m) | T::Trace(m) | T::Step(m) | T::Tapes(m) => {
            let Some(decl) = ctx.machines.get(m.name.as_str()) else {
                return Err(invalid(&format!("dangling machine type `{}`", m.name)));
            };
            // The state expressions of a template name it without its own parameters.
            if m.args.is_empty() && matches!(ty, T::MachineState(_)) {
                return Ok(());
            }
            verify_generic_args(&m.name, decl, &m.args, params, ctx)
        }
        T::Nat(e) => Err(invalid(&format!(
            "const `Nat` {e} is used where a type is expected"
        ))),
        T::Unit | T::Bool | T::Str | T::Bytes | T::Int(_) | T::Float(_) => Ok(()),
    }
}

fn verify_generic_args(
    name: &str,
    decl: &[CoreGenericParam],
    args: &[CoreGenericArg],
    params: &[CoreGenericParam],
    ctx: &VerifyCtx<'_>,
) -> Result<(), LangError> {
    verify_arity(name, decl, args.len())?;
    decl.iter().zip(args).try_for_each(|(p, arg)| match arg {
        CoreGenericArg::Type(t) => verify_type_arg(t, p, params, ctx),
        CoreGenericArg::Nat(e) => verify_nat(e, p, params),
    })
}

fn int_fits_width(val: i128, w: IntWidth) -> bool {
    match w {
        IntWidth::Int => true,
        IntWidth::U256 => val >= 0,
        _ => super::val::mask_width(w, val) == val,
    }
}

#[inline(never)]
fn verify_hook_target(
    target: &QualTarget,
    resolved: bool,
    argc: usize,
    ctx: &VerifyCtx<'_>,
) -> Result<(), LangError> {
    if super::resolve::undef_label(target).is_some() {
        return if resolved || argc != 0 {
            Err(invalid("malformed `undef`"))
        } else {
            Ok(())
        };
    }
    match target {
        QualTarget::Hook { effect, op } => verify_hook_op(effect, op, argc, ctx),
        _ => Ok(()),
    }
}

fn verify_hook_op(
    effect: &str,
    op: &str,
    argc: usize,
    ctx: &VerifyCtx<'_>,
) -> Result<(), LangError> {
    if ctx.hook_ops.get(&(effect, op)) == Some(&argc) {
        Ok(())
    } else {
        Err(invalid(&format!(
            "unknown hook `{effect}::{op}` or wrong arity"
        )))
    }
}

fn verify_hook_binds(
    binds: &[HookBind],
    params: &[CoreGenericParam],
    scope: &BTreeSet<u32>,
    ctx: &VerifyCtx<'_>,
) -> Result<(), LangError> {
    for hb in binds {
        verify_hook_op(&hb.hook, &hb.op, hb.args.len(), ctx)?;
        for e in hb.args.iter().chain([&hb.result]) {
            verify_expr(e, params, scope, ctx)?;
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "exhaustive core expression verifier over all Core IR variants"
)]
fn verify_expr(
    e: &Expr,
    params: &[CoreGenericParam],
    scope: &BTreeSet<u32>,
    ctx: &VerifyCtx<'_>,
) -> Result<(), LangError> {
    verify_type(e.ty(), params, ctx)?;
    match e {
        Expr::Call {
            target,
            callee,
            generic_args,
            ..
        } => {
            let decl = match target {
                CalleeTarget::Fn(n) => ctx.fn_generics.get(n.as_str()).copied(),
                _ => None,
            };
            verify_generic_args(callee, decl.unwrap_or_default(), generic_args, params, ctx)?;
        }
        Expr::MachineInit {
            machine,
            generic_args,
            ..
        }
        | Expr::MachineRun {
            machine,
            generic_args,
            ..
        } => {
            let decl = ctx.machines.get(machine.as_str()).copied();
            verify_generic_args(machine, decl.unwrap_or_default(), generic_args, params, ctx)?;
        }
        _ => {}
    }
    match e {
        Expr::Int(v, t) => {
            let T::Int(w) = t else {
                return Err(invalid("non-integer literal type"));
            };
            if !int_fits_width(*v, *w) {
                return Err(invalid(&format!("integer literal {v} out of range for {w:?}")));
            }
            return Ok(());
        }
        Expr::Float(w, bits, t) => {
            if *t != T::Float(*w) {
                return Err(invalid("float literal width mismatch"));
            }
            if w.canonicalize_bits(*bits) != *bits {
                return Err(invalid("non-canonical float literal bits"));
            }
            return Ok(());
        }
        Expr::BigInt(s, t) => {
            let T::Int(w) = t else {
                return Err(invalid("non-integer literal type"));
            };
            let parsed: kayo_native_rt::KayoInt = s
                .parse()
                .map_err(|()| invalid(&format!("invalid bigint literal `{s}`")))?;
            let fits = match w {
                IntWidth::Int => true,
                IntWidth::U256 => parsed.checked_words().is_some(),
                _ => matches!(parsed, kayo_native_rt::KayoInt::Small(v) if int_fits_width(v, *w)),
            };
            if !fits {
                return Err(invalid(&format!("bigint literal {s} out of range for {w:?}")));
            }
            return Ok(());
        }
        Expr::Var(v, _) => {
            if !scope.contains(&v.id) {
                return Err(invalid(&format!("unbound VarId `{}` (#{})", v.name_hint, v.id)));
            }
            return Ok(());
        }
        Expr::Const(c, _) => {
            if !ctx.consts.contains(c.as_str()) {
                return Err(invalid(&format!("unknown core const `{c}`")));
            }
            return Ok(());
        }
        Expr::ConstParam { name, ty } => {
            if !is_const_param(name, params) {
                return Err(invalid(&format!("unknown const parameter `{name}`")));
            }
            if *ty != T::Int(IntWidth::Int) {
                return Err(invalid(&format!("const parameter `{name}` read at a type other than Int")));
            }
            return Ok(());
        }
        Expr::Coerce {
            src,
            value,
            result_ty,
            ..
        } => {
            if matches!(value.as_ref(), Expr::Int(..) | Expr::BigInt(..))
                || !matches!(result_ty, T::Int(dst) if dst != src)
                || value.ty() != &T::Int(*src)
            {
                return Err(invalid("ill-typed width conversion"));
            }
            return verify_expr(value, params, scope, ctx);
        }
        Expr::Try(v, kind, _) => {
            if matches!(
                (kind, v.ty()),
                (TryKind::Result, T::Option(_)) | (TryKind::Option, T::Result(..))
            ) {
                return Err(invalid("wrong try channel"));
            }
            return verify_expr(v, params, scope, ctx);
        }
        Expr::Field { base, field, .. } => {
            if matches!(base.ty(), T::Pair(..)) && !matches!(field.as_str(), "0" | "1") {
                return Err(invalid("unlowered tuple projection"));
            }
            return verify_expr(base, params, scope, ctx);
        }
        Expr::Binary {
            mode: BinaryMode::Numeric(w),
            result_ty: T::Int(t),
            lhs,
            rhs,
            ..
        } => {
            if w != t {
                return Err(invalid("arithmetic result width"));
            }
            verify_expr(lhs, params, scope, ctx)?;
            return verify_expr(rhs, params, scope, ctx);
        }
        Expr::Call {
            target,
            callee,
            args,
            ..
        } => {
            if !target.is_spelled(callee) {
                return Err(invalid(&format!(
                    "call spelled `{callee}` resolves to a different target {target:?}"
                )));
            }
            match target {
                CalleeTarget::Fn(n) => {
                    if ctx.fn_arities.get(n.as_str()) != Some(&args.len()) {
                        return Err(invalid(&format!("call target fn `{n}` missing or wrong arity")));
                    }
                }
                CalleeTarget::Query(n) => {
                    if ctx.query_arities.get(n.as_str()) != Some(&args.len()) {
                        return Err(invalid(&format!(
                            "call target query `{n}` missing or wrong arity"
                        )));
                    }
                }
                CalleeTarget::Law(n) => {
                    if ctx.law_arities.get(n.as_str()) != Some(&args.len()) {
                        return Err(invalid(&format!(
                            "call target law `{n}` missing or wrong arity"
                        )));
                    }
                }
                CalleeTarget::Grammar { grammar, .. } => {
                    if !ctx.grammars.contains(grammar.as_str()) || args.len() != 1 {
                        return Err(invalid(&format!(
                            "call target grammar `{grammar}` missing or wrong arity"
                        )));
                    }
                }
                CalleeTarget::Mapping { mapping, .. } => {
                    if !ctx.mappings.contains(mapping.as_str()) || args.len() != 1 {
                        return Err(invalid(&format!(
                            "call target mapping `{mapping}` missing or wrong arity"
                        )));
                    }
                }
                CalleeTarget::Builtin(BuiltinOp::SpanOf) => {
                    if args.len() != 1 {
                        return Err(invalid("span_of expects 1 argument"));
                    }
                }
                CalleeTarget::Builtin(_) => {
                    return Err(invalid("unsupported unqualified builtin target"));
                }
            }
            for a in args {
                verify_expr(a, params, scope, ctx)?;
            }
            return Ok(());
        }
        Expr::QualCall {
            ns,
            op,
            builtin,
            owner,
            target,
            args,
            ..
        } => {
            if builtin.is_some() && owner.is_some() {
                return Err(invalid("constructor marked as primitive"));
            }
            if !target.is_spelled(ns, op, *owner, *builtin) {
                return Err(invalid(&format!(
                    "qualified call spelled `{ns}::{op}` resolves to a different target {target:?}"
                )));
            }
            let argc = args.as_deref().map_or(0, <[Expr]>::len);
            match target {
                QualTarget::Builtin(_) => {
                    if builtin.is_none() || owner.is_some() {
                        return Err(invalid("inconsistent builtin QualTarget"));
                    }
                }
                QualTarget::Hook { .. } => {
                    verify_hook_target(target, builtin.is_some() || owner.is_some(), argc, ctx)?;
                }
                QualTarget::Ctor {
                    enum_name,
                    owner: co,
                    variant,
                } => {
                    match ctx.ctors.get(&(*co, enum_name.as_str(), variant.as_str())) {
                        Some(Some(expected)) if *expected == argc => {}
                        _ => {
                            return Err(invalid(&format!(
                                "unknown constructor `{enum_name}::{variant}` or wrong arity"
                            )));
                        }
                    }
                }
            }
            for a in args.iter().flatten() {
                verify_expr(a, params, scope, ctx)?;
            }
            return Ok(());
        }
        Expr::ListFold {
            list,
            init,
            acc_var,
            elem_var,
            body,
            ..
        } => {
            if acc_var.id == elem_var.id {
                return Err(invalid("aliased fold binders"));
            }
            verify_expr(list, params, scope, ctx)?;
            verify_expr(init, params, scope, ctx)?;
            let mut inner = scope.clone();
            inner.insert(acc_var.id);
            inner.insert(elem_var.id);
            return verify_expr(body, params, &inner, ctx);
        }
        Expr::Quantifier {
            var, list_id, pred, ..
        } => {
            if !scope.contains(&list_id.id) {
                return Err(invalid(&format!(
                    "unbound quantifier list `{}` (#{})",
                    list_id.name_hint, list_id.id
                )));
            }
            let mut inner = scope.clone();
            inner.insert(var.id);
            return verify_expr(pred, params, &inner, ctx);
        }
        Expr::Let {
            pat, value, body, ..
        } => {
            verify_expr(value, params, scope, ctx)?;
            let mut inner = scope.clone();
            let mut bound = BTreeSet::new();
            verify_pat(pat, &mut bound)?;
            inner.extend(bound);
            return verify_expr(body, params, &inner, ctx);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            verify_expr(scrutinee, params, scope, ctx)?;
            for (p, b) in arms {
                let mut inner = scope.clone();
                let mut bound = BTreeSet::new();
                verify_pat(p, &mut bound)?;
                inner.extend(bound);
                verify_expr(b, params, &inner, ctx)?;
            }
            return Ok(());
        }
        Expr::TemporalMatch {
            trace,
            s1,
            mid,
            s2,
            clauses,
            then_br,
            else_br,
            ..
        } => {
            verify_expr(trace, params, scope, ctx)?;
            let mut inner = scope.clone();
            inner.insert(s1.id);
            inner.insert(mid.id);
            inner.insert(s2.id);
            for c in clauses {
                match c {
                    QueryClause::Requires(x) => verify_expr(x, params, &inner, ctx)?,
                    QueryClause::Let(p, x) => {
                        verify_expr(x, params, &inner, ctx)?;
                        let mut bound = BTreeSet::new();
                        verify_pat(p, &mut bound)?;
                        inner.extend(bound);
                    }
                    QueryClause::RequiresForall { var, list_id, pred } => {
                        if !inner.contains(&list_id.id) {
                            return Err(invalid(&format!(
                                "unbound temporal quantifier list `{}` (#{})",
                                list_id.name_hint, list_id.id
                            )));
                        }
                        let mut sub = inner.clone();
                        sub.insert(var.id);
                        verify_expr(pred, params, &sub, ctx)?;
                    }
                }
            }
            verify_expr(then_br, params, &inner, ctx)?;
            return verify_expr(else_br, params, scope, ctx);
        }
        Expr::MachineInit {
            fields, hook_binds, ..
        } => {
            for (_, v) in fields {
                verify_expr(v, params, scope, ctx)?;
            }
            return verify_hook_binds(hook_binds, params, scope, ctx);
        }
        Expr::MachineRun {
            fields,
            handle_arms,
            hook_binds,
            ..
        } => {
            for (_, v) in fields {
                verify_expr(v, params, scope, ctx)?;
            }
            for arm in handle_arms {
                let mut group = BTreeSet::new();
                verify_state_pat(&arm.state_pat, &mut group)?;
                let mut inner = scope.clone();
                inner.extend(group);
                verify_expr(&arm.arg, params, &inner, ctx)?;
            }
            return verify_hook_binds(hook_binds, params, scope, ctx);
        }
        Expr::IsPat { expr, pat, .. } => {
            verify_expr(expr, params, scope, ctx)?;
            let mut bound = BTreeSet::new();
            return verify_pat(pat, &mut bound);
        }
        _ => {}
    }
    let mut result = Ok(());
    super::core_ir::for_each_child(e, &mut |child| {
        if result.is_ok() {
            result = verify_expr(child, params, scope, ctx);
        }
    });
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn type_parameters_are_local_to_each_declaration() {
        let core =
            crate::lang::elaborate_spec("fn id<T>(x: T) -> T { x } test t { let x = 1; x }")
                .expect("valid generic function");
        let res = core.try_reseal(|draft| {
            let Expr::Let { value, .. } = &mut draft.tests[0].body else {
                panic!("expected let")
            };
            **value = Expr::None(T::Option(Box::new(T::Struct(
                "Key".into(),
                vec![T::TypeParam("T".into())],
            ))));
        });
        assert!(matches!(
            res,
            Err(LangError::Refusal {
                code: "invalid-core",
                ..
            })
        ));
    }

    const INDEXED: &str = "struct Word<const N: Nat> { bits: U8 }
        fn succ<const N: Nat>(x: Word<N>) -> Word<N + 1> { new Word { bits: x.bits } }
        fn pred<const N: Nat >= 1>(x: Word<N>) -> Word<N - 1> { new Word { bits: x.bits } }
        fn id<T>(x: T) -> T { x }
        fn open<const K: Nat >= 2>(x: Word<K>) -> Word<K - 1> { pred(x) }
        fn closed(x: Word<4>) -> Word<5> { succ(x) }
        fn explicit(x: Word<4>) -> Word<5> { succ::<4>(x) }
        fn typed(x: U8) -> U8 { id(x) }";

    fn call_of<'c>(core: &'c CoreProgram, name: &str) -> (&'c [CoreGenericArg], &'c T) {
        let f = core.fns.iter().find(|f| f.name == name).expect("fn");
        let Expr::Call {
            generic_args,
            result_ty,
            ..
        } = &f.body
        else {
            panic!("expected a call, found {:?}", f.body)
        };
        (generic_args, result_ty)
    }

    #[test]
    fn generic_calls_carry_their_solved_arguments() {
        let core = crate::lang::elaborate_spec(INDEXED).expect("valid indexed functions");
        let lit = |n| a::ConstNatExpr::lit(n).expect("literal");
        let var = a::ConstNatExpr::var("K".into());
        let word = |e| T::Struct("Word".into(), vec![T::Nat(e)]);
        let less_one = a::ConstNatExpr::from_parts(-1, var.terms().clone());
        assert_eq!(
            call_of(&core, "open"),
            (&[CoreGenericArg::Nat(var)][..], &word(less_one))
        );
        for name in ["closed", "explicit"] {
            assert_eq!(
                call_of(&core, name),
                (&[CoreGenericArg::Nat(lit(4))][..], &word(lit(5))),
                "{name}"
            );
        }
        let byte = T::Int(crate::lang::core_ir::IntWidth::U8);
        assert_eq!(
            call_of(&core, "typed"),
            (&[CoreGenericArg::Type(byte.clone())][..], &byte)
        );
    }

    #[test]
    fn verifier_checks_the_arity_kind_and_bound_of_generic_arguments() {
        let core = crate::lang::elaborate_spec(INDEXED).expect("valid indexed functions");
        let nat = |n| CoreGenericArg::Nat(a::ConstNatExpr::lit(n).expect("literal"));
        let var = |n: &str| CoreGenericArg::Nat(a::ConstNatExpr::var(n.into()));
        for (name, args, detail) in [
            ("open", vec![], "takes 1 generic argument(s), found 0"),
            ("open", vec![nat(1), nat(1)], "takes 1 generic argument(s), found 2"),
            ("open", vec![nat(0)], "can be less than 1"),
            ("open", vec![var("Z")], "unbound const parameter Z"),
            ("open", vec![CoreGenericArg::Type(T::Bool)], "ill-kinded"),
            ("typed", vec![nat(1)], "ill-kinded"),
        ] {
            let error = core
                .try_reseal(|draft| {
                    let f = draft.fns.iter_mut().find(|f| f.name == name).expect("fn");
                    let Expr::Call { generic_args, .. } = &mut f.body else {
                        panic!("expected a call")
                    };
                    generic_args.clone_from(&args);
                })
                .expect_err(detail);
            assert_eq!(error.refusal_code(), Some("invalid-core"), "{error}");
            assert!(error.to_string().contains(detail), "{error}");
        }
    }

    #[test]
    fn sealed_test_verification_matches_full_verification() {
        let core = crate::lang::elaborate_spec(
            "struct P { a: Int }
             enum E { Unit, One(Int), Named { v: Int } }
             const K: Int = 2;
             effect H { fn op(x: Int) -> Int; }
             fn add(x: Int, y: Int) -> Int { x + y }
             machine M {
                 tapes { x: Int, }
                 states { Start, terminal Done(Int), }
                 rule go(): Start -> Done(1) { x: n => n + 1, }
             }
             query q(t: Trace<M>) -> Int { 0 }
             law add_comm: forall x: Int. add(x, 1) == add(1, x);
             test call { add(K, 1) }
             test ctor { match (E::One(3)) { E::One(n) => n, _ => 0 } }
             test record { new P { a: 1 } }
             test bound { let x = 1; add(x, x) }
             test steps { M::init({ x: 1 }).go() }",
        )
        .expect("elaborate");
        let int = || Expr::Int(1, T::Int(IntWidth::Int));
        let bound = core.tests.iter().find(|t| t.name == "bound").expect("bound");
        let Expr::Let { body: unbound, .. } = &bound.body else {
            panic!("expected let")
        };
        let call = |callee: &str, argc: usize| {
            let mut body = core.tests[0].body.clone();
            let Expr::Call { callee: name, args, .. } = &mut body else {
                panic!("expected call")
            };
            callee.clone_into(name);
            args.resize_with(argc, int);
            body
        };
        let ctor = core.tests.iter().find(|t| t.name == "ctor").expect("ctor");
        let mut wrong_variant = ctor.body.clone();
        let Expr::Match { scrutinee, .. } = &mut wrong_variant else {
            panic!("expected match")
        };
        let Expr::QualCall { target: QualTarget::Ctor { variant, .. }, .. } = &mut **scrutinee
        else {
            panic!("expected constructor")
        };
        "Named".clone_into(variant);
        let bad_bodies = [
            wrong_variant,
            (**unbound).clone(),
            call("missing", 2),
            call("add", 1),
            Expr::Int(256, T::Int(IntWidth::U8)),
            Expr::None(T::Option(Box::new(T::Struct("Missing".into(), Vec::new())))),
            Expr::None(T::Option(Box::new(T::TypeParam("T".into())))),
            Expr::None(T::Option(Box::new(T::MachineState(MachineRef::plain("Missing".to_owned()))))),
        ];
        let agree = |tests: &[TestDecl]| {
            let full = verify_core_with_tests(&core, tests).map_err(|e| e.to_string());
            let fast = verify_tests_against_sealed(&core, tests).map_err(|e| e.to_string());
            assert_eq!(fast, full);
            fast
        };
        assert_eq!(agree(&core.tests), Ok(()));
        assert_eq!(agree(&[]), Ok(()));
        for body in bad_bodies {
            let mut bad = core.tests[0].clone();
            bad.body = body.clone();
            assert!(agree(std::slice::from_ref(&bad)).is_err(), "{body:?}");
            assert!(agree(&[core.tests[0].clone(), bad]).is_err(), "{body:?}");

            let mut hooked = core.tests[0].clone();
            hooked.hook_binds.push(HookBind {
                hook: "H".into(),
                op: "op".into(),
                args: vec![int()],
                result: body.clone(),
            });
            assert!(agree(std::slice::from_ref(&hooked)).is_err(), "{body:?}");
            hooked.hook_binds[0].args = vec![body];
            hooked.hook_binds[0].result = int();
            assert!(agree(&[hooked]).is_err());
        }
    }

    #[test]
    fn repeated_at_binder_reuses_var_id() {
        let core = crate::lang::elaborate_spec(
            "fn same(p: (U8, U8)) -> Bool { match (p) { (x, x @ _) => true, _ => false } }",
        )
        .expect("valid non-linear at-pattern");
        let f = core.fns.iter().find(|f| f.name == "same").expect("fn same");
        let Expr::Match { arms, .. } = &f.body else {
            panic!("expected match body")
        };
        let Pat::Tuple(a, b) = &arms[0].0 else {
            panic!("expected tuple pattern")
        };
        let (Pat::Bind(x), Pat::At(y, _)) = (a.as_ref(), b.as_ref()) else {
            panic!("expected `(x, x @ _)`")
        };
        assert_eq!(x.id, y.id);
    }

    #[test]
    fn rule_head_threads_one_scope_across_state_and_diffs() {
        let core = crate::lang::elaborate_spec(
            "machine M {
                 tapes { x: U8, }
                 states { Start, Ready { v: U8 }, terminal Done, }
                 rule begin(): Start -> Ready { v: 7 } { x: n => n, }
                 rule set(): Ready { v } -> Done { x: v => 1, }
             }",
        )
        .expect("verify_core must accept a diff constraining a state binder");
        let m = core.machines.iter().find(|m| m.name == "M").expect("M");
        let r = m.rules.iter().find(|r| r.name == "set").expect("set");
        let Some(StateTrans {
            from: StatePat::Struct(_, fields),
            ..
        }) = &r.state_trans
        else {
            panic!("expected struct state pattern")
        };
        let [FieldPat::Shorthand(v)] = fields.as_slice() else {
            panic!("expected `Ready {{ v }}`")
        };
        let Pat::EqVar(w) = &r.diffs[0].pat else {
            panic!("the diff must constrain the state binder")
        };
        assert_eq!(v.id, w.id);
    }

    #[test]
    fn dangling_hook_bind_targets_are_refused() {
        let core = crate::lang::elaborate_spec(
            "effect H { fn op(x: Int) -> Int; }
             machine M { tapes { x: Int, } rule go() { x: n => n + 1, } }
             test on_test with { H::op(1) => 2 } { 1 == 1 }
             test on_init { M::init({ x: 1 }) with { H::op(1) => 2 } }
             test on_run { M::run({ x: 1 }) with { H::op(1) => 2 } }",
        )
        .expect("elaborate");
        assert_eq!(verify_tests_against_sealed(&core, &core.tests), Ok(()));
        let edits: [fn(&mut HookBind); 4] = [
            |h| h.hook = "Missing".into(),
            |h| h.op = "missing".into(),
            |h| h.args.clear(),
            |h| h.args.push(Expr::Int(1, T::Int(IntWidth::Int))),
        ];
        for t in &core.tests {
            for edit in edits {
                let mut bad = t.clone();
                let binds = match &mut bad.body {
                    Expr::MachineInit { hook_binds, .. } | Expr::MachineRun { hook_binds, .. } => {
                        hook_binds
                    }
                    _ => &mut bad.hook_binds,
                };
                edit(&mut binds[0]);
                let tests = [bad];
                let fast = verify_tests_against_sealed(&core, &tests).map_err(|e| e.to_string());
                let full = verify_core_with_tests(&core, &tests).map_err(|e| e.to_string());
                assert_eq!(fast, full, "{}", t.name);
                assert!(
                    fast.is_err_and(|e| e.contains("unknown hook")),
                    "{}: {:?}",
                    t.name,
                    tests[0]
                );
            }
        }
    }
}
