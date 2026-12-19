//! Lower checked declarations while the node identities in the type table are live.
#![expect(
    clippy::many_single_char_names,
    reason = "short names for terms and patterns in syntax-directed lowering"
)]
use super::{
    LangError, Span, ast as a,
    core_ir::{
        BinOp, BinaryMode, BitField, BuiltinOp, CoreConst, CoreGrammar, CoreGrammarRule,
        CoreMachine, CoreModule, CoreNonTerm, CoreProgram, CoreTape, CoreTy, CtorOwner, EnumDecl,
        Expr, FieldDecl, FieldPat, FnDecl, GrammarItem, HandleArm, HookBind, HookDecl, HookFnSig,
        IntWidth, LawBody, LawDecl, MappingArm, MappingDecl, OverlapSummary, Param, Pat,
        QueryClause, QueryDecl, RuleDecl, StatePat, StateTrans, StructDecl, TapeDiff, TestDecl,
        TryKind, TypeExpr, VarId, VariantDecl, VariantKind, WhereClause,
    },
    stage::StageGrammar,
    typed_ir::{Ty, TypeTable, TypedProgram},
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
            Ty::Unit => Self::Unit,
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
            Ty::Trace(n) => Self::Trace(n.clone()),
            Ty::Step(n) => Self::Step(n.clone()),
            Ty::Tapes(n) => Self::Tapes(n.clone()),
            Ty::Machine(n) => Self::Struct(format!("{n}__Inst"), vec![]),
            Ty::Pool(x) => {
                if let Ty::Machine(n) = x.as_ref() {
                    Self::Struct(format!("Pool__{n}"), vec![])
                } else {
                    Self::Unknown
                }
            }
            Ty::Cst(x) => Self::Struct("Cst".into(), vec![Self::from_ty(x)]),
            Ty::Param(n) => Self::TypeParam(n.clone()),
            Ty::Var(_) | Ty::Discarded | Ty::Update(..) | Ty::Fn(..) | Ty::Effect(_) => {
                Self::Unknown
            }
        }
    }
    pub(crate) fn repr(&self) -> Option<TypeExpr> {
        use TypeExpr as R;
        let bx = |t: &Self| t.repr().map(Box::new);
        let named = |n: String| R::Named(n, vec![]);
        Some(match self {
            T::Unit => R::Unit,
            T::Bool => R::Bool,
            T::Str => R::Str,
            T::Bytes => R::Bytes,
            T::Int(w) => Ty::Int(*w).surface(),
            T::Pair(a, b) => R::pair(bx(a)?, bx(b)?),
            T::List(a) => R::List(bx(a)?),
            T::Option(a) => R::Option(bx(a)?),
            T::Set(a) => R::Set(bx(a)?),
            T::Map(a, b) => R::Map(bx(a)?, bx(b)?),
            T::Result(a, b) => R::Result(bx(a)?, bx(b)?),
            T::Struct(n, ts) | T::Enum(n, ts) => {
                R::Named(n.clone(), ts.iter().map(Self::repr).collect::<Option<_>>()?)
            }
            T::Trace(n) => R::Trace(Box::new(named(n.clone()))),
            T::Step(n) => named(format!("{n}__Step")),
            T::Tapes(n) => named(format!("{n}Tapes")),
            T::MachineState(n) => named(format!("{n}State")),
            T::TypeParam(n) => named(n.clone()),
            T::Unknown => return None,
        })
    }
}
type Scope = BTreeMap<String, VarId>;
struct Lower<'a> {
    types: &'a TypeTable,
    enums: &'a EnumSigs,
    constants: &'a BTreeMap<&'a str, &'a TypeExpr>,
    alternatives: Scope,
    next: u32,
    fresh_counter: u32,
    error: Option<LangError>,
}
impl<'a> Lower<'a> {
    fn new(checked: &'a TypedProgram<'a>, enums: &'a EnumSigs) -> Self {
        Self {
            types: checked.types(),
            constants: &checked.decls.constants,
            enums,
            alternatives: Scope::new(),
            next: 0,
            fresh_counter: 0,
            error: None,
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
    fn ty(&self, x: &X) -> T {
        self.types.expr(x).map_or(T::Unknown, T::from_ty)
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
    fn pat(&mut self, p: &P, s: &mut Scope) -> Pat {
        match p {
            P::Wild(_) => Pat::Wild,
            P::Int(n, _) => Pat::Int(*n),
            P::BigInt(n, _) => Pat::BigInt(n.clone()),
            P::Bool(b, _) => Pat::Bool(*b),
            P::Str(n, _) => Pat::Str(n.clone()),
            P::Var(n, _) => {
                if let Some(v) = s.get(n) {
                    Pat::EqVar(v.clone())
                } else {
                    Pat::Bind(self.bind(s, n))
                }
            }
            P::At(n, p, _) => Pat::At(self.bind(s, n), self.pat(p, s).into()),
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
                            name: self.bind(s, name),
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
        let result_ty = T::MachineState(m.into());
        match x {
            S::Unit(n) | S::Tuple(n, _) => Expr::QualCall {
                ns: m.into(),
                owner: Some(CtorOwner::MachineState),
                op: n.clone(),
                builtin: None,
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
            },
        }
    }
    fn lookup(&mut self, s: &Scope, n: &str) -> VarId {
        s.get(n).cloned().unwrap_or_else(|| {
            self.error = Some(LangError::refusal(
                "unbound-quantifier-list",
                Span::default(),
                n,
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
            X::Bool(b, _) => Expr::Bool(*b, result_ty),
            X::Str(n, _) => Expr::Str(n.clone(), result_ty),
            X::Var(n, _) => match s.get(n) {
                Some(v) => Expr::Var(v.clone(), result_ty),
                None => Expr::Const(n.clone(), result_ty),
            },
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
                    _ => BinaryMode::Numeric(if let T::Int(w) = result_ty {
                        w
                    } else {
                        IntWidth::Int
                    }),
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
                machine: machine.clone(),
                fields: self.fields(fields, s),
                hook_binds: self.hooks(hook_binds, s),
                handle_arms: handle_arms
                    .iter()
                    .map(|a| {
                        let mut local = Scope::new();
                        let state_pat = self.state_pat(&a.state_pat, &mut local);
                        HandleArm {
                            state_pat,
                            rule_name: a.rule_name.clone(),
                            arg: self.expr(&a.arg, &local),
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
            X::QualCall { ns, op, args, .. } => {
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
                Expr::QualCall {
                    ns: ns.clone(),
                    owner: self.enums.contains_key(ns).then_some(CtorOwner::Enum),
                    op: op.clone(),
                    builtin,
                    args: args.as_ref().map(|xs| self.args(xs, s)),
                    result_ty,
                }
            }
            X::Unconstrained(..) => Expr::Unconstrained(result_ty),
            X::Call { callee, args, .. } => Expr::Call {
                builtin: (callee == super::resolve::SPAN_OF).then_some(BuiltinOp::SpanOf),
                callee: callee.clone(),
                args: self.args(args, s),
                result_ty,
            },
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
                let list_id = self.lookup(s, list_id);
                let var = self.bind(&mut a, var);
                let pred = self.expr(pred, &a).into();
                Expr::Quantifier {
                    universal: matches!(x, X::Forall { .. }),
                    var,
                    list_id,
                    pred,
                    result_ty,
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
                Expr::TemporalMatch {
                    trace: self.expr(trace, s).into(),
                    s1: self.bind(&mut a, s1),
                    mid: self.bind(&mut a, mid),
                    s2: self.bind(&mut a, s2),
                    clauses: clauses
                        .iter()
                        .map(|c| match c {
                            a::QueryClause::Let(p, v, _) => {
                                let v = self.expr(v, &a);
                                QueryClause::Let(self.local(p, &mut a), v)
                            }
                            a::QueryClause::Requires(v, _) => {
                                QueryClause::Requires(self.expr(v, &a))
                            }
                            a::QueryClause::RequiresForall {
                                var, list_id, pred, ..
                            } => {
                                let mut b = a.clone();
                                QueryClause::RequiresForall {
                                    var: self.bind(&mut b, var),
                                    list_id: self.lookup(&a, list_id),
                                    pred: self.expr(pred, &b),
                                }
                            }
                        })
                        .collect(),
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
        let call = |ns: &str, op: &str, args: Vec<Expr>, ty: T| Expr::QualCall {
            ns: ns.into(),
            op: op.into(),
            owner: None,
            builtin: BuiltinOp::resolve(ns, op),
            args: Some(args),
            result_ty: ty,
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
            let items = Expr::Field {
                base: base.into(),
                field: "items".into(),
                result_ty: T::Unknown,
            };
            let entries = call(
                "Map",
                "entries",
                vec![items],
                if op == "len" {
                    T::List(T::Unknown.into())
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
    fn law(&mut self, l: &a::LawDecl) -> LawDecl {
        let mut s = Scope::new();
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
            } => {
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
            } => {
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
            inputs: ids(&s),
            body,
        }
    }
    fn rule(&mut self, m: &CoreMachine, r: &a::RuleDecl) -> RuleDecl {
        self.next = 0;
        self.fresh_counter = 0;
        let mut s = Scope::new();
        for t in &m.tapes {
            self.bind(&mut s, &t.name);
        }
        let mut state = Scope::new();
        let from = r
            .state_trans
            .as_ref()
            .map(|st| self.state_pat(&st.from, &mut state));
        let mut bindings = Scope::new();
        let mut diffs: Vec<_> = r
            .diffs
            .iter()
            .map(|d| TapeDiff {
                tape: d.tape.clone(),
                pat: self.pat(&d.pat, &mut bindings),
                after: None,
            })
            .collect();
        let mut inputs = ids(&s);
        s.extend(bindings);
        s.extend(state);
        for (n, _) in r.input.iter().chain(&r.extra_inputs) {
            inputs.insert(n.clone(), self.bind(&mut s, n).id);
        }
        let where_clauses = r
            .where_clauses
            .iter()
            .map(|w| match w {
                a::WhereClause::Let(p, x, _) => {
                    let v = self.expr(x, &s);
                    WhereClause::Let(self.local(p, &mut s), v)
                }
                a::WhereClause::Emit(x, _) => WhereClause::Emit(self.expr(x, &s)),
                a::WhereClause::Requires(x, _) => WhereClause::Requires(self.expr(x, &s)),
            })
            .collect();
        for (d, src) in diffs.iter_mut().zip(&r.diffs) {
            d.after = src.after.as_ref().map(|x| self.expr(x, &s));
        }
        let state_trans = from
            .zip(r.state_trans.as_ref())
            .map(|(from, st)| StateTrans {
                from,
                to: self.state(&m.name, &st.to, &s),
            });
        RuleDecl {
            name: r.name.clone(),
            inputs,
            is_override: r.is_override,
            has_input_parens: r.has_input_parens,
            input: r.input.clone(),
            extra_inputs: r.extra_inputs.clone(),
            ret_ty: r.ret_ty.clone(),
            state_trans,
            diffs,
            where_clauses,
            ret_expr: r.ret_expr.as_ref().map(|x| self.expr(x, &s)),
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
        CoreGrammar {
            name: g.name.clone(),
            source_kind: g.source_kind.clone(),
            ast_ty: g.ast_ty.clone(),
            tokens: g.tokens.clone(),
            rules: nonterms
                .iter()
                .flat_map(|nt| nt.rules.iter().cloned())
                .collect(),
            nonterms,
        }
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
    tape_groups: BTreeMap<String, Vec<CoreTape>>,
    modules: Vec<CoreModule>,
) -> Result<CoreProgram, LangError> {
    let mut core = CoreProgram {
        semantic_digest: String::new(),
        smt: super::smt_ir::Plan::default(),
        structs: vec![],
        enums: vec![],
        fns: vec![],
        consts: vec![],
        machines: vec![],
        hooks: vec![],
        mappings: vec![],
        grammars: vec![],
        laws: vec![],
        queries: vec![],
        tests: vec![],
        tape_groups,
        modules,
        decl_modules: checked.program.decl_modules.clone(),
        pub_decls: checked.program.pub_decls.clone(),
        overlaps: OverlapSummary::default(),
        fn_effects: BTreeMap::new(),
        fn_recursion: BTreeMap::new(),
    };
    let new = || Lower::new(checked, enums);
    for i in &checked.program.items {
        let mut l = new();
        let mut s = Scope::new();
        match i {
            I::Struct(d) => core.structs.push(StructDecl {
                name: d.name.clone(),
                linearity: d.linearity,
                type_params: d.type_params.clone(),
                fields: fields(&d.fields),
            }),
            I::Enum(d) => core.enums.push(EnumDecl {
                name: d.name.clone(),
                type_params: d.type_params.clone(),
                variants: variants(&d.variants),
            }),
            I::Const {
                name, ty, value, ..
            } => core.consts.push(CoreConst {
                name: name.clone(),
                ty: ty.clone(),
                value: l.expr(value, &s),
            }),
            I::Fn(f) => core.fns.push(FnDecl {
                name: f.name.clone(),
                is_partial: f.is_partial,
                type_params: f.type_params.clone(),
                params: l.params(&f.params, &mut s),
                ret_ty: f.ret_ty.clone(),
                decreases: f.decreases.as_ref().map(|x| l.expr(x, &s)),
                requires: f.requires.as_ref().map(|x| l.expr(x, &s)),
                body: l.expr(&f.body, &s),
            }),
            I::Query(q) => core.queries.push(QueryDecl {
                name: q.name.clone(),
                params: l.params(&q.params, &mut s),
                ret_ty: q.ret_ty.clone(),
                body: l.expr(&q.body, &s),
            }),
            I::Law(law) => core.laws.push(l.law(law)),
            I::Effect(h) => core.hooks.push(HookDecl {
                name: h.name.clone(),
                fns: h
                    .fns
                    .iter()
                    .map(|f| HookFnSig {
                        name: f.name.clone(),
                        params: new().params(&f.params, &mut Scope::new()),
                        ret_ty: f.ret_ty.clone(),
                    })
                    .collect(),
                laws: h.laws.iter().map(|law| new().law(law)).collect(),
            }),
            I::Machine(m) => {
                let mut out = CoreMachine {
                    name: m.name.clone(),
                    hooks: m.hooks.clone(),
                    refines: m.refines.clone(),
                    emits: m.emits.clone(),
                    tapes: vec![],
                    states: vec![],
                    rules: vec![],
                };
                for i in &m.items {
                    match i {
                        a::MachineItem::Tapes(ds, _) => {
                            out.tapes = super::check::expand_tape_decls(ds, &core.tape_groups)?;
                        }
                        a::MachineItem::States(vs, _) => out.states = variants(vs),
                        a::MachineItem::Rule(r) => {
                            let rule = l.rule(&out, r);
                            out.rules.push(rule);
                        }
                        a::MachineItem::RemoveRule(..) => unreachable!("sealed machine"),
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
    for g in grammars {
        let mut l = new();
        core.grammars.push(l.grammar(g));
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
    Ok(core)
}

/// Check the contracts relied on by all consumers before computing a digest.
pub(super) fn verify_core(core: &CoreProgram) -> Result<(), LangError> {
    let mut names = BTreeSet::new();
    for f in &core.fns {
        if !names.insert(&f.name) {
            return Err(LangError::refusal(
                "duplicate-core-function",
                Span::default(),
                &f.name,
            ));
        }
        for e in f.requires.iter().chain(&f.decreases).chain([&f.body]) {
            verify_expr(e, &f.type_params)?;
        }
    }
    for c in &core.consts {
        verify_expr(&c.value, &[])?;
    }
    for q in &core.queries {
        verify_expr(&q.body, &[])?;
    }
    for t in &core.tests {
        for h in &t.hook_binds {
            for e in h.args.iter().chain([&h.result]) {
                verify_expr(e, &[])?;
            }
        }
        verify_expr(&t.body, &[])?;
    }
    for l in core
        .laws
        .iter()
        .chain(core.hooks.iter().flat_map(|h| &h.laws))
    {
        match &l.body {
            LawBody::Expr(e)
            | LawBody::Steps { body: e, .. }
            | LawBody::Runs { body: e, .. }
            | LawBody::ForallVal { body: e, .. } => verify_expr(e, &[])?,
        }
    }
    for m in &core.machines {
        for r in &m.rules {
            for c in &r.where_clauses {
                match c {
                    WhereClause::Requires(e) | WhereClause::Let(_, e) | WhereClause::Emit(e) => {
                        verify_expr(e, &[])?;
                    }
                }
            }
            for e in r
                .diffs
                .iter()
                .filter_map(|d| d.after.as_ref())
                .chain(&r.ret_expr)
            {
                verify_expr(e, &[])?;
            }
            if let Some(st) = &r.state_trans {
                if !matches!(st.to.ty(),T::MachineState(n) if n==&m.name) {
                    return Err(invalid("transition belongs to another machine"));
                }
                verify_expr(&st.to, &[])?;
            }
        }
    }
    for g in &core.grammars {
        for r in g
            .rules
            .iter()
            .chain(g.nonterms.iter().flat_map(|nt| &nt.rules))
        {
            for item in &r.items {
                match item {
                    GrammarItem::ByteRead {
                        len_expr: Some(e), ..
                    } => verify_expr(e, &[])?,
                    GrammarItem::TypedNonTerm { args, .. } => {
                        for e in args {
                            verify_expr(e, &[])?;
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
                verify_expr(e, &[])?;
            }
        }
    }
    Ok(())
}

fn invalid(detail: &str) -> LangError {
    LangError::refusal("invalid-core", Span::default(), detail)
}

fn verify_type(ty: &T, params: &[String]) -> Result<(), LangError> {
    match ty {
        T::TypeParam(p) if !params.contains(p) => {
            Err(invalid(&format!("unbound type parameter {p}")))
        }
        T::List(t) | T::Option(t) | T::Set(t) => verify_type(t, params),
        T::Pair(a, b) | T::Map(a, b) | T::Result(a, b) => {
            verify_type(a, params)?;
            verify_type(b, params)
        }
        T::Struct(_, args) | T::Enum(_, args) => {
            args.iter().try_for_each(|t| verify_type(t, params))
        }
        T::Unit
        | T::Bool
        | T::Str
        | T::Bytes
        | T::Int(_)
        | T::MachineState(_)
        | T::Trace(_)
        | T::Step(_)
        | T::Tapes(_)
        | T::TypeParam(_)
        | T::Unknown => Ok(()),
    }
}

fn verify_expr(e: &Expr, params: &[String]) -> Result<(), LangError> {
    // CorePat carries no types. Its scrutinee and the uses of its binders carry them.
    verify_type(e.ty(), params)?;
    match e {
        Expr::Int(_, t) | Expr::BigInt(_, t) if !matches!(t, T::Int(_) | T::Unknown) => {
            return Err(invalid("non-integer literal type"));
        }
        Expr::Coerce {
            src,
            value,
            result_ty,
            ..
        } => {
            if matches!(value.as_ref(), Expr::Int(..) | Expr::BigInt(..))
                || !matches!(result_ty,T::Int(dst) if dst!=src)
                || !matches!(value.ty(), T::Unknown) && value.ty() != &T::Int(*src)
            {
                return Err(invalid("ill-typed width conversion"));
            }
        }
        Expr::Try(v, kind, _)
            if matches!(
                (kind, v.ty()),
                (TryKind::Result, T::Option(_)) | (TryKind::Option, T::Result(..))
            ) =>
        {
            return Err(invalid("wrong try channel"));
        }
        Expr::Field { base, field, .. }
            if matches!(base.ty(), T::Pair(..)) && !matches!(field.as_str(), "0" | "1") =>
        {
            return Err(invalid("unlowered tuple projection"));
        }
        Expr::Binary {
            mode: BinaryMode::Numeric(w),
            result_ty: T::Int(t),
            ..
        } if w != t => return Err(invalid("arithmetic result width")),
        Expr::QualCall {
            builtin: Some(_),
            owner: Some(_),
            ..
        } => return Err(invalid("constructor marked as primitive")),
        Expr::ListFold {
            acc_var, elem_var, ..
        } if acc_var.id == elem_var.id => return Err(invalid("aliased fold binders")),
        _ => {}
    }
    let mut result = Ok(());
    super::core_ir::for_each_child(e, &mut |child| {
        if result.is_ok() {
            result = verify_expr(child, params);
        }
    });
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn type_parameters_are_local_to_each_declaration() {
        let mut core =
            crate::lang::elaborate_spec("fn id<T>(x: T) -> T { x } test t { let x = 1; x }")
                .expect("valid generic function");
        let Expr::Let { value, .. } = &mut core.tests[0].body else {
            panic!("expected let")
        };
        **value = Expr::None(T::Option(Box::new(T::Struct(
            "Key".into(),
            vec![T::TypeParam("T".into())],
        ))));
        assert!(matches!(
            verify_core(&core),
            Err(LangError::Refusal {
                code: "invalid-core",
                ..
            })
        ));
    }
}
