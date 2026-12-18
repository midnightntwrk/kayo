#![forbid(unsafe_code)]
//! Static type context, recursive-enum box analysis, and Rust identifier/type formatting for
//! `NativeLayer` (`A3`).

use crate::lang::ast::{BinOp, Expr, FieldPat, Pat, TypeExpr, VariantKind};
use crate::lang::core_ir::{CoreMachine, CoreProgram};
use std::collections::{BTreeMap, BTreeSet};

/// Type lookup table built once from a sealed [`CoreProgram`].
#[derive(Debug, Clone)]
pub struct TypeCtx {
    verified: std::sync::Arc<crate::lang::typed_ir::CodegenTypes>,
    /// Constant types.
    pub consts: BTreeMap<String, TypeExpr>,
    /// Struct field maps: `struct_name -> field_name -> TypeExpr`.
    pub structs: BTreeMap<String, BTreeMap<String, TypeExpr>>,
    /// Enum variant tuple payload types: `(enum_name, variant) -> Vec<TypeExpr>`.
    pub enum_tuples: BTreeMap<(String, String), Vec<TypeExpr>>,
    /// Enum variant struct field types: `(enum_name, variant) -> field -> TypeExpr`.
    pub enum_structs: BTreeMap<(String, String), BTreeMap<String, TypeExpr>>,
    /// Recursive enum names (self-referential fields are boxed in Rust).
    pub recursive_enums: BTreeSet<String>,
    /// Function signatures: `fn_name -> (param_types, ret_type, has_decreases)`.
    pub fns: BTreeMap<String, (Vec<TypeExpr>, TypeExpr, bool)>,
    /// Query signatures: `query_name -> (param_types, ret_type)`.
    pub queries: BTreeMap<String, (Vec<TypeExpr>, TypeExpr)>,
    /// Hook op signatures: `(hook_name, op_name) -> (param_types, ret_type)`.
    pub hooks: BTreeMap<(String, String), (Vec<TypeExpr>, TypeExpr)>,
    /// Law parameter types (for `ForallVal` / `Steps` / `Runs`).
    pub laws: BTreeMap<String, Vec<TypeExpr>>,
    /// Grammar AST types: `grammar_name -> ast_ty_name`.
    pub grammars: BTreeMap<String, String>,
    /// Machine metadata: `machine_name -> CoreMachine`.
    pub machines: BTreeMap<String, CoreMachine>,
    /// Generic type parameter names currently in scope.
    pub type_params: BTreeSet<String>,
    /// Direct by-value named type dependencies (`owner -> {referenced_named_types}`), used to detect
    /// both direct and mutually recursive Rust enum cycles requiring `Box<...>`.
    pub value_deps: BTreeMap<String, BTreeSet<String>>,
}

impl TypeCtx {
    /// Build a [`TypeCtx`] from a sealed [`CoreProgram`].
    #[must_use]
    pub fn from_core(core: &CoreProgram) -> Self {
        let mut ctx = Self {
            verified: core.types.clone(),
            consts: BTreeMap::new(),
            structs: BTreeMap::new(),
            enum_tuples: BTreeMap::new(),
            enum_structs: BTreeMap::new(),
            recursive_enums: BTreeSet::new(),
            fns: BTreeMap::new(),
            queries: BTreeMap::new(),
            hooks: BTreeMap::new(),
            laws: BTreeMap::new(),
            grammars: BTreeMap::new(),
            machines: BTreeMap::new(),
            type_params: BTreeSet::new(),
            value_deps: BTreeMap::new(),
        };
        for c in &core.consts {
            ctx.consts.insert(c.name.clone(), c.ty.clone());
        }
        ctx.register_data_decls(core);
        for f in &core.fns {
            let pts = f.params.iter().map(|p| p.ty.clone()).collect();
            ctx.fns
                .insert(f.name.clone(), (pts, f.ret_ty.clone(), f.decreases.is_some()));
        }
        for q in &core.queries {
            let pts = q.params.iter().map(|p| p.ty.clone()).collect();
            ctx.queries.insert(q.name.clone(), (pts, q.ret_ty.clone()));
        }
        for h in &core.hooks {
            for f in &h.fns {
                let pts = f.params.iter().map(|p| p.ty.clone()).collect();
                ctx.hooks
                    .insert((h.name.clone(), f.name.clone()), (pts, f.ret_ty.clone()));
            }
        }
        for l in &core.laws {
            let pts = match &l.body {
                crate::lang::ast::LawBody::Expr(_) => Vec::new(),
                crate::lang::ast::LawBody::ForallVal { params, .. } => {
                    params.iter().map(|p| p.ty.clone()).collect()
                }
                crate::lang::ast::LawBody::Steps { machine, .. }
                | crate::lang::ast::LawBody::Runs { machine, .. } => {
                    vec![TypeExpr::Trace(Box::new(TypeExpr::Named(
                        machine.clone(),
                        Vec::new(),
                    )))]
                }
            };
            ctx.laws.insert(l.name.clone(), pts);
        }
        for g in &core.grammars {
            ctx.grammars.insert(g.name.clone(), g.ast_ty.clone());
        }
        for m in &core.machines {
            ctx.machines.insert(m.name.clone(), m.clone());
        }
        ctx
    }

    fn register_data_decls(&mut self, core: &CoreProgram) {
        for s in &core.structs {
            let mut deps = BTreeSet::new();
            let fields = s
                .fields
                .iter()
                .map(|f| {
                    collect_direct_value_named_types(&f.ty, &mut deps);
                    (f.name.clone(), f.ty.clone())
                })
                .collect();
            self.structs.insert(s.name.clone(), fields);
            self.value_deps.insert(s.name.clone(), deps);
        }
        for e in &core.enums {
            let mut is_rec = false;
            let mut deps = BTreeSet::new();
            for v in &e.variants {
                match &v.kind {
                    VariantKind::Unit => {
                        self.enum_tuples
                            .insert((e.name.clone(), v.name.clone()), Vec::new());
                    }
                    VariantKind::Tuple(ts) => {
                        for t in ts {
                            collect_direct_value_named_types(t, &mut deps);
                        }
                        if ts.iter().any(|t| ty_references_named(t, &e.name)) {
                            is_rec = true;
                        }
                        self.enum_tuples
                            .insert((e.name.clone(), v.name.clone()), ts.clone());
                    }
                    VariantKind::Struct(fs) => {
                        let mut fm = BTreeMap::new();
                        for f in fs {
                            collect_direct_value_named_types(&f.ty, &mut deps);
                            if ty_references_named(&f.ty, &e.name) {
                                is_rec = true;
                            }
                            fm.insert(f.name.clone(), f.ty.clone());
                        }
                        self.enum_structs.insert((e.name.clone(), v.name.clone()), fm);
                    }
                }
            }
            if is_rec {
                self.recursive_enums.insert(e.name.clone());
            }
            self.value_deps.insert(e.name.clone(), deps);
        }
    }

    /// Returns `true` if a field of type `ty` inside enum `owner` is boxed (breaks both direct and
    /// mutually recursive Rust value-size cycles).
    #[must_use]
    pub fn is_boxed_field(&self, owner: &str, ty: &TypeExpr) -> bool {
        let mut roots = BTreeSet::new();
        collect_direct_value_named_types(ty, &mut roots);
        roots
            .iter()
            .any(|n| n == owner || self.can_reach_by_value(n, owner))
    }

    fn can_reach_by_value(&self, start: &str, target: &str) -> bool {
        let mut visited = BTreeSet::new();
        let mut stack = vec![start];
        while let Some(cur) = stack.pop() {
            if !visited.insert(cur) {
                continue;
            }
            if let Some(nexts) = self.value_deps.get(cur) {
                for nxt in nexts {
                    if nxt == target {
                        return true;
                    }
                    stack.push(nxt.as_str());
                }
            }
        }
        false
    }

    // A wider probe cannot alias a key modulo the map's storage width.
    pub(crate) fn checked_map_probe(
        &self,
        args: &[Expr],
        locals: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
        let TypeExpr::Map(k, _) = self.infer_expr(args.first()?, locals)? else {
            return None;
        };
        if !matches!(
            *k,
            TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 | TypeExpr::I64
        ) {
            return None;
        }
        let key = args.get(1)?;
        if let Expr::Int(n, _) = key {
            let width = crate::lang::core_ir::IntWidth::from_type(&k);
            if crate::lang::core_eval::mask_width(width, *n) == *n {
                return None;
            }
        }
        (self.infer_expr(key, locals)? == TypeExpr::Int).then_some(*k)
    }

    pub(crate) fn promoted_map(
        &self,
        expr: &Expr,
        locals: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
        let Expr::QualCall {
            ns,
            op,
            args: Some(args),
            ..
        } = expr
        else {
            return None;
        };
        if ns != "Map" || op != "insert" {
            return None;
        }
        let result = self.infer_expr(expr, locals)?;
        self.widens_keys(args.first()?, Some(&result), locals)
            .then_some(result)
    }

    pub(crate) fn widens_keys(
        &self,
        map: &Expr,
        result: Option<&TypeExpr>,
        locals: &BTreeMap<String, TypeExpr>,
    ) -> bool {
        matches!(result, Some(TypeExpr::Map(k, _)) if **k == TypeExpr::Int)
            && matches!(self.infer_expr(map, locals), Some(TypeExpr::Map(k, _))
                if matches!(*k, TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 | TypeExpr::I64))
    }

    pub(crate) fn comparison_types(
        &self,
        lhs: &Expr,
        rhs: &Expr,
        locals: &BTreeMap<String, TypeExpr>,
    ) -> (Option<TypeExpr>, Option<TypeExpr>) {
        let lt = self.infer_expr(lhs, locals);
        let rt = self.infer_expr(rhs, locals);
        let operand = |expr: &Expr, ty: Option<TypeExpr>, other: &Option<TypeExpr>| {
            if let Expr::Int(n, _) = expr
                && let Some(
                    fixed @ (TypeExpr::U8
                    | TypeExpr::U16
                    | TypeExpr::U32
                    | TypeExpr::U64
                    | TypeExpr::I64),
                ) = other
            {
                let width = crate::lang::core_ir::IntWidth::from_type(fixed);
                return Some(if crate::lang::core_eval::mask_width(width, *n) == *n {
                    fixed.clone()
                } else {
                    TypeExpr::Int
                });
            }
            ty
        };
        (operand(lhs, lt.clone(), &rt), operand(rhs, rt, &lt))
    }

    /// Read verified source types before resolving target-specific representations.
    #[must_use]
    pub fn infer_expr(&self, expr: &Expr, locals: &BTreeMap<String, TypeExpr>) -> Option<TypeExpr> {
        if let Some(ty) = self.verified.get(expr) {
            return Some(ty.clone());
        }
        self.lowered_type(expr, locals)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "representation of synthetic and unresolved polymorphic nodes"
    )]
    fn lowered_type(&self, expr: &Expr, locals: &BTreeMap<String, TypeExpr>) -> Option<TypeExpr> {
        match expr {
            Expr::Unit(_) => Some(TypeExpr::Unit),
            Expr::Int(_, _) => Some(TypeExpr::Int),
            Expr::BigInt(_, _) => Some(TypeExpr::U256),
            Expr::Bool(_, _) | Expr::Forall { .. } | Expr::Exists { .. } | Expr::IsPat { .. } => {
                Some(TypeExpr::Bool)
            }
            Expr::Str(_, _) => Some(TypeExpr::Str),
            Expr::Var(x, _) => locals.get(x).or_else(|| self.consts.get(x)).cloned(),
            Expr::Some(e, _) => self.infer_expr(e, locals).map(|t| TypeExpr::Option(Box::new(t))),
            Expr::None(_)
            | Expr::Lambda { .. }
            | Expr::HandleEffect { .. }
            | Expr::Ok(_, _)
            | Expr::Err(_, _) => None,
            Expr::Tuple(a, b, sp) => {
                let more = matches!(b.as_ref(), Expr::Tuple(_, _, end) if end.end == sp.end);
                Some(TypeExpr::Tuple(
                    Box::new(self.infer_expr(a, locals)?),
                    Box::new(self.infer_expr(b, locals)?),
                    more,
                ))
            }
            Expr::List(es, _) => es
                .first()
                .and_then(|e| self.infer_expr(e, locals))
                .map(|t| TypeExpr::List(Box::new(t))),
            Expr::ListCons { head, tail, .. } => self
                .infer_expr(tail, locals)
                .or_else(|| self.infer_expr(head, locals).map(|t| TypeExpr::List(Box::new(t)))),
            Expr::StructLit { name, .. } => Some(TypeExpr::Named(name.clone(), Vec::new())),
            Expr::CtorStruct { enum_name, .. } => {
                Some(TypeExpr::Named(enum_name.clone(), Vec::new()))
            }
            Expr::MachineInit { machine, .. } | Expr::MachineRun { machine, .. } => {
                Some(TypeExpr::Trace(Box::new(TypeExpr::Named(
                    machine.clone(),
                    Vec::new(),
                ))))
            }
            Expr::MethodCall { base, .. } => self.infer_expr(base, locals),
            Expr::ListFold { list, init, elem_var, body, .. } => {
                if let Some(t) = self.infer_expr(init, locals)
                    && !matches!(t, TypeExpr::Int)
                {
                    Some(t)
                } else {
                    let mut l2 = locals.clone();
                    if let Some(TypeExpr::List(et)) = self.infer_expr(list, locals) {
                        l2.insert(elem_var.clone(), *et);
                    }
                    self.infer_expr(body, &l2)
                        .or_else(|| self.infer_expr(init, locals))
                }
            }
            Expr::Discard(inner, _) => self.infer_expr(inner, locals),
            Expr::Assert { rest, .. } => rest
                .as_deref()
                .and_then(|r| self.infer_expr(r, locals))
                .or(Some(TypeExpr::Bool)),
            Expr::Try(e, _) => match self.infer_partial_result(e, locals)? {
                PartialInferred::Known(TypeExpr::Option(inner) | TypeExpr::Result(inner, _)) => {
                    Some(*inner)
                }
                PartialInferred::Known(other) => Some(other),
                PartialInferred::ResultOk(inner) => Some(inner),
                PartialInferred::ResultErr(_) => None,
            },
            Expr::Let { pat, ty, value, body, .. } => {
                let mut l2 = locals.clone();
                if let Some(vt) = ty.as_deref().cloned().or_else(|| self.infer_expr(value, locals)) {
                    self.bind_pat_types(pat, &vt, &mut l2);
                }
                self.infer_expr(body, &l2)
            }
            Expr::If { then_br, else_br, .. } => {
                let a = self.infer_partial_result(then_br, locals);
                let b = self.infer_partial_result(else_br, locals);
                merge_partial_inferred(a, b).and_then(PartialInferred::into_known)
            }
            Expr::Match { scrutinee, arms, .. } => {
                let st = self.infer_expr(scrutinee, locals);
                let mut acc: Option<PartialInferred> = None;
                for (p, b) in arms {
                    let mut l2 = locals.clone();
                    if let Some(ref sty) = st {
                        self.bind_pat_types(p, sty, &mut l2);
                    }
                    let cur = self.infer_partial_result(b, &l2);
                    acc = merge_partial_inferred(acc, cur);
                    if let Some(PartialInferred::Known(ref t)) = acc {
                        return Some(t.clone());
                    }
                }
                acc.and_then(PartialInferred::into_known)
            }
            Expr::TemporalMatch { then_br, else_br, .. } => self
                .infer_expr(then_br, locals)
                .or_else(|| self.infer_expr(else_br, locals)),
            Expr::Unary { expr, .. } => self.infer_expr(expr, locals),
            Expr::Binary { op, lhs, rhs, .. } => self.infer_binary(*op, lhs, rhs, locals),
            Expr::Field { base, field, .. } => self.infer_field(base, field, locals),
            Expr::QualCall { ns, op, args, .. } => self.infer_qual_call(ns, op, args.as_deref(), locals),
            Expr::Call { callee, .. } => self.infer_call(callee),
        }
    }

    fn infer_partial_result(
        &self,
        expr: &Expr,
        locals: &BTreeMap<String, TypeExpr>,
    ) -> Option<PartialInferred> {
        match expr {
            Expr::Ok(e, _) => self.infer_expr(e, locals).map(PartialInferred::ResultOk),
            Expr::Err(e, _) => self.infer_expr(e, locals).map(PartialInferred::ResultErr),
            _ => self.infer_expr(expr, locals).map(PartialInferred::Known),
        }
    }

    fn infer_binary(
        &self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        locals: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
        match op {
            BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or
            | BinOp::Implies => Some(TypeExpr::Bool),
            BinOp::Concat => {
                let lt = self.infer_expr(lhs, locals);
                let rt = self.infer_expr(rhs, locals);
                if matches!(lt, Some(TypeExpr::List(_))) {
                    lt
                } else if matches!(rt, Some(TypeExpr::List(_))) {
                    rt
                } else if matches!(lt, Some(TypeExpr::Bytes)) || matches!(rt, Some(TypeExpr::Bytes)) {
                    Some(TypeExpr::Bytes)
                } else {
                    Some(TypeExpr::Str)
                }
            }
            _ => {
                let lt = self.infer_expr(lhs, locals);
                let rt = self.infer_expr(rhs, locals);
                match (lt, rt) {
                    (Some(TypeExpr::Int), Some(r)) => Some(r),
                    (Some(l), _) => Some(l),
                    (None, r) => r,
                }
            }
        }
    }

    fn infer_field(
        &self,
        base: &Expr,
        field: &str,
        locals: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
        let bt = self.infer_expr(base, locals)?;
        match bt {
            TypeExpr::Named(sname, _) => {
                if let Some(mname) = sname.strip_suffix("__Step") {
                    let m = self.machines.get(mname)?;
                    return match field {
                        "tapes" => Some(TypeExpr::Named(format!("{mname}Tapes"), Vec::new())),
                        "state" => {
                            if m.states.is_empty() {
                                Some(TypeExpr::Unit)
                            } else {
                                Some(TypeExpr::Named(format!("{mname}State"), Vec::new()))
                            }
                        }
                        "event" => m
                            .emits
                            .clone()
                            .map(|e| TypeExpr::Option(Box::new(e)))
                            .or_else(|| Some(TypeExpr::Option(Box::new(TypeExpr::Unit)))),
                        _ => None,
                    };
                }
                if let Some(mname) = sname.strip_suffix("Tapes")
                    && let Some(m) = self.machines.get(mname)
                {
                    return m.tapes.iter().find(|t| t.name == field).map(|t| t.ty.clone());
                }
                self.structs.get(&sname)?.get(field).cloned()
            }
            TypeExpr::Trace(inner) => {
                if matches!(field, "last" | "first")
                    && let TypeExpr::Named(mname, _) = *inner
                {
                    return Some(TypeExpr::Named(format!("{mname}__Step"), Vec::new()));
                }
                None
            }
            ty @ TypeExpr::Tuple(..) if field.parse::<usize>().is_ok() => {
                let idx = field.parse::<usize>().ok()?;
                ty.tuple_elem_path(idx).map(|(t, _)| t.clone())
            }
            TypeExpr::List(inner) if matches!(field, "last" | "first") => Some(*inner),
            _ => None,
        }
    }

    fn infer_cast_and_bytes_qual(ns: &str, op: &str) -> Option<TypeExpr> {
        match (ns, op) {
            ("U8" | "U32" | "U64" | "U256", "to_u8") | ("Bytes", "get_or") => Some(TypeExpr::U8),
            ("U8" | "U64", "to_u32") => Some(TypeExpr::U32),
            ("U8" | "U16" | "U32" | "I64" | "U256" | "Int", "to_u64") | ("Bytes", "len") => {
                Some(TypeExpr::U64)
            }
            ("U64", "to_i64") => Some(TypeExpr::I64),
            ("U8" | "U64" | "Int", "to_u256")
            | ("U256", "from_u64" | "from_int")
            | ("Bytes", "to_u256_be") => Some(TypeExpr::U256),
            ("U8" | "U16" | "U32" | "U64" | "I64" | "U256", "to_int") => Some(TypeExpr::Int),
            ("Int" | "U8" | "U16" | "U32" | "U64" | "I64" | "U256", "to_str")
            | ("U256", "to_hex") => Some(TypeExpr::Str),
            ("U256", "from_hex") => Some(TypeExpr::Option(Box::new(TypeExpr::U256))),
            (
                "Bytes",
                "empty" | "from_u8" | "from_list" | "zeros" | "slice" | "concat" | "from_u256_be",
            ) => Some(TypeExpr::Bytes),
            ("Bytes", "get") => Some(TypeExpr::Option(Box::new(TypeExpr::U8))),
            _ => None,
        }
    }

    #[expect(clippy::too_many_lines, reason = "exhaustive QualCall stdlib type inference for NativeLayer")]
    fn infer_qual_call(
        &self,
        ns: &str,
        op: &str,
        args: Option<&[Expr]>,
        locals: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
        if let Some(ty) = Self::infer_cast_and_bytes_qual(ns, op) {
            return Some(ty);
        }
        if let Some(w) = width_ns_type(ns) {
            return if op.starts_with("checked_") {
                Some(TypeExpr::Option(Box::new(w)))
            } else {
                Some(w)
            };
        }
        match (ns, op) {
            ("Map" | "Set", "contains")
            | ("List", "is_empty")
            | ("Str", "starts_with" | "ends_with") => Some(TypeExpr::Bool),
            ("Map" | "Set" | "List" | "Str", "len") => Some(TypeExpr::U64),
            ("Map", "insert") => args
                .and_then(|a| a.first())
                .and_then(|e| self.infer_expr(e, locals))
                .or_else(|| {
                    let a = args?;
                    let kt = self.infer_expr(a.get(1)?, locals)?;
                    let vt = self.infer_expr(a.get(2)?, locals)?;
                    if matches!(kt, TypeExpr::Int) || matches!(vt, TypeExpr::Int) {
                        None
                    } else {
                        Some(TypeExpr::Map(Box::new(kt), Box::new(vt)))
                    }
                }),
            ("Set", "insert") => args
                .and_then(|a| a.first())
                .and_then(|e| self.infer_expr(e, locals))
                .or_else(|| {
                    let a = args?;
                    let et = self.infer_expr(a.get(1)?, locals)?;
                    if matches!(et, TypeExpr::Int) {
                        None
                    } else {
                        Some(TypeExpr::Set(Box::new(et)))
                    }
                }),
            ("Map" | "Set", "remove") => {
                args.and_then(|a| a.first()).and_then(|e| self.infer_expr(e, locals))
            }
            ("Map", "get") => {
                if let Some(TypeExpr::Map(_, v)) =
                    args.and_then(|a| a.first()).and_then(|e| self.infer_expr(e, locals))
                {
                    Some(TypeExpr::Option(v))
                } else {
                    None
                }
            }
            ("Map", "entries") => {
                if let Some(TypeExpr::Map(k, v)) =
                    args.and_then(|a| a.first()).and_then(|e| self.infer_expr(e, locals))
                {
                    Some(TypeExpr::List(Box::new(TypeExpr::pair(k, v))))
                } else {
                    None
                }
            }
            ("Map", "get_or") => {
                if let Some(TypeExpr::Map(_, v)) =
                    args.and_then(|a| a.first()).and_then(|e| self.infer_expr(e, locals))
                {
                    Some(*v)
                } else {
                    args.and_then(|a| a.get(2)).and_then(|e| self.infer_expr(e, locals))
                }
            }
            ("List", "head" | "get") => {
                if let Some(TypeExpr::List(t)) =
                    args.and_then(|a| a.first()).and_then(|e| self.infer_expr(e, locals))
                {
                    Some(TypeExpr::Option(t))
                } else {
                    None
                }
            }
            ("List", "get_or") => {
                if let Some(TypeExpr::List(t)) =
                    args.and_then(|a| a.first()).and_then(|e| self.infer_expr(e, locals))
                {
                    Some(*t)
                } else {
                    args.and_then(|a| a.get(2)).and_then(|e| self.infer_expr(e, locals))
                }
            }
            ("List", "push") => args
                .and_then(|a| a.first())
                .and_then(|e| self.infer_expr(e, locals))
                .or_else(|| {
                    let a = args?;
                    let et = self.infer_expr(a.get(1)?, locals)?;
                    if matches!(et, TypeExpr::Int) {
                        None
                    } else {
                        Some(TypeExpr::List(Box::new(et)))
                    }
                }),
            ("List", "tail" | "concat" | "set" | "take" | "drop" | "reverse") => {
                args.and_then(|a| a.first()).and_then(|e| self.infer_expr(e, locals))
            }
            ("Str", "concat" | "slice" | "unescape_lit") => Some(TypeExpr::Str),
            ("Str", "strip_prefix" | "strip_suffix") => {
                Some(TypeExpr::Option(Box::new(TypeExpr::Str)))
            }
            ("Str", "byte_at") => Some(TypeExpr::Option(Box::new(TypeExpr::U8))),
            _ => {
                if let Some((_, ret)) = self.hooks.get(&(ns.to_owned(), op.to_owned())) {
                    return Some(ret.clone());
                }
                if self.enum_tuples.contains_key(&(ns.to_owned(), op.to_owned()))
                    || self.enum_structs.contains_key(&(ns.to_owned(), op.to_owned()))
                {
                    return Some(TypeExpr::Named(ns.to_owned(), Vec::new()));
                }
                None
            }
        }
    }

    fn infer_call(&self, callee: &str) -> Option<TypeExpr> {
        if let Some((_, ret, _)) = self.fns.get(callee) {
            return Some(ret.clone());
        }
        if let Some((_, ret)) = self.queries.get(callee) {
            return Some(ret.clone());
        }
        if self.laws.contains_key(callee) {
            return Some(TypeExpr::Bool);
        }
        if let Some(g) = callee.strip_suffix("_parse_str")
            && let Some(ast) = self.grammars.get(g)
        {
            return Some(TypeExpr::Option(Box::new(TypeExpr::Named(
                ast.clone(),
                Vec::new(),
            ))));
        }
        if let Some(g) = callee.strip_suffix("_lex")
            && self.grammars.contains_key(g)
        {
            return Some(TypeExpr::List(Box::new(TypeExpr::Str)));
        }
        if let Some(g) = callee.strip_suffix("_parse")
            && let Some(ast) = self.grammars.get(g)
        {
            return Some(TypeExpr::Option(Box::new(TypeExpr::Named(
                ast.clone(),
                Vec::new(),
            ))));
        }
        if let Some(g) = callee.strip_suffix("_highlight")
            && self.grammars.contains_key(g)
        {
            return Some(TypeExpr::List(Box::new(TypeExpr::pair(
                Box::new(TypeExpr::Str),
                Box::new(TypeExpr::Str),
            ))));
        }
        None
    }

    /// Record local variable bindings introduced by matching `pat` against type `ty`.
    pub fn bind_pat_types(&self, pat: &Pat, ty: &TypeExpr, out: &mut BTreeMap<String, TypeExpr>) {
        match pat {
            Pat::Var(x, _) => {
                out.insert(x.clone(), ty.clone());
            }
            Pat::At(x, inner, _) => {
                out.insert(x.clone(), ty.clone());
                self.bind_pat_types(inner, ty, out);
            }
            Pat::Or(p1, p2, _) => {
                self.bind_pat_types(p1, ty, out);
                self.bind_pat_types(p2, ty, out);
            }
            Pat::Some(p, _) => {
                if let TypeExpr::Option(inner) = ty {
                    self.bind_pat_types(p, inner, out);
                }
            }
            Pat::Ok(p, _) => {
                if let TypeExpr::Result(ok_t, _) = ty {
                    self.bind_pat_types(p, ok_t, out);
                }
            }
            Pat::Err(p, _) => {
                if let TypeExpr::Result(_, err_t) = ty {
                    self.bind_pat_types(p, err_t, out);
                }
            }
            Pat::Tuple(p1, p2, _) => {
                if let TypeExpr::Tuple(t1, t2, ..) = ty {
                    self.bind_pat_types(p1, t1, out);
                    self.bind_pat_types(p2, t2, out);
                }
            }
            Pat::ListSingle(p, _) => {
                if let TypeExpr::List(inner) = ty {
                    self.bind_pat_types(p, inner, out);
                }
            }
            Pat::ListCons { head, tail, .. } => {
                if let TypeExpr::List(inner) = ty {
                    self.bind_pat_types(head, inner, out);
                    self.bind_pat_types(tail, ty, out);
                }
            }
            Pat::Ctor {
                enum_name,
                variant,
                args,
                ..
            } => {
                if let Some(ts) = self.enum_tuples.get(&(enum_name.clone(), variant.clone())) {
                    for (p, t) in args.iter().zip(ts) {
                        self.bind_pat_types(p, t, out);
                    }
                }
            }
            Pat::CtorStruct {
                enum_name,
                variant,
                fields,
                ..
            } => {
                if let Some(fm) = self.enum_structs.get(&(enum_name.clone(), variant.clone())) {
                    self.bind_field_pats(fields, fm, out);
                }
            }
            Pat::Struct { name, fields, .. } => {
                let sname = name.as_deref().or(match ty {
                    TypeExpr::Named(n, _) => Some(n.as_str()),
                    _ => None,
                });
                if let Some(sn) = sname {
                    if let Some(fm) = self.structs.get(sn) {
                        self.bind_field_pats(fields, fm, out);
                    } else if let Some(mn) = sn.strip_suffix("Tapes")
                        && let Some(m) = self.machines.get(mn)
                    {
                        let fm: BTreeMap<String, TypeExpr> = m
                            .tapes
                            .iter()
                            .map(|t| (t.name.clone(), t.ty.clone()))
                            .collect();
                        self.bind_field_pats(fields, &fm, out);
                    }
                }
            }
            Pat::Bits(bfs, _) => {
                for bf in bfs {
                    if let crate::lang::ast::BitField::Var { name, .. } = bf {
                        out.insert(name.clone(), TypeExpr::U8);
                    }
                }
            }
            _ => {}
        }
    }

    fn bind_field_pats(
        &self,
        fields: &[FieldPat],
        fm: &BTreeMap<String, TypeExpr>,
        out: &mut BTreeMap<String, TypeExpr>,
    ) {
        for fp in fields {
            match fp {
                FieldPat::Rest => {}
                FieldPat::Shorthand(f) => {
                    if let Some(ft) = fm.get(f) {
                        out.insert(f.clone(), ft.clone());
                    }
                }
                FieldPat::Named(f, p) => {
                    if let Some(ft) = fm.get(f) {
                        self.bind_pat_types(p, ft, out);
                    }
                }
            }
        }
    }
}

/// Map a numeric width namespace (`"U8"` .. `"U256"`) to its [`TypeExpr`].
#[must_use]
pub fn width_ns_type(ns: &str) -> Option<TypeExpr> {
    match ns {
        "U8" => Some(TypeExpr::U8),
        "U16" => Some(TypeExpr::U16),
        "U32" => Some(TypeExpr::U32),
        "U64" => Some(TypeExpr::U64),
        "I64" => Some(TypeExpr::I64),
        "U256" => Some(TypeExpr::U256),
        _ => None,
    }
}

fn ty_references_named(ty: &TypeExpr, target: &str) -> bool {
    match ty {
        TypeExpr::Named(n, args) => {
            n == target || args.iter().any(|a| ty_references_named(a, target))
        }
        TypeExpr::Option(t)
        | TypeExpr::List(t)
        | TypeExpr::Set(t)
        | TypeExpr::Trace(t)
        | TypeExpr::Pool(t) => {
            ty_references_named(t, target)
        }
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, ..) => {
            ty_references_named(a, target) || ty_references_named(b, target)
        }
        _ => false,
    }
}

/// Render a [`TypeExpr`] into `#![no_std]` Rust type syntax.
#[must_use]
pub fn rust_type(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Unit => "()".to_owned(),
        TypeExpr::Bool => "bool".to_owned(),
        TypeExpr::U8 => "u8".to_owned(),
        TypeExpr::U16 => "u16".to_owned(),
        TypeExpr::U32 => "u32".to_owned(),
        TypeExpr::U64 => "u64".to_owned(),
        TypeExpr::I64 => "i64".to_owned(),
        TypeExpr::U256 => "KayoU256".to_owned(),
        TypeExpr::Int => "i128".to_owned(),
        TypeExpr::Str => "String".to_owned(),
        TypeExpr::Bytes => "KayoBytes".to_owned(),
        TypeExpr::Option(t) => format!("Option<{}>", rust_type(t)),
        TypeExpr::Result(t, e) => format!("Result<{}, {}>", rust_type(t), rust_type(e)),
        TypeExpr::List(t) => format!("Vec<{}>", rust_type(t)),
        TypeExpr::Map(k, v) => format!("BTreeMap<{}, {}>", rust_type(k), rust_type(v)),
        TypeExpr::Set(t) => format!("BTreeSet<{}>", rust_type(t)),
        TypeExpr::Tuple(a, b, ..) => format!("({}, {})", rust_type(a), rust_type(b)),
        TypeExpr::Trace(m) => {
            if let TypeExpr::Named(mn, _) = m.as_ref() {
                format!("{mn}Trace")
            } else {
                format!("Vec<{}>", rust_type(m))
            }
        }
        TypeExpr::Pool(m) => {
            if let TypeExpr::Named(mn, _) = m.as_ref() {
                format!("Pool__{mn}")
            } else {
                format!("BTreeMap<u64, {}>", rust_type(m))
            }
        }
        TypeExpr::Named(n, args) => {
            if let Some(mname) = n.strip_suffix("__Step") {
                return format!("{mname}Step");
            }
            if args.is_empty() {
                n.clone()
            } else {
                let mapped: Vec<String> = args.iter().map(rust_type).collect();
                format!("{n}<{}>", mapped.join(", "))
            }
        }
    }
}

/// Format generic type parameters `<T: Clone + PartialEq + Eq + KayoCanon, ...>`.
#[must_use]
pub fn format_type_params_bounded(tps: &[String]) -> String {
    if tps.is_empty() {
        String::new()
    } else {
        let bs: Vec<String> = tps
            .iter()
            .map(|t| format!("{t}: Clone + PartialEq + Eq + KayoCanon"))
            .collect();
        format!("<{}>", bs.join(", "))
    }
}

/// Format bare generic type parameters `<T, U>`.
#[must_use]
pub fn format_type_params(tps: &[String]) -> String {
    if tps.is_empty() {
        String::new()
    } else {
        format!("<{}>", tps.join(", "))
    }
}

/// Escape Rust reserved keywords into raw identifiers.
#[must_use]
pub fn rust_ident(raw: &str) -> String {
    match raw {
        "type" | "match" | "loop" | "ref" | "in" | "mod" | "fn" | "let" | "move" | "mut"
        | "pub" | "self" | "Self" | "super" | "crate" | "where" | "as" | "break" | "const"
        | "continue" | "else" | "enum" | "extern" | "false" | "for" | "if" | "impl" | "return"
        | "static" | "struct" | "trait" | "true" | "unsafe" | "use" | "while" | "async"
        | "await" | "dyn" | "box" | "final" | "override" => format!("r#{raw}"),
        _ => raw.to_owned(),
    }
}

/// Emit a Rust integer literal (suffixed only for explicit concrete widths; unsuffixed
/// otherwise so Rust infers exact width from surrounding types!).
#[must_use]
pub fn rust_int_lit(n: i128, ty: Option<&TypeExpr>) -> String {
    let n = ty.map_or(n, |ty| {
        crate::lang::core_eval::mask_width(crate::lang::core_ir::IntWidth::from_type(ty), n)
    });
    match ty {
        Some(TypeExpr::U8) => format!("{n}u8"),
        Some(TypeExpr::U16) => format!("{n}u16"),
        Some(TypeExpr::U32) => format!("{n}u32"),
        Some(TypeExpr::U64) => format!("{n}u64"),
        Some(TypeExpr::I64) => format!("{n}i64"),
        Some(TypeExpr::U256) => {
            let u = crate::lang::u256::KayoU256::from_i128_mod(n);
            format!("KayoU256([{}u64, {}u64, {}u64, {}u64])", u.0[0], u.0[1], u.0[2], u.0[3])
        }
        _ => n.to_string(),
    }
}

enum PartialInferred {
    Known(TypeExpr),
    ResultOk(TypeExpr),
    ResultErr(TypeExpr),
}

impl PartialInferred {
    fn into_known(self) -> Option<TypeExpr> {
        match self {
            Self::Known(t) => Some(t),
            Self::ResultOk(_) | Self::ResultErr(_) => None,
        }
    }
}

fn merge_partial_inferred(
    a: Option<PartialInferred>,
    b: Option<PartialInferred>,
) -> Option<PartialInferred> {
    match (a, b) {
        (Some(PartialInferred::Known(t)), _) | (_, Some(PartialInferred::Known(t))) => {
            Some(PartialInferred::Known(t))
        }
        (Some(PartialInferred::ResultOk(ok)), Some(PartialInferred::ResultErr(err)))
        | (Some(PartialInferred::ResultErr(err)), Some(PartialInferred::ResultOk(ok))) => {
            Some(PartialInferred::Known(TypeExpr::Result(Box::new(ok), Box::new(err))))
        }
        (Some(x), _) => Some(x),
        (None, y) => y,
    }
}

fn collect_direct_value_named_types(ty: &TypeExpr, out: &mut BTreeSet<String>) {
    match ty {
        TypeExpr::Named(n, args) => {
            out.insert(n.clone());
            for a in args {
                collect_direct_value_named_types(a, out);
            }
        }
        TypeExpr::Option(t) => collect_direct_value_named_types(t, out),
        TypeExpr::Tuple(a, b, ..) | TypeExpr::Result(a, b) => {
            collect_direct_value_named_types(a, out);
            collect_direct_value_named_types(b, out);
        }
        // `List` (`Vec`), `Map` (`BTreeMap`), `Set` (`BTreeSet`), `Trace` (`Vec`) are heap-allocated.
        _ => {}
    }
}
