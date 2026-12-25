#![forbid(unsafe_code)]
//! Static type context, recursive-enum box analysis, and Rust identifier/type formatting for
//! `NativeLayer` (`A3`).

use crate::lang::core_ir::{CoreMachine, CoreProgram};
use crate::lang::core_ir::{CalleeTarget, Expr, FieldPat, Pat, TypeExpr, VarId, VariantKind};
use crate::lang::instantiate::InstantiationSpec;
use crate::lang::typed_ir::pool_repr_name;
use std::collections::{BTreeMap, BTreeSet};

/// Type lookup table built once from a sealed [`CoreProgram`].
#[derive(Debug, Clone)]
pub struct TypeCtx {
    pub(super) alternatives: Option<Box<super::schemata::Alternatives>>,
    pub(super) coverage: Option<super::coverage::Slots>,
    /// Constant types.
    pub(super) lazy: std::collections::BTreeSet<String>,
    /// Types of declared constants.
    pub consts: BTreeMap<String, TypeExpr>,
    data_params: BTreeMap<String, Vec<String>>,
    /// Struct field maps: `struct_name -> field_name -> TypeExpr`.
    pub structs: BTreeMap<String, BTreeMap<String, TypeExpr>>,
    /// Declared user enum names (including zero-variant enums).
    pub enums: BTreeSet<String>,
    /// Enum variant tuple payload types: `(enum_name, variant) -> Vec<TypeExpr>`.
    pub enum_tuples: BTreeMap<(String, String), Vec<TypeExpr>>,
    /// Enum variant struct field types: `(enum_name, variant) -> field -> TypeExpr`.
    pub enum_structs: BTreeMap<(String, String), BTreeMap<String, TypeExpr>>,
    /// Recursive enum names (self-referential fields are boxed in Rust).
    pub recursive_enums: BTreeSet<String>,
    /// Function signatures: `fn_name -> (param_types, ret_type, has_decreases)`.
    pub fns: BTreeMap<String, (Vec<TypeExpr>, TypeExpr, bool)>,
    /// Measure owner of every function with `#[decreases]`.
    pub(super) measure_owners: BTreeMap<String, String>,
    /// Per function, whether `__kayo_fn_<name>` takes each parameter as `&T`.
    pub(super) by_ref: BTreeMap<String, Vec<bool>>,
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
    /// Synthesized declarations.
    pub(super) origins: Box<crate::lang::core_ir::CoreOrigins>,
    /// Generic type parameter names currently in scope.
    pub type_params: BTreeSet<String>,
    /// Direct by-value named type dependencies (`owner -> {referenced_named_types}`), used to detect
    /// both direct and mutually recursive Rust enum cycles requiring `Box<...>`.
    pub value_deps: BTreeMap<String, BTreeSet<String>>,
    /// Struct fields stored as `Box<T>`: `struct_name -> {field_name}`.
    boxed_struct_fields: BTreeMap<String, BTreeSet<String>>,
}

impl TypeCtx {
    /// Build a [`TypeCtx`] from a sealed [`CoreProgram`].
    #[must_use]
    pub fn from_core(core: &CoreProgram) -> Self {
        let mut ctx = Self {
            coverage: None,
            alternatives: None,
            origins: core.origins.clone(),
            lazy: core
                .consts
                .iter()
                .filter(|c| !is_rust_const_init(&c.ty, &c.value))
                .map(|c| c.name.clone())
                .collect(),
            consts: BTreeMap::new(),
            data_params: core
                .structs
                .iter()
                .map(|s| (&s.name, s.generic_param_names()))
                .chain(core.enums.iter().map(|e| (&e.name, e.generic_param_names())))
                .filter(|(_, ps)| !ps.is_empty())
                .map(|(n, ps)| (n.clone(), ps))
                .collect(),
            structs: BTreeMap::new(),
            enums: BTreeSet::new(),
            enum_tuples: BTreeMap::new(),
            enum_structs: BTreeMap::new(),
            recursive_enums: BTreeSet::new(),
            fns: BTreeMap::new(),
            measure_owners: BTreeMap::new(),
            by_ref: BTreeMap::new(),
            queries: BTreeMap::new(),
            hooks: BTreeMap::new(),
            laws: BTreeMap::new(),
            grammars: BTreeMap::new(),
            machines: BTreeMap::new(),
            type_params: BTreeSet::new(),
            value_deps: BTreeMap::new(),
            boxed_struct_fields: BTreeMap::new(),
        };
        for c in &core.consts {
            ctx.consts.insert(c.name.clone(), c.ty.clone());
        }
        ctx.register_data_decls(core);
        for f in &core.fns {
            let pts = f.params.iter().map(|p| p.ty.clone()).collect();
            ctx.fns.insert(
                f.name.clone(),
                (pts, f.ret_ty.clone(), f.decreases.is_some()),
            );
            if f.decreases.is_some() {
                ctx.measure_owners
                    .insert(f.name.clone(), f.measure_owner().to_owned());
            }
        }
        for q in &core.queries {
            let pts = q.params.iter().map(|p| p.ty.clone()).collect();
            ctx.queries.insert(q.name.clone(), (pts, q.ret_ty.clone()));
        }
        for h in core.hooks.iter().filter(|h| h.generic_params.is_empty()) {
            for f in &h.fns {
                let pts = f.params.iter().map(|p| p.ty.clone()).collect();
                ctx.hooks
                    .insert((h.name.clone(), f.name.clone()), (pts, f.ret_ty.clone()));
            }
        }
        for l in &core.laws {
            let pts = match &l.body {
                crate::lang::core_ir::LawBody::Expr(_) => Vec::new(),
                crate::lang::core_ir::LawBody::ForallVal { params, .. } => {
                    params.iter().map(|p| p.ty.clone()).collect()
                }
                crate::lang::core_ir::LawBody::Steps { machine, .. }
                | crate::lang::core_ir::LawBody::Runs { machine, .. } => {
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

    /// Whether `__kayo_fn_<name>` takes parameter `index` as `&T`.
    pub(super) fn param_by_ref(&self, name: &str, index: usize) -> bool {
        self.by_ref
            .get(name)
            .and_then(|params| params.get(index))
            .is_some_and(|by_ref| *by_ref)
    }

    /// Whether the emitted call of `callee` takes argument `index` as `&T`.
    pub(super) fn call_borrows_arg(
        &self,
        callee: &str,
        target: &CalleeTarget,
        index: usize,
    ) -> bool {
        matches!(target, CalleeTarget::Fn(_) | CalleeTarget::Mapping { .. })
            && self.param_by_ref(callee, index)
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
            self.enums.insert(e.name.clone());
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
                        self.enum_structs
                            .insert((e.name.clone(), v.name.clone()), fm);
                    }
                }
            }
            if is_rec {
                self.recursive_enums.insert(e.name.clone());
            }
            self.value_deps.insert(e.name.clone(), deps);
        }
        self.boxed_struct_fields = self.find_boxed_struct_fields(core);
    }

    /// Type parameters each declared type stores inline, as indices into its parameter list.
    fn inline_params(&self, core: &CoreProgram) -> InlineParams {
        let mut stored: BTreeMap<&str, Vec<&TypeExpr>> = BTreeMap::new();
        for s in &core.structs {
            stored.insert(&s.name, s.fields.iter().map(|f| &f.ty).collect());
        }
        for e in &core.enums {
            let payloads = e.variants.iter().flat_map(|v| match &v.kind {
                VariantKind::Unit => Vec::new(),
                VariantKind::Tuple(ts) => ts.iter().collect(),
                VariantKind::Struct(fs) => fs.iter().map(|f| &f.ty).collect(),
            });
            stored.insert(
                &e.name,
                payloads
                    .filter(|ty| !self.is_boxed_field(&e.name, ty))
                    .collect(),
            );
        }
        let mut inline: InlineParams = stored
            .keys()
            .map(|name| ((*name).to_owned(), BTreeSet::new()))
            .collect();
        loop {
            let mut changed = false;
            for (name, params) in &self.data_params {
                let mut names = BTreeSet::new();
                for ty in stored.get(name.as_str()).into_iter().flatten() {
                    collect_inline_names(ty, &inline, &mut names);
                }
                let found: BTreeSet<usize> = params
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| names.contains(*p))
                    .map(|(i, _)| i)
                    .collect();
                if inline.get(name) != Some(&found) {
                    inline.insert(name.clone(), found);
                    changed = true;
                }
            }
            if !changed {
                return inline;
            }
        }
    }

    /// Struct fields on a by-value cycle that no boxed enum payload cuts.
    fn find_boxed_struct_fields(&self, core: &CoreProgram) -> BTreeMap<String, BTreeSet<String>> {
        let inline = self.inline_params(core);
        let fields: BTreeMap<&str, Vec<(&str, BTreeSet<String>)>> = core
            .structs
            .iter()
            .map(|s| {
                let params = s.generic_param_names();
                let fields = s
                    .fields
                    .iter()
                    .map(|f| {
                        let mut names = BTreeSet::new();
                        collect_inline_names(&f.ty, &inline, &mut names);
                        names.retain(|n| !params.contains(n));
                        (f.name.as_str(), names)
                    })
                    .collect();
                (s.name.as_str(), fields)
            })
            .collect();
        let reaches = |names: &BTreeSet<String>, target: &str| {
            let mut visited = BTreeSet::new();
            let mut stack: Vec<&str> = names.iter().map(String::as_str).collect();
            while let Some(cur) = stack.pop() {
                if cur == target {
                    return true;
                }
                if visited.insert(cur) {
                    let nexts = fields.get(cur).into_iter().flatten();
                    stack.extend(nexts.flat_map(|(_, ns)| ns).map(String::as_str));
                }
            }
            false
        };
        fields
            .iter()
            .map(|(owner, fs)| {
                let boxed = fs
                    .iter()
                    .filter(|(_, names)| reaches(names, owner))
                    .map(|(f, _)| (*f).to_owned())
                    .collect();
                ((*owner).to_owned(), boxed)
            })
            .collect()
    }

    /// Whether field `field` of struct `owner` is stored as `Box<T>`.
    pub(super) fn is_boxed_struct_field(&self, owner: &str, field: &str) -> bool {
        self.boxed_struct_fields
            .get(owner)
            .is_some_and(|fields| fields.contains(field))
    }

    /// Returns `true` if a field of type `ty` inside enum `owner` is boxed (breaks both direct and
    /// mutually recursive Rust value-size cycles). Struct owners use `is_boxed_struct_field`.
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

    pub(crate) fn comparison_types(lhs: &Expr, rhs: &Expr) -> (Option<TypeExpr>, Option<TypeExpr>) {
        let lt = lhs.ty().repr();
        let rt = rhs.ty().repr();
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

    pub(crate) fn member_type(&self, owner: Option<&TypeExpr>, declared: &TypeExpr) -> TypeExpr {
        if let Some(TypeExpr::Named(name, args)) = owner.map(TypeExpr::unrestricted)
            && let Some(params) = self.data_params.get(name)
        {
            crate::lang::resolve::member_type(declared, params, args)
        } else {
            declared.clone()
        }
    }

    pub(crate) fn struct_field_type(
        &self,
        name: Option<&str>,
        owner: Option<&TypeExpr>,
        field: &str,
    ) -> Option<TypeExpr> {
        let name = name.or(match owner.map(TypeExpr::unrestricted) {
            Some(TypeExpr::Named(n, _)) => Some(n.as_str()),
            _ => None,
        })?;
        if let Some(fields) = self.structs.get(name) {
            return Some(self.member_type(owner, fields.get(field)?));
        }
        if !self.is_user_type(name)
            && let Some(mname) = name.strip_suffix("Tapes")
            && let Some(m) = self.machines.get(mname)
            && let Some(t) = m.tapes.iter().find(|t| t.name == field)
        {
            return Some(t.ty.clone());
        }
        None
    }

    /// Record local variable bindings introduced by matching `pat` against type `ty`, keyed by
    /// source spelling.
    pub fn bind_pat_types(&self, pat: &Pat, ty: &TypeExpr, out: &mut BTreeMap<String, TypeExpr>) {
        self.bind_pat_keyed(pat, ty, out, |v| v.name_hint.clone());
    }

    /// Record local variable bindings introduced by matching `pat` against type `ty`, keyed by
    /// the hygienic Rust spelling [`var_ident`].
    pub fn bind_pat_idents(&self, pat: &Pat, ty: &TypeExpr, out: &mut BTreeMap<String, TypeExpr>) {
        self.bind_pat_keyed(pat, ty, out, var_ident);
    }

    fn bind_pat_keyed(
        &self,
        pat: &Pat,
        ty: &TypeExpr,
        out: &mut BTreeMap<String, TypeExpr>,
        key: fn(&VarId) -> String,
    ) {
        match pat {
            Pat::Bind(x) | Pat::EqVar(x) => {
                out.insert(key(x), ty.clone());
            }
            Pat::At(x, inner) => {
                out.insert(key(x), ty.clone());
                self.bind_pat_keyed(inner, ty, out, key);
            }
            Pat::Or(p1, p2) => {
                self.bind_pat_keyed(p1, ty, out, key);
                self.bind_pat_keyed(p2, ty, out, key);
            }
            Pat::Some(p) => {
                if let TypeExpr::Option(inner) = ty {
                    self.bind_pat_keyed(p, inner, out, key);
                }
            }
            Pat::Ok(p) => {
                if let TypeExpr::Result(ok_t, _) = ty {
                    self.bind_pat_keyed(p, ok_t, out, key);
                }
            }
            Pat::Err(p) => {
                if let TypeExpr::Result(_, err_t) = ty {
                    self.bind_pat_keyed(p, err_t, out, key);
                }
            }
            Pat::Tuple(p1, p2) => {
                if let TypeExpr::Tuple(t1, t2, ..) = ty {
                    self.bind_pat_keyed(p1, t1, out, key);
                    self.bind_pat_keyed(p2, t2, out, key);
                }
            }
            Pat::ListSingle(p) => {
                if let TypeExpr::List(inner) = ty {
                    self.bind_pat_keyed(p, inner, out, key);
                }
            }
            Pat::ListCons { head, tail, .. } => {
                if let TypeExpr::List(inner) = ty {
                    self.bind_pat_keyed(head, inner, out, key);
                    self.bind_pat_keyed(tail, ty, out, key);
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
                        self.bind_pat_keyed(p, &self.member_type(Some(ty), t), out, key);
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
                    self.bind_field_pats(fields, ty, fm, out, key);
                }
            }
            Pat::Struct { name, fields, .. } => {
                let sname = name.as_deref().or(match ty.unrestricted() {
                    TypeExpr::Named(n, _) => Some(n.as_str()),
                    _ => None,
                });
                if let Some(sn) = sname {
                    if let Some(fm) = self.structs.get(sn) {
                        self.bind_field_pats(fields, ty, fm, out, key);
                    } else if let Some(mn) = sn.strip_suffix("Tapes")
                        && let Some(m) = self.machines.get(mn)
                    {
                        let fm: BTreeMap<String, TypeExpr> = m
                            .tapes
                            .iter()
                            .map(|t| (t.name.clone(), t.ty.clone()))
                            .collect();
                        self.bind_field_pats(fields, ty, &fm, out, key);
                    }
                }
            }
            Pat::Bits(bfs) => {
                for bf in bfs {
                    if let crate::lang::core_ir::BitField::Var { name, width } = bf {
                        let ty = crate::lang::core_ir::IntWidth::for_bit_width(*width).to_type_expr();
                        out.insert(key(name), ty);
                    }
                }
            }
            _ => {}
        }
    }

    fn bind_field_pats(
        &self,
        fields: &[FieldPat],
        owner: &TypeExpr,
        fm: &BTreeMap<String, TypeExpr>,
        out: &mut BTreeMap<String, TypeExpr>,
        key: fn(&VarId) -> String,
    ) {
        for fp in fields {
            match fp {
                FieldPat::Rest => {}
                FieldPat::Shorthand(f) => {
                    if let Some(ft) = fm.get(&f.name_hint) {
                        out.insert(key(f), self.member_type(Some(owner), ft));
                    }
                }
                FieldPat::Named(f, p) => {
                    if let Some(ft) = fm.get(f) {
                        self.bind_pat_keyed(p, &self.member_type(Some(owner), ft), out, key);
                    }
                }
            }
        }
    }

    /// Name of the machine whose `{name}State` enum `machine` uses: `machine` itself, since every
    /// machine owns its state enum (see [`CoreMachine::state_enum`]).
    #[must_use]
    pub const fn state_owner<'m>(&'m self, machine: &'m str) -> &'m str {
        machine
    }

    /// Whether `name` resolves to a declared user struct or enum (not shadowed by a type param).
    #[must_use]
    pub fn is_user_type(&self, name: &str) -> bool {
        !self.type_params.contains(name)
            && (self.structs.contains_key(name) || self.enums.contains(name))
    }

    /// Rust identifier for a named type, mangling only declared user structs and enums.
    #[must_use]
    pub fn rust_named_type(&self, name: &str) -> String {
        if self.is_user_type(name) {
            mangle_user_type(name)
        } else {
            name.to_owned()
        }
    }

    /// Return a clone with `params` added to the in-scope generic type parameters.
    #[must_use]
    pub fn with_type_params(&self, params: &[String]) -> Self {
        let mut ctx = self.clone();
        ctx.type_params.extend(params.iter().cloned());
        ctx
    }
}

/// Mangle a declared user struct or enum name to avoid Rust/runtime/machine identifier collisions.
#[must_use]
pub fn mangle_user_type(name: &str) -> String {
    format!("KUser_{name}")
}

/// Hygienic Rust spelling of local binder `id` whose source spelling is `hint`: `__v{id}_{hint}`.
///
/// Binder ids are unique within a declaration, so distinct binders never share a spelling and no
/// spelling can capture a user identifier or another emitter temporary (`__t{n}_…`).
#[must_use]
pub fn local_ident(id: u32, hint: &str) -> String {
    let tail: String = hint
        .chars()
        .filter(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect();
    if tail.is_empty() {
        format!("__v{id}")
    } else {
        format!("__v{id}_{tail}")
    }
}

/// [`local_ident`] of a core binder.
#[must_use]
pub fn var_ident(v: &VarId) -> String {
    local_ident(v.id, &v.name_hint)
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

fn is_rust_const_init(ty: &TypeExpr, value: &Expr) -> bool {
    matches!(
        (ty, value),
        (TypeExpr::Bool, Expr::Bool(..))
            | (TypeExpr::Unit, Expr::Unit(..))
            | (
                TypeExpr::U8
                    | TypeExpr::U16
                    | TypeExpr::U32
                    | TypeExpr::U64
                    | TypeExpr::I64
                    | TypeExpr::U256
                    | TypeExpr::Int,
                Expr::Int(..)
            )
    )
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
        | TypeExpr::Pool(t)
        | TypeExpr::MachineStates(t, _) => ty_references_named(t, target),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, ..) => {
            ty_references_named(a, target) || ty_references_named(b, target)
        }
        _ => false,
    }
}

/// Render a [`TypeExpr`] into `#![no_std]` Rust type syntax.
#[must_use]
pub fn rust_type(ty: &TypeExpr, ctx: &TypeCtx) -> String {
    match ty {
        TypeExpr::Unit => "()".to_owned(),
        TypeExpr::Bool => "bool".to_owned(),
        TypeExpr::U8 => "u8".to_owned(),
        TypeExpr::U16 => "u16".to_owned(),
        TypeExpr::U32 => "u32".to_owned(),
        TypeExpr::U64 => "u64".to_owned(),
        TypeExpr::I64 => "i64".to_owned(),
        TypeExpr::U256 => "KayoU256".to_owned(),
        TypeExpr::F32 => "KayoF32".to_owned(),
        TypeExpr::F64 => "KayoF64".to_owned(),
        TypeExpr::Int => "KayoInt".to_owned(),
        TypeExpr::Str => "String".to_owned(),
        TypeExpr::Bytes => "KayoBytes".to_owned(),
        TypeExpr::Option(t) => format!("Option<{}>", rust_type(t, ctx)),
        TypeExpr::Result(t, e) => format!("Result<{}, {}>", rust_type(t, ctx), rust_type(e, ctx)),
        TypeExpr::List(t) => format!("Vec<{}>", rust_type(t, ctx)),
        TypeExpr::Map(k, v) => format!("BTreeMap<{}, {}>", rust_type(k, ctx), rust_type(v, ctx)),
        TypeExpr::Set(t) => format!("BTreeSet<{}>", rust_type(t, ctx)),
        TypeExpr::Tuple(a, b, ..) => format!("({}, {})", rust_type(a, ctx), rust_type(b, ctx)),
        TypeExpr::Trace(m) => {
            if let TypeExpr::Named(mn, _) = m.unrestricted() {
                format!("{mn}Trace")
            } else {
                format!("Vec<{}>", rust_type(m, ctx))
            }
        }
        TypeExpr::Pool(m) => {
            if let TypeExpr::Named(mn, args) = m.unrestricted() {
                ctx.rust_named_type(&pool_repr_name(
                    &InstantiationSpec::machine(mn, args.clone()).mangled_name(),
                ))
            } else {
                format!("BTreeMap<u64, {}>", rust_type(m, ctx))
            }
        }
        TypeExpr::Named(n, args) => {
            if ctx.type_params.contains(n) {
                return if args.is_empty() {
                    n.clone()
                } else {
                    let mapped: Vec<String> = args.iter().map(|a| rust_type(a, ctx)).collect();
                    format!("{n}<{}>", mapped.join(", "))
                };
            }
            if let Some(mname) = n.strip_suffix("__Step")
                && ctx.machines.contains_key(mname)
                && !ctx.is_user_type(n)
            {
                return format!("{mname}Step");
            }
            let rust_name = ctx.rust_named_type(n);
            if args.is_empty() {
                rust_name
            } else {
                let mapped: Vec<String> = args.iter().map(|a| rust_type(a, ctx)).collect();
                format!("{rust_name}<{}>", mapped.join(", "))
            }
        }
        TypeExpr::MachineStates(m, _) => rust_type(m, ctx),
        // Rust const-generic argument: literals and lone parameters are bare, compound linear
        // forms use a braced const expression.
        TypeExpr::ConstNat(expr) => match expr.is_lit() {
            Some(n) => n.to_string(),
            None => match expr.terms().first_key_value() {
                Some((v, 1)) if expr.constant() == 0 && expr.terms().len() == 1 => v.clone(),
                _ => format!("{{ {expr} }}"),
            },
        },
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

const STRICT_KEYWORDS: &[&str] = &[
    "as", "async", "await", "break", "const", "continue", "dyn", "else", "enum", "extern",
    "false", "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub",
    "ref", "return", "static", "struct", "trait", "true", "type", "unsafe", "use", "where",
    "while",
];
const RESERVED_KEYWORDS: &[&str] = &[
    "abstract", "become", "box", "do", "final", "gen", "macro", "override", "priv", "try",
    "typeof", "unsized", "virtual", "yield",
];
/// Keywords that Rust rejects even as raw identifiers; they are mangled with a trailing `_`.
/// `_` is deliberately absent: it stays a valid wildcard pattern.
const NOT_RAW_KEYWORDS: &[&str] = &["crate", "self", "Self", "super"];

/// Render `raw` as a standalone Rust identifier under edition 2024: strict and reserved
/// keywords become raw identifiers (`r#loop`), and keywords that cannot be raw identifiers are
/// mangled (`self` becomes `self_`). The result must never be spliced into a longer identifier;
/// use [`prefixed_ident`] for that.
#[must_use]
pub fn bare_ident(raw: &str) -> String {
    if NOT_RAW_KEYWORDS.contains(&raw) {
        format!("{raw}_")
    } else if STRICT_KEYWORDS.contains(&raw) || RESERVED_KEYWORDS.contains(&raw) {
        format!("r#{raw}")
    } else {
        raw.to_owned()
    }
}

/// Render `prefix` followed by the plain source name `raw`. A non-empty prefix keeps the result
/// clear of every keyword, so no `r#` escape is ever emitted (`__kayo_fn_loop`, never
/// `__kayo_fn_r#loop`).
#[must_use]
pub fn prefixed_ident(prefix: &str, raw: &str) -> String {
    format!("{prefix}{raw}")
}

/// Alias of [`bare_ident`] kept for emitters that only splice standalone identifiers.
#[must_use]
pub fn rust_ident(raw: &str) -> String {
    bare_ident(raw)
}

/// Source names whose [`bare_ident`] form is mangled (`self` becomes `self_`) and therefore
/// collides with another source name spelled like the mangled form. Returns each colliding pair
/// as `(mangled source name, clashing source name)`.
#[must_use]
pub fn bare_ident_collisions<'a>(
    names: impl IntoIterator<Item = &'a str>,
) -> Vec<(String, String)> {
    let names: BTreeSet<&str> = names.into_iter().collect();
    names
        .iter()
        .filter(|n| NOT_RAW_KEYWORDS.contains(*n))
        .filter_map(|n| {
            let mangled = bare_ident(n);
            names
                .contains(mangled.as_str())
                .then(|| ((*n).to_owned(), mangled))
        })
        .collect()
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
            format!(
                "KayoU256([{}u64, {}u64, {}u64, {}u64])",
                u.0[0], u.0[1], u.0[2], u.0[3]
            )
        }
        _ => format!("KayoInt::from_i128({n})"),
    }
}

type InlineParams = BTreeMap<String, BTreeSet<usize>>;

/// Names of the types a value of `ty` stores without heap indirection. Undeclared (builtin)
/// types are taken to store every argument inline.
fn collect_inline_names(ty: &TypeExpr, inline: &InlineParams, out: &mut BTreeSet<String>) {
    match ty {
        TypeExpr::Named(n, args) => {
            out.insert(n.clone());
            for (i, arg) in args.iter().enumerate() {
                if inline.get(n).is_none_or(|params| params.contains(&i)) {
                    collect_inline_names(arg, inline, out);
                }
            }
        }
        TypeExpr::Option(t) | TypeExpr::MachineStates(t, _) => {
            collect_inline_names(t, inline, out);
        }
        TypeExpr::Tuple(a, b, ..) | TypeExpr::Result(a, b) => {
            collect_inline_names(a, inline, out);
            collect_inline_names(b, inline, out);
        }
        _ => {}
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
        TypeExpr::Option(t) | TypeExpr::MachineStates(t, _) => {
            collect_direct_value_named_types(t, out);
        }
        TypeExpr::Tuple(a, b, ..) | TypeExpr::Result(a, b) => {
            collect_direct_value_named_types(a, out);
            collect_direct_value_named_types(b, out);
        }
        // `List` (`Vec`), `Map` (`BTreeMap`), `Set` (`BTreeSet`), `Trace` (`Vec`) are heap-allocated.
        _ => {}
    }
}
