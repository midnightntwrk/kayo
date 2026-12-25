//! Closes a whole program, so that no backend that executes it meets a const parameter.

use super::{
    CalleeTarget, ClosedParts, CoreGenericArg, CoreGenericParam, CoreLaw, CoreMachine, CoreProgram,
    CoreProgramData, CoreTy, DeclNamespace, Erasure, Expr, FnDecl, Instances, InstantiationSpec,
    LangError, LawBody, MAX_INSTANCES, Naming, OpenParts, Rewriter, Span, SpecializedFns,
    Templates, TypeExpr, VariantKind, collision, declared_types_mut, declares, erase_indices,
    filler, inherit_ownership, instance_name, instantiate_fn, instantiate_machine, is_closed, name_origin_machines,
    malformed, over_limit, rewrite_exprs, specialize_all_laws, unknown, visit_exprs, visit_named,
};
use crate::lang::core_ir::RecursionClass;
use std::collections::{BTreeMap, BTreeSet};

/// A program without generic machines, const parameters or specialized functions.
struct Closed {
    data: CoreProgramData,
    /// Recursion class of the source of every function.
    recursion: BTreeMap<String, RecursionClass>,
}

impl CoreProgram {
    /// Builds the program that [`CoreProgram::executable`] returns, or `None` when `self` is it.
    pub(in crate::lang) fn close(&self) -> Result<Option<Self>, LangError> {
        let data: &CoreProgramData = self;
        monomorphize(data)?
            .map(|closed| self.seal_executable(closed.data, &closed.recursion))
            .transpose()
    }
}

impl Templates {
    /// The generic machines, and every function that declares a const parameter or whose own
    /// parameters reach a specialized function or a generic machine.
    fn of(data: &CoreProgramData) -> Self {
        let machines: BTreeSet<String> = data
            .machines
            .iter()
            .filter(|m| !m.generic_params.is_empty())
            .map(|m| m.name.clone())
            .collect();
        let mut fns: SpecializedFns = data
            .fns
            .iter()
            .filter(|f| f.generic_params.iter().any(CoreGenericParam::is_const_nat))
            .map(|f| (f.name.clone(), f.generic_params.clone()))
            .collect();
        let naming = Some(Naming::of(data));
        let filler = filler(data);
        let open = OpenParts::of(data);
        if machines.is_empty() && fns.is_empty() {
            return Self {
                machines,
                fns,
                open,
                naming,
                filler,
            };
        }
        loop {
            let known = fns.len();
            for f in data.fns.iter().filter(|f| !f.generic_params.is_empty()) {
                if !fns.contains_key(&f.name) && applies_open(f, &machines, &open, &fns) {
                    fns.insert(f.name.clone(), f.generic_params.clone());
                }
            }
            if fns.len() == known {
                return Self {
                    machines,
                    fns,
                    open,
                    naming,
                    filler,
                };
            }
        }
    }

    /// `true` when `data` has nothing to specialize or erase.
    fn close(&self, data: &CoreProgramData) -> bool {
        self.machines.is_empty()
            && self.fns.is_empty()
            && data.refinements.iter().all(|r| r.generic_params.is_empty())
            && Erasure::of(data).is_empty()
    }
}

/// Every function that applies the representation of a machine to its own parameters, and every
/// function that calls one with them.
pub(super) fn fns_over_open_parts(data: &CoreProgramData, open: &OpenParts) -> SpecializedFns {
    let mut fns = SpecializedFns::new();
    loop {
        let known = fns.len();
        for f in data.fns.iter().filter(|f| !f.generic_params.is_empty()) {
            if !fns.contains_key(&f.name) && applies_open(f, &BTreeSet::new(), open, &fns) {
                fns.insert(f.name.clone(), f.generic_params.clone());
            }
        }
        if fns.len() == known {
            return fns;
        }
    }
}

/// `true` when `f` applies a specialized function, a generic machine or the representation of one
/// to its own parameters.
fn applies_open(
    f: &FnDecl,
    machines: &BTreeSet<String>,
    parts: &OpenParts,
    fns: &SpecializedFns,
) -> bool {
    let generic = |n: &str| machines.contains(n) || parts.contains(n);
    let params = CoreGenericParam::names(&f.generic_params);
    let mut open = false;
    for t in f.params.iter().map(|p| &p.ty).chain([&f.ret_ty]) {
        visit_named(t, &mut |n, args| {
            open |= generic(n) && !args.iter().all(|a| is_closed(a, &params));
        });
    }
    for e in f.requires.iter().chain(&f.decreases).chain([&f.body]) {
        visit_exprs(e, &mut |e| {
            open |= any_type(e.ty(), &mut |t| {
                machine_name(t).is_some_and(&generic) && is_open(t)
            });
            open |= match e {
                Expr::Let { ty: Some(t), .. } => {
                    let mut applied = false;
                    visit_named(t, &mut |n, args| {
                        applied |= generic(n) && !args.iter().all(|a| is_closed(a, &params));
                    });
                    applied
                }
                Expr::Call {
                    target: CalleeTarget::Fn(g),
                    generic_args,
                    ..
                } => fns.contains_key(g) && generic_args.iter().any(is_open_arg),
                Expr::MachineInit {
                    machine,
                    generic_args,
                    ..
                }
                | Expr::MachineRun {
                    machine,
                    generic_args,
                    ..
                } => machines.contains(machine) && generic_args.iter().any(is_open_arg),
                _ => false,
            };
        });
    }
    open
}

/// The declaration that a type of data, or of the runs, steps, tapes or states of a machine, names.
fn machine_name(t: &CoreTy) -> Option<&str> {
    match t {
        CoreTy::MachineState(m) | CoreTy::Trace(m) | CoreTy::Step(m) | CoreTy::Tapes(m) => {
            Some(&m.name)
        }
        CoreTy::Enum(n, _) | CoreTy::Struct(n, _) => Some(n),
        _ => None,
    }
}

/// `true` when `t` mentions a type parameter or a const parameter.
fn is_open(t: &CoreTy) -> bool {
    any_type(t, &mut |t| match t {
        CoreTy::TypeParam(_) => true,
        CoreTy::Nat(e) => !e.is_closed(),
        CoreTy::MachineState(m) | CoreTy::Trace(m) | CoreTy::Step(m) | CoreTy::Tapes(m) => m
            .args
            .iter()
            .any(|a| matches!(a, CoreGenericArg::Nat(e) if !e.is_closed())),
        _ => false,
    })
}

fn is_open_arg(a: &CoreGenericArg) -> bool {
    match a {
        CoreGenericArg::Type(t) => is_open(t),
        CoreGenericArg::Nat(e) => !e.is_closed(),
    }
}

/// `true` when `f` holds for `t` or a type inside it.
pub(super) fn any_type(t: &CoreTy, f: &mut dyn FnMut(&CoreTy) -> bool) -> bool {
    f(t) || match t {
        CoreTy::MachineState(m) | CoreTy::Trace(m) | CoreTy::Step(m) | CoreTy::Tapes(m) => {
            m.args.iter().any(|a| match a {
                CoreGenericArg::Type(t) => any_type(t, f),
                CoreGenericArg::Nat(_) => false,
            })
        }
        CoreTy::Struct(_, args) | CoreTy::Enum(_, args) => args.iter().any(|a| any_type(a, f)),
        CoreTy::Pair(a, b) | CoreTy::Result(a, b) | CoreTy::Map(a, b) => {
            any_type(a, f) || any_type(b, f)
        }
        CoreTy::List(x) | CoreTy::Option(x) | CoreTy::Set(x) => any_type(x, f),
        CoreTy::TypeParam(_)
        | CoreTy::Nat(_)
        | CoreTy::Unit
        | CoreTy::Bool
        | CoreTy::Str
        | CoreTy::Bytes
        | CoreTy::Int(_)
        | CoreTy::Float(_) => false,
    }
}

/// The instances reached from the non-generic declarations.
#[derive(Default)]
struct Reached {
    /// Every instance by its name, whatever it instantiates.
    specs: BTreeMap<String, InstantiationSpec>,
    machines: BTreeMap<String, CoreMachine>,
    /// Instances of each function, by name.
    fns: BTreeMap<String, BTreeMap<String, FnDecl>>,
    parts: ClosedParts,
}

impl Reached {
    /// Instantiates every declaration in `queue` and every one that the instances name.
    fn from(
        data: &CoreProgramData,
        templates: &Templates,
        mut queue: Vec<InstantiationSpec>,
    ) -> Result<Self, LangError> {
        let mut out = Self::default();
        while let Some(spec) = queue.pop() {
            if spec.ns == DeclNamespace::Type {
                out.parts.declare(&spec, data, templates, &mut queue)?;
                continue;
            }
            let mangled = instance_name(templates.naming.as_ref(), &spec);
            if let Some(first) = out.specs.get(&mangled) {
                if *first != spec {
                    return Err(collision(&mangled));
                }
                continue;
            }
            if out.specs.len() >= MAX_INSTANCES {
                return Err(over_limit(&format!("`{mangled}`")));
            }
            if declares(data, &mangled) {
                return Err(collision(&mangled));
            }
            if spec.ns == DeclNamespace::Machine {
                let template = data.machines.iter().find(|m| m.name == spec.name);
                let template = template.ok_or_else(|| unknown(&spec))?;
                let m = instantiate_machine(template, &spec, data, templates, &mut queue)?;
                out.machines.insert(mangled.clone(), m);
            } else {
                let template = data.fns.iter().find(|f| f.name == spec.name);
                let template = template.ok_or_else(|| unknown(&spec))?;
                let f = instantiate_fn(template, &spec, data, templates, &mut queue)?;
                let instances = out.fns.entry(spec.name.clone()).or_default();
                instances.insert(mangled.clone(), f);
            }
            out.specs.insert(mangled, spec);
        }
        Ok(out)
    }
}

/// Replaces every generic machine and specialized function of `data` by the instances that its
/// non-generic declarations reach, and erases the const parameters of its data types.
///
/// Functions that are generic only in types stay polymorphic. Returns `None` when `data` has
/// nothing to replace.
fn monomorphize(data: &CoreProgramData) -> Result<Option<Closed>, LangError> {
    let templates = Templates::of(data);
    if templates.close(data) {
        return Ok(None);
    }
    let mut draft = data.clone();
    draft.fns.retain(|f| !templates.fns.contains_key(&f.name));
    draft.machines.retain(|m| m.generic_params.is_empty());
    draft.refinements.retain(|r| r.generic_params.is_empty());

    let generic = templates.machines.iter().map(String::as_str).collect();
    let mut queue = InstantiationSpec::held(data, &generic);
    for (t, params) in declared_types_mut(&mut draft) {
        let params = CoreGenericParam::names(params);
        templates.redirect(t, &params, &mut queue);
    }
    let mut roots = Rewriter {
        generic: templates.machines.clone(),
        fns: templates.fns.clone(),
        open: Some(&templates.open),
        naming: templates.naming.as_ref(),
        data: Some(data),
        ..Rewriter::default()
    };
    rewrite_exprs(&mut draft, &templates.machines, &mut roots);
    queue.extend(roots.finish());
    let Reached {
        specs,
        machines,
        fns,
        parts,
    } = Reached::from(data, &templates, queue)?;

    let mut recursion = data.fn_recursion.clone();
    let mut instances = Instances::new();
    for (mangled, spec) in &specs {
        inherit_ownership(&mut draft, spec.ns, &spec.name, mangled);
        if spec.ns == DeclNamespace::Value
            && let Some(origin) = templates.fn_origin(spec, data)
        {
            draft.origins.fns.insert(mangled.clone(), origin);
        }
        if spec.ns == DeclNamespace::Machine {
            let of = instances.entry(spec.name.clone()).or_default();
            of.push((mangled.clone(), spec.clone()));
        } else if let Some(class) = data.fn_recursion.get(&spec.name) {
            recursion.insert(mangled.clone(), class.clone());
        }
    }
    draft.structs.retain(|s| !templates.open.contains(&s.name));
    draft.enums.retain(|e| !templates.open.contains(&e.name));
    parts.add_to(&mut draft);
    let machine_names = (specs.iter())
        .filter(|(_, spec)| spec.ns == DeclNamespace::Machine)
        .map(|(name, spec)| (spec.mangled_name(), name.clone()))
        .collect();
    name_origin_machines(&mut draft.origins, &machine_names);
    draft.machines.extend(machines.into_values());
    draft.fns = in_declaration_order(data, &templates, std::mem::take(&mut draft.fns), fns);
    drop_unreached_laws(&mut draft, &templates, &instances);
    specialize_all_laws(&mut draft, &instances, data, &templates, None)?;
    let open = drop_open_types(&mut draft, &templates);
    refuse_open(&mut draft, &templates, &open)?;
    erase_indices(&mut draft);
    if !Templates::of(&draft).close(&draft) {
        return Err(malformed(
            "a const parameter survives monomorphization".to_owned(),
        ));
    }
    Ok(Some(Closed {
        data: draft,
        recursion,
    }))
}

/// `kept` with the instances of every specialized function in the place of the function.
fn in_declaration_order(
    data: &CoreProgramData,
    templates: &Templates,
    kept: Vec<FnDecl>,
    mut instances: BTreeMap<String, BTreeMap<String, FnDecl>>,
) -> Vec<FnDecl> {
    let mut kept = kept.into_iter();
    let mut out = Vec::with_capacity(data.fns.len());
    for f in &data.fns {
        if templates.fns.contains_key(&f.name) {
            out.extend(
                instances
                    .remove(&f.name)
                    .into_iter()
                    .flat_map(BTreeMap::into_values),
            );
        } else {
            out.extend(kept.next());
        }
    }
    out
}

/// Drops every law over a generic machine without an instance, and its mentions in `except`.
fn drop_unreached_laws(draft: &mut CoreProgramData, templates: &Templates, instances: &Instances) {
    let reached = |l: &CoreLaw| match &l.body {
        LawBody::Steps { machine, .. } | LawBody::Runs { machine, .. } => {
            !templates.machines.contains(machine) || instances.contains_key(machine)
        }
        LawBody::Expr(_) | LawBody::ForallVal { .. } => true,
    };
    draft.laws.retain(reached);
    for i in draft.hooks.iter_mut().chain(&mut draft.abis) {
        i.laws.retain(reached);
    }
    let mut dropped: BTreeSet<(String, String)> = BTreeSet::new();
    for g in &mut draft.law_groups {
        g.laws.retain(|l| {
            let keep = reached(l);
            if !keep {
                dropped.insert((g.name.clone(), l.name.clone()));
            }
            keep
        });
    }
    if dropped.is_empty() {
        return;
    }
    let usings = draft
        .laws
        .iter_mut()
        .chain(draft.law_groups.iter_mut().flat_map(|g| &mut g.laws))
        .chain(draft.hooks.iter_mut().flat_map(|h| &mut h.laws))
        .chain(draft.abis.iter_mut().flat_map(|h| &mut h.laws))
        .flat_map(|l| &mut l.using_groups)
        .chain(
            draft
                .refinements
                .iter_mut()
                .flat_map(|r| &mut r.using_groups),
        );
    for u in usings {
        let group = u.group.clone();
        u.except
            .retain(|l| !dropped.contains(&(group.clone(), l.clone())));
    }
}

/// Drops every generic `struct` and `enum` that stores a generic machine applied to its own
/// parameters, directly or in a member type.
///
/// Returns the dropped names and the generic machines, which [`refuse_open`] refuses to leave in use.
fn drop_open_types(draft: &mut CoreProgramData, templates: &Templates) -> BTreeSet<String> {
    let mut open = templates.machines.clone();
    loop {
        let known = open.len();
        let names_open = |types: Vec<&TypeExpr>| {
            let mut found = false;
            for t in types {
                visit_named(t, &mut |n, _| found |= open.contains(n));
            }
            found
        };
        let mut found = Vec::new();
        for s in &draft.structs {
            if !s.generic_params.is_empty() && names_open(s.fields.iter().map(|f| &f.ty).collect())
            {
                found.push(s.name.clone());
            }
        }
        for e in &draft.enums {
            let types = e.variants.iter().flat_map(|v| match &v.kind {
                VariantKind::Unit => Vec::new(),
                VariantKind::Tuple(ts) => ts.iter().collect(),
                VariantKind::Struct(fs) => fs.iter().map(|f| &f.ty).collect(),
            });
            if !e.generic_params.is_empty() && names_open(types.collect()) {
                found.push(e.name.clone());
            }
        }
        open.extend(found);
        if open.len() == known {
            break;
        }
    }
    draft
        .structs
        .retain(|s| s.generic_params.is_empty() || !open.contains(&s.name));
    draft
        .enums
        .retain(|e| e.generic_params.is_empty() || !open.contains(&e.name));
    open
}

/// Refuses a declaration that still names a template, or one of the declarations in `open`.
fn refuse_open(
    draft: &mut CoreProgramData,
    templates: &Templates,
    open: &BTreeSet<String>,
) -> Result<(), LangError> {
    let mut found: Option<String> = None;
    for (t, params) in declared_types_mut(draft) {
        visit_named(t, &mut |n, args| {
            if open.contains(n) && !params.iter().any(|p| p.name() == n) {
                found.get_or_insert_with(|| format!("`{n}` with arguments {args:?}"));
            }
        });
    }
    draft.for_each_expr(|e| {
        visit_exprs(e, &mut |e| {
            any_type(e.ty(), &mut |t| {
                if let Some(n) = machine_name(t).filter(|n| open.contains(*n)) {
                    found.get_or_insert_with(|| format!("`{n}` with the arguments of {t:?}"));
                }
                false
            });
            match e {
                Expr::Let { ty: Some(t), .. } => visit_named(t, &mut |n, args| {
                    if open.contains(n) {
                        found.get_or_insert_with(|| format!("`{n}` with arguments {args:?}"));
                    }
                }),
                Expr::MachineInit {
                    machine,
                    generic_args,
                    ..
                }
                | Expr::MachineRun {
                    machine,
                    generic_args,
                    ..
                } if open.contains(machine) => {
                    found.get_or_insert_with(|| {
                        format!("`{machine}` with arguments {generic_args:?}")
                    });
                }
                Expr::Call {
                    target: CalleeTarget::Fn(f),
                    generic_args,
                    ..
                } if templates.fns.contains_key(f) => {
                    found.get_or_insert_with(|| format!("`{f}` with arguments {generic_args:?}"));
                }
                Expr::Const(f, _) if templates.fns.contains_key(f) => {
                    found.get_or_insert_with(|| format!("`{f}` without generic arguments"));
                }
                _ => {}
            }
        });
    });
    found.map_or(Ok(()), |named| {
        Err(LangError::refusal(
            "instantiate-open-argument",
            Span::default(),
            format!(
                "a declaration outside the templates names {named}, which has no closed instance"
            ),
        ))
    })
}

#[cfg(test)]
mod tests {
    use super::super::ConstNatExpr;
    use super::*;
    use crate::lang::core_ir::IntWidth;
    use crate::lang::elaborate_spec;
    use crate::lang::resolve::{CONST_NAT_OUT_OF_RANGE, undef_refusal};

    const INT: CoreTy = CoreTy::Int(IntWidth::Int);

    fn core(src: &str) -> CoreProgram {
        elaborate_spec(src).unwrap_or_else(|e| panic!("{e}\n{src}"))
    }

    fn code(src: &str) -> Option<&'static str> {
        elaborate_spec(src)
            .err()
            .map(|e| e.refusal_code().unwrap_or("not a refusal"))
    }

    fn fn_names(p: &CoreProgramData) -> Vec<&str> {
        p.fns.iter().map(|f| f.name.as_str()).collect()
    }

    fn body<'p>(p: &'p CoreProgramData, name: &str) -> &'p Expr {
        let f = p.fns.iter().find(|f| f.name == name);
        &f.unwrap_or_else(|| panic!("no fn `{name}` in {:?}", fn_names(p)))
            .body
    }

    /// Asserts that no const parameter, open argument or generic machine is left in `p`.
    fn assert_closed(p: &CoreProgram) {
        assert!(p.machines.iter().all(|m| m.generic_params.is_empty()));
        assert!(
            !p.fns
                .iter()
                .any(|f| f.generic_params.iter().any(CoreGenericParam::is_const_nat))
        );
        for params in p
            .structs
            .iter()
            .map(|s| &s.generic_params)
            .chain(p.enums.iter().map(|e| &e.generic_params))
        {
            assert!(!params.iter().any(CoreGenericParam::is_const_nat));
        }
        p.for_each_expr(|e| {
            visit_exprs(e, &mut |e| {
                assert!(!matches!(e, Expr::ConstParam { .. }), "{e:?}");
            });
        });
    }

    fn edited(p: &CoreProgram, from: i64, to: i64) -> CoreProgramData {
        let mut data = (**p).clone();
        for f in &mut data.fns {
            for e in super::super::fn_exprs_mut(f) {
                edit_args(e, from, to);
            }
        }
        data
    }

    /// Replaces the constant `from` of every open const argument by `to`: the checker refuses a
    /// source argument such as `N - 1`, which may be negative.
    fn edit_args(e: &mut Expr, from: i64, to: i64) {
        if let Expr::Call { generic_args, .. } = e {
            for a in generic_args {
                if let CoreGenericArg::Nat(n) = a
                    && !n.is_closed()
                    && n.constant() == from
                {
                    *n = ConstNatExpr::from_parts(to, n.terms().clone());
                }
            }
        }
        crate::lang::core_ir::for_each_child_mut(e, &mut |c| edit_args(c, from, to));
    }

    #[test]
    fn a_const_parameter_is_readable_as_an_int() {
        for src in [
            "fn width<const N: Nat>() -> Int { N }",
            "fn next<const N: Nat>() -> Int { N + 1 }",
            "fn below<const N: Nat>(x: Int) -> Int requires x < N { x }",
            "#[decreases(k + N)]\nfn walk<const N: Nat>(k: Int) -> Int { if (k <= 0) { 0 } else { walk::<N>(k - 1) } }",
            "fn local<const N: Nat>() -> Int { let x = N; x * N }",
            "machine M<const N: Nat> { tapes { n: Int } rule step() { n: x => x + N } where { requires x < N; let y = N + x; requires y > N; } }",
            "machine M<const N: Nat> { tapes { n: Int } rule step() { n: x => x } }\n\
             law bounded: forall [a, b] in M::steps. a.tapes.n + N == b.tapes.n + N;\n\
             law ends: forall [a, .., b] in M::runs. a.tapes.n + N == b.tapes.n + N;",
            "const N: Int = 7;\nfn outer() -> Int { N }\nfn inner<const N: Nat>() -> Int { N }",
        ] {
            let mut reads = 0;
            core(src).for_each_expr(|e| {
                visit_exprs(e, &mut |e| {
                    if let Expr::ConstParam { name, ty } = e {
                        assert_eq!((name.as_str(), ty), ("N", &INT));
                        reads += 1;
                    }
                });
            });
            assert!(reads > 0, "{src}");
        }
        for (src, want) in [
            ("fn f<const N: Nat>() -> U8 { N }", "type-mismatch"),
            ("fn f<T>() -> Int { T }", "unresolved-name"),
            (
                "struct W<const N: Nat> { x: U8 }\nfn f() -> Int { N }",
                "unresolved-name",
            ),
        ] {
            assert_eq!(code(src), Some(want), "{src}");
        }
    }

    #[test]
    fn no_binder_reuses_the_name_of_a_const_parameter() {
        for src in [
            "fn f<const N: Nat>(N: Int) -> Int { N }",
            "fn f<const N: Nat>() -> Int { let N = 3; N }",
            "fn f<const N: Nat>(x: Option<Int>) -> Int { match x { Option::Some(N) => N, Option::None => 0 } }",
            "machine M<const N: Nat> { tapes { N: U8 } rule step() { N: x => x } }",
            "machine M<const N: Nat> { tapes { n: U8 } rule step() { n: N => N } }",
            "machine M<const N: Nat> { tapes { n: U8 } rule step(N: U8) { n: x => N } }",
            "machine M<const N: Nat> { tapes { n: U8 } rule step() { n: x => x } }\n\
             law l: forall [N, b] in M::steps. N.tapes.n == b.tapes.n;",
        ] {
            assert_eq!(code(src), Some("duplicate-declaration"), "{src}");
        }
        core("fn f<const N: Nat>() -> Int { N }\nfn g(N: Int) -> Int { N }");
    }

    #[test]
    fn core_admits_only_a_declared_const_parameter_at_int() {
        let p = core("fn width<const N: Nat>() -> Int { N }\nfn id<T>() -> Int { 0 }");
        let sealed = |name: &str, ty: CoreTy, at: usize| {
            p.try_reseal(|d| {
                d.fns[at].body = Expr::ConstParam {
                    name: name.to_owned(),
                    ty,
                };
            })
        };
        sealed("N", INT, 0).expect("declared");
        for (name, ty, at) in [
            ("M", INT, 0),
            ("N", CoreTy::Int(IntWidth::U64), 0),
            ("T", INT, 1),
            ("N", INT, 1),
        ] {
            let err = sealed(name, ty, at).expect_err(name);
            assert_eq!(err.refusal_code(), Some("invalid-core"), "{err}");
        }
    }

    #[test]
    fn a_constant_evaluates_a_const_generic_call() {
        core(
            "fn width<const N: Nat>() -> Int { N }\n\
             fn next<const N: Nat>() -> Int { width::<N + 1>() + N }\n\
             const K: Int = next::<8>();\nconst A: Bool = { assert(K == 17); true };",
        );
    }

    #[test]
    fn a_held_machine_reads_its_own_parameter() {
        let p = core(
            "machine C<const N: Nat> { tapes { n: Int } rule tick() { n: x => x + N } }\n\
             machine P<const N: Nat> { tapes { m: C<4>, k: Int } rule go { m: c => c.tick(), k: x => x + N } }\n\
             test t { P::<9>::init({ m: C::<4>::init({ n: 1 }), k: 0 }).last.tapes.k }",
        );
        let exe = p.executable().expect("closes");
        assert_closed(exe);
        // Composition lowers the rules of the held instance into functions that `P` calls.
        let mut added = BTreeSet::new();
        for f in exe.fns.iter().filter(|f| f.name.starts_with("C__4__")) {
            visit_exprs(&f.body, &mut |e| {
                if let Expr::Int(n, INT) = e {
                    added.insert(*n);
                }
            });
        }
        assert_eq!(added, BTreeSet::from([4]), "{:?}", fn_names(exe));
    }

    #[test]
    fn closed_calls_are_specialized_and_unused_templates_are_dropped() {
        let p = core(
            "struct Word<const N: Nat> { bits: List<Bool> }\n\
             fn width<const N: Nat>() -> Int { N }\n\
             fn unused<const N: Nat>() -> Int { width::<N + 90>() }\n\
             fn id<T>(x: T) -> T { x }\n\
             machine Unused<const N: Nat> { tapes { n: Int } rule step() { n: x => width::<77>() } }\n\
             law gone: forall [a, b] in Unused::steps. a.tapes.n == width::<66>();\n\
             struct Holder<T> { m: Unused2<T> }\n\
             machine Unused2<T> { tapes { v: T } }\n\
             fn main(w: Word<3>) -> Int { id(width::<8>()) }\n\
             test t { main(new Word { bits: [] }) }",
        );
        let exe = p.executable().expect("closes");
        assert_closed(exe);
        assert_eq!(fn_names(exe), ["width__8", "id", "main"]);
        assert_eq!(*body(exe, "width__8"), Expr::Int(8, INT));
        assert!(exe.machines.is_empty() && exe.laws.is_empty());
        assert!(!exe.structs.iter().any(|s| s.name == "Holder"));
        let Expr::Call { args, .. } = body(exe, "main") else {
            panic!("a call")
        };
        let Expr::Call {
            target,
            callee,
            generic_args,
            ..
        } = &args[0]
        else {
            panic!("a call")
        };
        assert_eq!(*target, CalleeTarget::Fn("width__8".to_owned()));
        assert_eq!((callee.as_str(), generic_args.len()), ("width__8", 0));
    }

    #[test]
    fn specialization_is_transitive() {
        let p = core(
            "fn width<const N: Nat>() -> Int { N }\n\
             fn wrap<const N: Nat>() -> Int { width::<N + 1>() }\n\
             fn both<const N: Nat, T>(x: T) -> T { let y = wrap::<2 * N>(); x }\n\
             fn plain<T>(x: T) -> T { let y = width::<5>(); x }\n\
             fn outer<T>(x: T) -> T { both::<3, T>(x) }\n\
             test t { (outer::<U8>(1), plain(true)) }\ntest u { wrap::<0>() }",
        );
        let templates = Templates::of(&p);
        assert!(templates.fns.keys().eq(["both", "outer", "width", "wrap"]));
        let exe = p.executable().expect("closes");
        assert_closed(exe);
        assert_eq!(
            fn_names(exe),
            [
                "width__1",
                "width__5",
                "width__7",
                "wrap__0",
                "wrap__6",
                "both__3__U8",
                "plain",
                "outer__U8",
            ]
        );
    }

    #[test]
    fn recursion_over_const_arguments_reaches_every_instance() {
        let p = core(
            "partial fn swap<const A: Nat, const B: Nat>(k: Int) -> Int { if (k == 0) { A } else { swap::<B, A>(k - 1) } }\n\
             test t { swap::<1, 2>(3) }",
        );
        let exe = p.executable().expect("closes");
        assert_eq!(fn_names(exe), ["swap__1__2", "swap__2__1"]);

        let p = core(
            "#[decreases(k)]\nfn swap<const A: Nat, const B: Nat>(k: U8) -> Int { if (k == 0) { A } else { swap::<B, A>(k - 1) } }\n\
             test t { swap::<1, 2>(3) }",
        );
        let exe = p.executable().expect("the template has a checked decrease");
        assert_eq!(fn_names(exe), ["swap__1__2", "swap__2__1"]);
        assert_eq!(exe.fn_recursion["swap__1__2"], p.fn_recursion["swap"]);
    }

    const COUNTDOWN: &str = "partial fn countdown<const N: Nat>() -> Int { if (N == 0) { 0 } else { countdown::<N>() } }\n";

    #[test]
    fn guarded_shrinking_recursion_stops_at_its_base() {
        let p = core(&format!("{COUNTDOWN}test t {{ countdown::<4>() }}"));
        let closed = monomorphize(&edited(&p, 0, -1))
            .expect("closes")
            .expect("generic");
        let names = [
            "countdown__0",
            "countdown__1",
            "countdown__2",
            "countdown__3",
            "countdown__4",
        ];
        assert_eq!(fn_names(&closed.data), names);
        let Expr::If {
            then_br, else_br, ..
        } = body(&closed.data, "countdown__0")
        else {
            panic!("the instance keeps the `if` of its template")
        };
        assert_eq!(**then_br, Expr::Int(0, INT));
        assert!(refuses(else_br), "{else_br:?}");
        assert_closed(
            &p.seal_executable(closed.data, &closed.recursion)
                .expect("seals"),
        );
    }

    fn refuses(e: &Expr) -> bool {
        matches!(e, Expr::QualCall { target, .. }
            if undef_refusal(target).as_deref() == Some(CONST_NAT_OUT_OF_RANGE))
    }

    #[test]
    fn a_const_argument_without_a_value_in_range_refuses_when_it_runs() {
        for (src, last) in [
            (
                "partial fn down<const N: Nat>() -> Int { down::<N>() }\ntest t { down::<4>() }",
                "down__0",
            ),
            (
                "fn low<const N: Nat >= 2>() -> Int { N }\nfn f<const N: Nat >= 2>() -> Int { low::<N>() }\ntest t { f::<2>() }",
                "f__2",
            ),
        ] {
            let closed = monomorphize(&edited(&core(src), 0, -1))
                .expect("closes")
                .expect("generic");
            assert!(
                refuses(body(&closed.data, last)),
                "{:?}",
                fn_names(&closed.data)
            );
        }
    }

    const G: &str = "fn g<const N: Nat>() -> Int { N }\n";
    const HUGE: &str = "4611686018427387904";

    fn sites(e: &Expr) -> usize {
        let mut n = 0;
        visit_exprs(e, &mut |e| {
            n += usize::from(matches!(e, Expr::If { .. } | Expr::Match { .. }));
        });
        n
    }

    #[test]
    fn an_instance_has_the_branches_of_its_template() {
        for source in [
            format!("if N < 2 {{ g::<N * {HUGE}>() }} else {{ if b {{ 7 }} else {{ 8 }} }}"),
            format!("if b {{ g::<N * {HUGE}>() }} else {{ 7 }}"),
            format!("match N {{ 0 => g::<N * {HUGE}>(), _ => 7 }}"),
            format!("if N < 2 {{ h::<N * {HUGE}>(if b {{ 1 }} else {{ 2 }}) }} else {{ 3 }}"),
            format!("if N < 2 {{ let w: W<N * {HUGE}> = mk::<N * {HUGE}>(); w.b }} else {{ 3 }}"),
        ] {
            let p = core(&format!(
                "{G}fn h<const N: Nat>(x: Int) -> Int {{ x }}\nstruct W<const N: Nat> {{ b: Int }}\n\
                 fn mk<const N: Nat>() -> W<N> {{ new W {{ b: N }} }}\n\
                 fn f<const N: Nat>(b: Bool) -> Int {{ {source} }}\ntest t {{ f::<4>(false) }}"
            ));
            let exe = p.executable().unwrap_or_else(|e| panic!("{source}: {e}"));
            assert_closed(exe);
            assert_eq!(sites(body(exe, "f__4")), sites(body(&p, "f")), "{source}");
            let mut refusals = 0;
            visit_exprs(body(exe, "f__4"), &mut |e| {
                refusals += usize::from(refuses(e));
            });
            assert_eq!(refusals, 1, "{source}");
        }
    }

    #[test]
    fn only_a_specialized_function_without_const_parameters_shares_a_measure() {
        let p = core(
            "fn g<T, const N: Nat>(x: T) -> Int { N }\n\
             #[decreases(m)] fn f<A, B>(a: A, b: B, k: Int, m: Int) -> Int {\n\
               if k <= 0 { g::<A, 3>(a) } else { f::<B, A>(b, a, k - 1, m) } }\n\
             #[decreases(k)] fn plain(k: Int) -> Int { if k <= 0 { 0 } else { plain(k - 1) } }\n\
             test t { f::<Int, Bool>(1, true, 1, 5) + plain(1) }",
        );
        let exe = p.executable().expect("closes");
        let owners: Vec<_> = exe
            .fns
            .iter()
            .map(|f| (f.name.as_str(), f.measure_owner()))
            .collect();
        assert_eq!(
            owners,
            [
                ("g__Bool__3", "g__Bool__3"),
                ("g__Int__3", "g__Int__3"),
                ("f__Bool__Int", "f"),
                ("f__Int__Bool", "f"),
                ("plain", "plain"),
            ]
        );
        let owned = p
            .try_reseal(|d| d.fns[2].decreases_owner = Some("f".to_owned()))
            .expect("reseals");
        assert_ne!(owned.semantic_digest, p.semantic_digest);
    }

    #[test]
    fn machine_and_function_instances_share_one_limit() {
        // `countdown::<n>` has `n + 1` instances, and the machine is one more.
        let close = |n: usize| {
            let src = format!(
                "{COUNTDOWN}machine M<const N: Nat> {{ tapes {{ n: U8 }} }}\n\
                 test t {{ countdown::<{n}>() }}\ntest u {{ M::<1>::init({{ n: 1 }}).last.tapes.n }}"
            );
            monomorphize(&edited(&core(&src), 0, -1))
        };
        let at_limit = close(MAX_INSTANCES - 2)
            .expect("at the limit")
            .expect("generic");
        assert_eq!(
            at_limit.data.fns.len() + at_limit.data.machines.len(),
            MAX_INSTANCES
        );
        let over = close(MAX_INSTANCES - 1).err().expect("over the limit");
        assert_eq!(over.refusal_code(), Some("instantiation-limit"));
    }

    #[test]
    fn instance_names_do_not_meet() {
        let p = core(
            "fn f__1<const N: Nat>() -> Int { N }\n\
             fn f<const A: Nat, const B: Nat>() -> Int { A + B }\n\
             test t { f__1::<2>() + f::<1, 2>() }",
        );
        assert_eq!(
            fn_names(p.executable().expect("closes")),
            ["f_u_u1__2", "f__1__2"]
        );
        for taken in [
            "fn width__8() -> Int { 0 }",
            "query width__8() -> Int { 0 }",
            "struct width__8 { x: Int }",
            "enum width__8 { A }",
            "const width__8: Int = 1;",
            "machine width__8 { tapes { n: Int } }",
            "law width__8: true;",
        ] {
            let p = core(&format!(
                "fn width<const N: Nat>() -> Int {{ N }}\n{taken}\ntest t {{ width::<8>() }}"
            ));
            let exe = p.executable().unwrap_or_else(|e| panic!("{taken}: {e}"));
            assert!(
                fn_names(exe).contains(&"width__8_f1"),
                "{taken}: {:?}",
                fn_names(exe)
            );
        }
    }

    #[test]
    fn a_machine_instance_yields_its_name_to_any_declaration_but_a_machine() {
        const M: &str = "machine M<const N: Nat> { tapes { n: Int } rule step() { n: x => x + N } }\n\
                         test t { M::<4>::init({ n: 1 }).step().last.tapes.n }\n";
        for (taken, name) in [
            ("fn M__4() -> Int { 1 }", "M__4_m1"),
            ("struct M__4 { x: Int }", "M__4_m1"),
            (
                "struct M__4 { x: Int }\nfn M__4_m1() -> Int { 1 }",
                "M__4_m2",
            ),
            (
                "fn M<const N: Nat>() -> Int { N }\ntest u { M::<4>() }",
                "M__4",
            ),
        ] {
            let p = core(&format!("{M}{taken}"));
            let exe = p.executable().unwrap_or_else(|e| panic!("{taken}: {e}"));
            assert_eq!(exe.machines[0].name, name, "{taken}");
            assert_eq!(exe.machines[0].template.as_ref().map(|t| t.name.as_str()), Some("M"));
        }
        let p = core(&format!(
            "{M}fn M<const N: Nat>() -> Int {{ N }}\ntest u {{ M::<4>() }}"
        ));
        assert_eq!(fn_names(p.executable().expect("closes")), ["M__4_f1"]);
        let p = core(&format!("{M}machine M__4 {{ tapes {{ n: Int }} }}"));
        let err = p.executable().expect_err("two machines");
        assert_eq!(
            err.refusal_code(),
            Some("instantiate-name-collision"),
            "{err}"
        );
    }

    #[test]
    fn origins_name_the_machine_instance_and_not_its_mangled_name() {
        let p = core(
            "machine M<const N: Nat> { tapes { n: Int } states { Up, Down } rule step(): Up -> Up { n: x => x + N } }\n\
             machine H { tapes { m: M<4> } rule go() { m: v => v.step() } }\n\
             fn M__4() -> Int { 1 }\n\
             test t { M::<4>::init({ n: 1 }).step().last.tapes.n }",
        );
        let exe = p.executable().expect("closes");
        let machines: BTreeSet<_> = exe.machines.iter().map(|m| m.name.as_str()).collect();
        assert!(machines.contains("M__4_m1"), "{machines:?}");
        let insts: Vec<_> = (exe.origins.structs.keys())
            .filter_map(|s| exe.origins.machine_inst(s))
            .filter(|inst| inst.source == "M")
            .map(|inst| inst.machine.as_str())
            .collect();
        assert_eq!(insts, ["M__4_m1"]);
        for name in exe.origins.enums.keys() {
            let machine = exe.origins.machine_of_states(name).expect("states");
            assert!(machines.contains(machine), "{name}: {machine}");
        }
        for (name, f) in &exe.origins.fns {
            assert!(machines.contains(f.machine.as_str()), "{name}: {}", f.machine);
        }
    }

    #[test]
    fn a_state_set_in_an_argument_does_not_make_another_instance() {
        const CONN: &str = "machine Conn { tapes { n: U64 } states { Open, Closed }\n\
             rule close(): Open -> Closed { n: x => x } }\n\
             machine Sw<T> { tapes { c: T, k: U64 } rule bump() { k: x => x } }\n\
             machine Spec { tapes { k: U64 } rule bump() { k: x => x } }\n";
        for (side, used) in [("Conn::Open", "Conn"), ("Conn", "Conn::Open")] {
            let p = core(&format!(
                "{CONN}refinement R : Sw<{side}> => Spec {{ }}\n\
                 test t {{ Sw::<{used}>::init({{ c: Conn::init({{ n: 1 }}), k: 1 }}).bump().last.tapes.k }}"
            ));
            let exe = p.executable().unwrap_or_else(|e| panic!("{side}, {used}: {e}"));
            let names: Vec<_> = exe.machines.iter().map(|m| m.name.as_str()).collect();
            assert_eq!(names.iter().filter(|n| n.starts_with("Sw__")).count(), 1, "{names:?}");
            let uses = InstantiationSpec::closed_uses(&p);
            assert_eq!(uses.iter().filter(|s| s.name == "Sw").count(), 1, "{uses:?}");
            let closed = p.instantiate(&uses).unwrap_or_else(|e| panic!("{side}, {used}: {e}"));
            let closed_side = &closed.refinements[0].impl_ty;
            assert!(matches!(closed_side.unrestricted(), TypeExpr::Named(n, a) if n == "Sw__Conn" && a.is_empty()));
            assert_eq!(closed_side.has_state_sets(), side == "Conn::Open", "{closed_side:?}");
            assert_eq!(p.refinements[0].impl_ty.has_state_sets(), side == "Conn::Open");
        }
    }

    #[test]
    fn a_machine_in_an_argument_of_a_side_alone_has_a_representation_in_every_slice() {
        let p = core(
            "machine Conn { tapes { n: U64 } states { Open, Closed }
                 rule close(): Open -> Closed { n: x => x } }
             machine Sw<T> { tapes { c: T, k: U64 } rule bump() { k: x => x } }
             refinement R : Sw<Conn::Open> => Sw<Conn::Open> { }",
        );
        let root = [(DeclNamespace::Refinement, "R".to_owned())];
        let slice = p.try_slice(&root, crate::lang::slice::SliceProfile::Lean).expect("slice");
        for p in [&p, &slice] {
            assert!(p.structs.iter().any(|s| s.name == "Conn__Inst"));
            p.instantiate(&InstantiationSpec::closed_uses(p)).expect("closes");
        }
    }

    #[test]
    fn a_machine_that_stores_a_struct_named_like_its_instance_keeps_the_struct() {
        let p = core(
            "struct M__4 { x: Int }\nmachine M<const N: Nat> { tapes { s: M__4 } rule step() { s: v => new M__4 { x: v.x + N } } }\n\
             test t { M::<4>::init({ s: new M__4 { x: 1 } }).step().last.tapes.s.x }",
        );
        assert_eq!(p.executable().expect("closes").machines[0].name, "M__4_m1");
    }

    #[test]
    fn a_law_copy_yields_its_name_to_a_declared_law() {
        let p = core(
            "machine M<const N: Nat> { tapes { n: Int } rule step() { n: x => x + N } }\n\
             law l: forall [a, b] in M::steps. a.tapes.n + N == b.tapes.n;\nlaw l__4: 1 == 1;\n\
             test t { l(M::<2>::init({ n: 1 })) && l(M::<4>::init({ n: 1 })) && l__4() }",
        );
        let exe = p.executable().expect("closes");
        let laws: Vec<_> = exe.laws.iter().map(|l| l.name.as_str()).collect();
        assert_eq!(laws, ["l__2", "l__4_l1", "l__4"]);
        let mut called = Vec::new();
        visit_exprs(&exe.tests[0].body, &mut |e| {
            if let Expr::Call {
                target: CalleeTarget::Law(l),
                ..
            } = e
            {
                called.push(l.clone());
            }
        });
        assert_eq!(called, ["l__2", "l__4_l1", "l__4"]);
    }

    #[test]
    fn laws_and_machines_are_specialized_together() {
        let p = core(
            "fn width<const N: Nat>() -> Int { N }\n\
             machine M<const N: Nat> { tapes { n: Int } rule step() { n: x => x + width::<N>() } where { requires x < N; } }\n\
             struct Word<const N: Nat> { bits: U8 }\n\
             law up: forall [a, b] in M::steps. { let w: Option<Word<N>> = Option::None; a.tapes.n + N == b.tapes.n + width::<N + 5>() };\n\
             test t { M::<2>::init({ n: 1 }).last.tapes.n }\ntest u { M::<3>::init({ n: 1 }).last.tapes.n }\n\
             test v { up(M::<3>::init({ n: 1 })) }",
        );
        let exe = p.executable().expect("closes");
        assert_closed(exe);
        assert_eq!(
            fn_names(exe),
            ["width__2", "width__3", "width__7", "width__8"]
        );
        let laws: Vec<_> = exe.laws.iter().map(|l| l.name.as_str()).collect();
        assert_eq!(laws, ["up__2", "up__3"]);
        let Expr::Call { target, callee, .. } = &exe.tests[2].body else {
            panic!("a law call")
        };
        assert_eq!(
            (target, callee.as_str()),
            (&CalleeTarget::Law("up__3".to_owned()), "up__3")
        );
    }

    #[test]
    fn a_used_type_without_a_closed_form_is_refused() {
        let p = core(
            "machine M<T> { tapes { v: T } }\nstruct Holder<T> { m: Option<M<T>>, n: U8 }\n\
             fn f(h: Holder<U8>) -> U8 { h.n }",
        );
        let err = p.executable().expect_err("`Holder<U8>` holds `M<U8>`");
        assert_eq!(
            err.refusal_code(),
            Some("instantiate-open-argument"),
            "{err}"
        );
    }

    #[test]
    fn the_closed_form_is_computed_once() {
        let closed = core("fn id<T>(x: T) -> T { x }\nstruct Cell<T> { v: T }\ntest t { id(1) }");
        assert!(std::ptr::eq(
            closed.executable().expect("closed"),
            &raw const closed
        ));

        let p = core("fn width<const N: Nat>() -> Int { N }\ntest t { width::<8>() }");
        let exe = p.executable().expect("closes");
        assert!(std::ptr::eq(exe, p.executable().expect("cached")));
        assert!(std::ptr::eq(exe, exe.executable().expect("closed")));
        assert_eq!(p.clone(), p);

        let other = core("fn width<const N: Nat>() -> Int { N }\ntest t { width::<9>() }");
        let swapped = p.with_tests(other.tests.clone()).expect("tests");
        assert_eq!(
            fn_names(swapped.executable().expect("closes")),
            ["width__9"]
        );
        assert_eq!(fn_names(exe), ["width__8"]);
    }

    #[test]
    fn closed_uses_reports_only_machines_named_by_types() {
        let p = core(
            "fn width<const N: Nat>() -> Int { N }\nmachine M<const N: Nat> { tapes { n: U8 } }\n\
             relation r(a: M<2>);\ntest t { width::<8>() }\ntest u { M::<4>::init({ n: 1 }).last.tapes.n }",
        );
        let two = TypeExpr::ConstNat(ConstNatExpr::lit(2).expect("literal"));
        let uses = InstantiationSpec::closed_uses(&p);
        assert_eq!(uses, [InstantiationSpec::machine("M", vec![two])]);
        let machines: Vec<_> = p
            .executable()
            .expect("closes")
            .machines
            .iter()
            .map(|m| m.name.clone())
            .collect();
        assert_eq!(machines, ["M__2", "M__4"]);
    }
}
