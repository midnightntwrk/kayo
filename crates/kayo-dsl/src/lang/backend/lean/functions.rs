//! Lower function components in dependency order. A potential timeout
//! propagates to callers independently of the ordinary refusal effects.

use super::{
    CoreProgram, FnDecl, LeanEmitCtx, LeanMonad, Project, TypeExpr, collect_expr_callees,
    lean_fn_type_params, lean_ident, lean_type, tarjan_scc,
};
use crate::lang::core_ir::DeclNamespace as Ns;
use crate::lang::{
    backend::native::types::TypeCtx as Types, core_ir::Expr, core_ir::RecursionClass,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
};

#[derive(Clone)]
pub(super) struct TypeCtx {
    pub mathematical: bool,
    pub enums: crate::lang::usefulness::EnumSigs,
    math_pure: BTreeSet<String>,
    // Share the sealed expression types and lowered representations with Native.
    base: Types,
    coerced: BTreeSet<String>,
    groups: Vec<Vec<String>>,
    pub fuel: BTreeMap<String, String>,
    pub timeout: BTreeSet<String>,
    pub pure: BTreeSet<String>,
    pub hook_fns: BTreeSet<String>,
    pub measured: BTreeMap<String, usize>,
}

impl std::ops::Deref for TypeCtx {
    type Target = Types;
    fn deref(&self) -> &Types {
        &self.base
    }
}

impl TypeCtx {
    pub fn from_core(core: &CoreProgram) -> Self {
        let base = Types::from_core(core);
        let mut adj = BTreeMap::new();
        let mut measured = BTreeMap::new();
        for f in &core.fns {
            let mut calls = BTreeSet::new();
            for e in std::iter::once(&f.body)
                .chain(&f.requires)
                .chain(&f.decreases)
            {
                collect_expr_callees(e, &mut calls);
            }
            adj.insert(
                f.name.as_str(),
                calls
                    .into_iter()
                    .filter_map(|c| base.fns.get_key_value(&c).map(|(k, _)| k.as_str()))
                    .collect::<Vec<_>>(),
            );
            if let Some(Expr::Var(n, _)) = &f.decreases
                && let Some(i) = f.params.iter().position(|p| p.id == n.id)
            {
                measured.insert(f.name.clone(), i);
            }
        }
        let mut groups = vec![];
        let mut fuel = BTreeMap::new();
        let mut timeout = BTreeSet::new();
        let mut pure = BTreeSet::new();
        let mut hook_fns = BTreeSet::new();
        for group in tarjan_scc(adj.keys().copied(), &adj) {
            let first = group[0];
            let recursive = group.len() > 1
                || matches!(
                    core.fn_recursion.get(first),
                    Some(RecursionClass::Divergent | RecursionClass::DeclaredPartial)
                )
                || (adj[first].contains(&first)
                    && !matches!(
                        core.fn_recursion.get(first),
                        Some(RecursionClass::Structural { .. })
                    )
                    && !measured.contains_key(first));
            for &name in &group {
                if recursive {
                    fuel.insert(name.to_owned(), format!("kayo_{first}"));
                    measured.remove(name);
                }
                if recursive || adj[name].iter().any(|c| timeout.contains(*c)) {
                    timeout.insert(name.to_owned());
                }
                if let Some(ef) = core.fn_effects.get(name) {
                    if ef.uses_hooks {
                        hook_fns.insert(name.to_owned());
                    }
                    if !timeout.contains(name)
                        && !ef.uses_hooks
                        && !ef.propagates_opt
                        && !ef.propagates_err
                        && !base.fns[name].2
                        && (!ef.may_refuse
                            || ef.refusal_codes.iter().all(|c| {
                                matches!(
                                    c.as_str(),
                                    "int-overflow" | "int-underflow" | "div-by-zero"
                                )
                            }) && !ef.refusal_codes.is_empty())
                        && adj[name].iter().all(|c| *c == name || pure.contains(*c))
                    {
                        pure.insert(name.to_owned());
                    }
                }
            }
            groups.push(group.into_iter().map(str::to_owned).collect());
        }
        let mut types = Self {
            mathematical: true,
            enums: crate::lang::usefulness::enum_sigs(&core.enums, &core.machines),
            math_pure: BTreeSet::new(),
            base,
            coerced: BTreeSet::new(),
            groups,
            fuel,
            timeout,
            pure,
            hook_fns,
            measured,
        };
        types.refine_pure_functions(core);
        // Keep the pure equations used by mathematical proofs. Runtime calls use
        // checked definitions for partial operations such as division by zero.
        types.math_pure.clone_from(&types.pure);
        types.mathematical = false;
        types.refine_pure_functions(core);
        types
    }

    pub fn fn_ident(&self, name: &str) -> String {
        if self.math_pure.contains(name) && !self.pure.contains(name) {
            format!("__kayo_checked_{name}")
        } else {
            format!("__kayo_fn_{name}")
        }
    }

    fn refine_pure_functions(&mut self, core: &CoreProgram) {
        let by_name = core
            .fns
            .iter()
            .map(|f| (&f.name, f))
            .collect::<BTreeMap<_, _>>();
        for group in &self.groups {
            let name = &group[0];
            if self.pure.contains(name) {
                let f = by_name[name];
                // Resolve conservative overflow effects with the actual operand types.
                // Visit callees first so a checked operation also affects its callers.
                let mut ctx = function_ctx(core, self, f, LeanMonad::Res);
                ctx.emit_expr(&f.body, Some(&f.ret_ty));
                if ctx.needs_res {
                    self.pure.remove(name);
                } else if ctx.needs_coercion {
                    self.coerced.insert(name.clone());
                }
            }
        }
    }
}

fn signature(f: &FnDecl, t: &TypeCtx) -> (String, String) {
    let mut ps = lean_fn_type_params(&f.type_params);
    let mut vs = String::new();
    if t.hook_fns.contains(&f.name) {
        ps.push_str(" (__kayo_hooks : __KayoHooks)");
        vs.push_str(" __kayo_hooks");
    }
    for p in &f.params {
        let v = lean_ident(&p.name);
        let _ = write!(ps, " ({v} : {})", lean_type(&p.ty));
        let _ = write!(vs, " {v}");
    }
    (ps, vs)
}

fn function_ctx<'a>(
    core: &'a CoreProgram,
    t: &'a TypeCtx,
    f: &'a FnDecl,
    monad: LeanMonad,
) -> LeanEmitCtx<'a> {
    let mut ctx = LeanEmitCtx::new(core, t, monad);
    ctx.function = Some(&f.name);
    for p in &f.params {
        ctx.locals.insert(p.name.clone(), p.ty.clone());
    }
    ctx
}

fn body(core: &CoreProgram, t: &TypeCtx, f: &FnDecl) -> String {
    let ef = core.fn_effects.get(&f.name);
    let monad = if ef.is_some_and(|e| e.propagates_opt) {
        LeanMonad::Opt
    } else if ef.is_some_and(|e| e.propagates_err) {
        LeanMonad::Err
    } else {
        LeanMonad::Res
    };
    if t.pure.contains(&f.name)
        && !t.coerced.contains(&f.name)
        && let Some(term) = super::direct::term(f, t)
    {
        return term;
    }
    let mut ctx = function_ctx(core, t, f, monad);
    let mut term = ctx.emit_expr(&f.body, Some(&f.ret_ty));
    if let Some(req) = &f.requires {
        let r = ctx.emit_expr(req, Some(&TypeExpr::Bool));
        term = format!(
            "(do let __req ← {r}; if __req then {term} else KayoLift.kRefuse \"fn-requires-failed\")"
        );
    }
    if let Some(d) = &f.decreases {
        let m = ctx.emit_expr(d, None);
        if t.fuel.contains_key(&f.name) {
            term = format!(
                "(if __prev.any (fun n => decide (__dec ≥ n)) then KayoLift.kRefuse \"decreases-not-decreasing\" else {term})"
            );
        }
        term = format!(
            "(do let __raw ← {m}; let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse \"decreases-negative\" else {term})"
        );
    }
    let ty = lean_type(&f.ret_ty);
    let err = if let TypeExpr::Result(_, e) = &f.ret_ty {
        lean_type(e)
    } else {
        "Unit".into()
    };
    if t.timeout.contains(&f.name) {
        let args = t
            .fuel
            .get(&f.name)
            .map_or_else(|| "Unit Unit".to_owned(), |tag| format!("{tag}In {tag}Out"));
        let finished = match monad {
            LeanMonad::Opt => {
                format!("KayoBody.finish ({term} : KayoBody {args} Unit {ty}) (fun _ => none)")
            }
            LeanMonad::Err => {
                format!("KayoBody.finish ({term} : KayoBody {args} {err} {ty}) Except.error")
            }
            LeanMonad::Res => term,
        };
        if t.fuel.contains_key(&f.name) {
            finished
        } else {
            format!("({finished} : KayoBody Unit Unit Empty {ty}).run (fun _ => .timeout)")
        }
    } else if t.pure.contains(&f.name) {
        format!("Id.run ({term} : Id {ty})")
    } else {
        match monad {
            LeanMonad::Res => term,
            LeanMonad::Opt => format!("kayoFinishOpt ({term} : KayoOpt {ty})"),
            LeanMonad::Err => format!("kayoFinishErr ({term} : KayoErr {err} {ty})"),
        }
    }
}

pub(super) fn emit_lean_fns_topo(project: &mut Project, core: &CoreProgram, t: &TypeCtx) {
    let by_name = core
        .fns
        .iter()
        .map(|f| (&f.name, f))
        .collect::<BTreeMap<_, _>>();
    let mut math = t.clone();
    math.mathematical = true;
    math.pure.clone_from(&t.math_pure);
    for group in &t.groups {
        let name = &group[0];
        let out = project.source(Ns::Value, name);
        if let Some(tag) = t.fuel.get(name) {
            let fs = group.iter().map(|n| by_name[n]).collect::<Vec<_>>();
            emit_group(out, core, t, tag, &fs);
            continue;
        }
        let f = by_name[name];
        if t.math_pure.contains(name) && !t.pure.contains(name) {
            emit_function(out, core, &math, f);
        }
        emit_function(out, core, t, f);
    }
}

fn emit_function(out: &mut String, core: &CoreProgram, t: &TypeCtx, f: &FnDecl) {
    let name = &f.name;
    let (ps, _) = signature(f, t);
    let wrap = if t.timeout.contains(name) {
        "Outcome "
    } else if t.pure.contains(name) {
        ""
    } else {
        "KayoRes "
    };
    let ty = lean_type(&f.ret_ty);
    let term = body(core, t, f);
    if core.pub_decls.contains(&(Ns::Value, name.clone())) {
        out.push_str("@[expose] ");
    }
    let _ = writeln!(
        out,
        "def {}{ps} : {wrap}{ty} :=\n  {term}",
        t.fn_ident(name)
    );
    if let Some(&i) = t.measured.get(name)
        && matches!(core.fn_recursion.get(name), Some(RecursionClass::Measure))
    {
        let v = lean_ident(&f.params[i].name);
        let _ = writeln!(
            out,
            "termination_by (KayoMeasure.kMeasure {v}).toNat\ndecreasing_by all_goals first | omega | simp [KayoMeasure.kMeasure]"
        );
    } else if let Some(RecursionClass::Structural {
        param_name,
        param_index,
    }) = core.fn_recursion.get(name)
        && !matches!(f.params[*param_index].ty, TypeExpr::List(_))
    {
        let _ = writeln!(out, "termination_by structural {}", lean_ident(param_name));
    }
}

// Pack the differently typed calls and returns of one recursive component
// into two sums. Each body uses KayoBody.request for recursive calls. The
// monad carries the refinement proof through bind, so the only remaining
// obligation is the same for every component, regardless of its size.
fn emit_group(out: &mut String, core: &CoreProgram, t: &TypeCtx, tag: &str, fs: &[&FnDecl]) {
    let _ = writeln!(out, "inductive {tag}In where");
    for f in fs {
        let (ps, _) = signature(f, t);
        let prev = if f.decreases.is_some() {
            " (__prev : Option Int)"
        } else {
            ""
        };
        let _ = writeln!(out, "  | call_{}{ps}{prev}", f.name);
    }
    let _ = writeln!(out, "inductive {tag}Out where");
    for f in fs {
        let _ = writeln!(
            out,
            "  | ret_{} : {} → {tag}Out",
            f.name,
            lean_type(&f.ret_ty)
        );
    }
    for f in fs {
        let (ps, _) = signature(f, t);
        let prev = if f.decreases.is_some() {
            " (__prev : Option Int)"
        } else {
            ""
        };
        let term = body(core, t, f);
        let _ = writeln!(
            out,
            "def __kayo_body_{}{ps}{prev} : KayoBody {tag}In {tag}Out Empty {} :=\n  {term}",
            f.name,
            lean_type(&f.ret_ty)
        );
    }
    let _ = writeln!(
        out,
        "def {tag}_body : {tag}In → KayoBody {tag}In {tag}Out Empty {tag}Out"
    );
    for f in fs {
        let (_, vs) = signature(f, t);
        let prev = if f.decreases.is_some() { " __prev" } else { "" };
        let n = &f.name;
        let _ = writeln!(
            out,
            "  | .call_{n}{vs}{prev} => do let v ← __kayo_body_{n}{vs}{prev}; pure (.ret_{n} v)"
        );
    }
    let _ = writeln!(
        out,
        "def {tag}_step (r : {tag}In → Outcome {tag}Out) (s : {tag}In) := ({tag}_body s).run r\ntheorem {tag}_fuel_mono : FuelMono (runFuel {tag}_step) :=\n  runFuel_mono_of_step_mono _ (KayoBody.mono {tag}_body)"
    );
    for f in fs {
        let (ps, vs) = signature(f, t);
        let prev = if f.decreases.is_some() { " none" } else { "" };
        let n = &f.name;
        let ty = lean_type(&f.ret_ty);
        let mut fuel = String::from("fuel");
        while f.params.iter().any(|p| p.name == fuel) || f.type_params.contains(&fuel) {
            fuel.push('\'');
        }
        let _ = writeln!(
            out,
            "def __kayo_fn_{n}_fuel ({fuel} : Nat){ps} : Outcome {ty} := do\n  match ← runFuel {tag}_step {fuel} (.call_{n}{vs}{prev}) with\n  | .ret_{n} v => pure v\n  | _ => .refused \"invalid-dispatch\""
        );
        if core.pub_decls.contains(&(Ns::Value, n.clone())) {
            out.push_str("@[expose] ");
        }
        let _ = writeln!(
            out,
            "def __kayo_fn_{n}{ps} : Outcome {ty} := __kayo_fn_{n}_fuel defaultFuel{vs}"
        );
    }
}
