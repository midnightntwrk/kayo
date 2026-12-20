#![forbid(unsafe_code)]
//! `LeanLayer` (`A4`): emits deterministic, `set_option autoImplicit false`, zero-`sorry`,
//! zero-`axiom`, zero-`unsafe` Lean 4 modules (`Spec.lean` + `lakefile.lean`) that both
//! constructively type-check (lenses, exact codec roundtrip theorems, machine `step_sound` proofs,
//! `law` propositions) AND execute to exact canonical parity under `lean --run`.

pub mod audit;
pub mod certify;
pub mod meta;
pub mod obligations;
pub mod trace_val;
pub use certify::certify;
pub use meta::{MetaConfig, MetaKind, emit_meta, is_counterexample_module};
pub use trace_val::{
    TraceValidationReport, assert_false_law_unprovable_in_lean, emit_trace_validation_module,
    validate_core_eval_trace_in_lean,
};
mod data;
mod direct;
mod expr;
mod functions;
mod grammar;
mod machine;
mod mapping;
pub(crate) mod prelude;
mod project;
pub use project::TOOLCHAIN;

use crate::lang::backend::lean::expr::{LeanEmitCtx, LeanMonad};
use crate::lang::backend::lean::grammar::emit_lean_grammar;
use crate::lang::backend::lean::machine::emit_lean_machine;
use crate::lang::backend::{Backend, BackendOutput, EmittedFile};
use crate::lang::core_ir::DeclNamespace as Ns;
use crate::lang::core_ir::{CoreConst, CoreMachine, CoreProgram};
use crate::lang::core_ir::{
    EnumDecl, FnDecl, LawBody, LawDecl, QueryDecl, StructDecl, TypeExpr, VariantDecl, VariantKind,
};
use crate::lang::span::LangError;
use functions::{TypeCtx, emit_lean_fns_topo};
use project::Project;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// `LeanLayer` Lean 4 code generator.
pub struct LeanBackend;

impl Backend for LeanBackend {
    fn emit(&self, core: &CoreProgram) -> Result<BackendOutput, LangError> {
        let spec_lean = emit_lean_spec(core)?;
        let lakefile = "import Lake\nopen Lake DSL\n\npackage «kayo-spec» where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n\nlean_lib «Spec»\n".to_owned();
        let manifest = emit_lean_manifest_json(core)?;
        Ok(BackendOutput {
            files: vec![
                EmittedFile {
                    path: "lakefile.lean".to_owned(),
                    contents: lakefile,
                },
                EmittedFile {
                    path: "Spec.lean".to_owned(),
                    contents: spec_lean,
                },
                EmittedFile {
                    path: "manifest.json".to_owned(),
                    contents: manifest,
                },
            ],
        })
    }
}

fn emit_lean_manifest_json(core: &CoreProgram) -> Result<String, LangError> {
    let table = core.digest_table();
    let def_digests: serde_json::Map<String, serde_json::Value> = table
        .defs
        .iter()
        .map(|((ns, name), d)| {
            (
                format!("{ns:?}::{name}"),
                serde_json::json!({
                    "interface": d.interface.to_string(),
                    "semantic": d.semantic.to_string(),
                    "transitive": d.transitive.to_string(),
                }),
            )
        })
        .collect();
    serde_json::to_string_pretty(&serde_json::json!({
        "format": "kayo-lean-manifest/1",
        "semantic_digest": core.semantic_digest,
        "def_digests": def_digests,
    }))
    .map_err(|e| LangError::Backend {
        backend: "lean",
        detail: e.to_string(),
    })
}

fn emit_lean_spec_world1(
    out: &mut String,
    core: &CoreProgram,
    types: &TypeCtx,
) -> Result<(), LangError> {
    prelude::standalone(out);
    let mut project = Project::default();
    emit_world(&mut project, core, types)?;
    out.push_str(&project.shared);
    Ok(())
}

fn emit_world(project: &mut Project, core: &CoreProgram, types: &TypeCtx) -> Result<(), LangError> {
    let order = crate::lang::analyze::world2_order(core)?;
    if !types.timeout.is_empty() {
        project.shared.push_str(include_str!("Fuel.lean"));
    }
    let deferred = emit_data_decls_topo(project, core);
    project.flush_shared_types();
    let early_types = !deferred.is_empty();
    if !core.machines.is_empty() {
        project.shared.push_str(include_str!("Rule.lean"));
    }
    emit_lean_tape_groups(&mut project.shared, core);
    if early_types {
        for m in topo_sort_machines(&core.machines) {
            machine::emit_machine_types(&mut project.shared, m, &core.tape_groups);
        }
        let items = data_items(core);
        for (scc, recursive) in deferred {
            data::emit(&mut project.shared, &scc, &items, recursive);
        }
    }
    emit_lean_hooks(&mut project.shared, core);
    if !core.consts.is_empty() {
        crate::lang::core_eval::check_constants(core).map_err(|e| project::backend_error(&e))?;
    }
    emit_lean_consts(&mut project.shared, core, types);
    for g in &core.grammars {
        if g.scanner_machine().is_some() || g.is_data_dependent() {
            return Err(LangError::Backend {
                backend: "lean",
                detail: format!(
                    "grammar `{}` requires Tier B/C runtime support unsupported by LeanBackend",
                    g.name
                ),
            });
        }
        emit_lean_grammar(project.source(Ns::Grammar, &g.name), g);
    }
    emit_lean_fns_topo(project, core, types);
    for m in &core.mappings {
        mapping::emit(project.source(Ns::Mapping, &m.name), types, m);
    }
    for m in topo_sort_machines(&core.machines) {
        emit_lean_machine(
            project.source(Ns::Machine, &m.name),
            core,
            types,
            m,
            early_types,
        );
    }
    let queries: BTreeMap<_, _> = core.queries.iter().map(|q| (q.name.as_str(), q)).collect();
    let laws: BTreeMap<_, _> = core.laws.iter().map(|l| (l.name.as_str(), l)).collect();
    for name in &order {
        let name = name.as_str();
        if let Some(q) = queries.get(name) {
            emit_lean_query(project.source(Ns::Query, name), core, types, q);
        } else {
            emit_lean_law(project.source(Ns::Law, name), core, types, laws[name]);
        }
    }
    Ok(())
}

fn emit_lean_spec(core: &CoreProgram) -> Result<String, LangError> {
    let types = TypeCtx::from_core(core);
    let mut out = String::with_capacity(16_384);
    emit_lean_spec_world1(&mut out, core, &types)?;
    // 11. World-2 isolated test entrypoint (`core.tests.first()` only!)
    emit_lean_test_main(&mut out, core, &types);
    out.push_str("end KayoSpec\n");
    Ok(out)
}

/// Emit a single zero-`sorry`, zero-`axiom` Lean 4 file containing World-1 ONCE plus batch test
/// execution for all `tests`, avoiding $N\times$ Lean startup and elaboration in `run_kayo_flow`.
///
/// # Errors
///
/// Returns [`LangError::Backend`] if the zero-`sorry`/zero-`axiom`/zero-`unsafe` contract fails.
pub fn emit_batch_lean_spec(
    core: &CoreProgram,
    tests: &[&crate::lang::core_ir::TestDecl],
) -> Result<String, LangError> {
    batch_source(core, tests).map(|(source, _)| source)
}

pub(crate) fn batch_source(
    core: &CoreProgram,
    tests: &[&crate::lang::core_ir::TestDecl],
) -> Result<(String, usize), LangError> {
    let types = TypeCtx::from_core(core);
    let mut out = String::with_capacity(16_384);
    emit_lean_spec_world1(&mut out, core, &types)?;
    let boundary = out.len();
    for (idx, test) in tests.iter().enumerate() {
        let mut ectx = LeanEmitCtx::new(core, &types, LeanMonad::Res);
        let hooks_e = ectx.emit_hooks_override(&test.hook_binds);
        let body_e = ectx.emit_expr(&test.body, None);
        let _ = writeln!(
            out,
            "def __kayo_vec_{idx} : String :=\n  let res : Outcome _ := do\n    let __kayo_hooks := __KayoHooks.empty\n    let __kayo_hooks ← {hooks_e}\n    {body_e}\n  kayoFormatOutcome res\n"
        );
    }
    out.push_str("end KayoSpec\n\ndef main : IO Unit := do\n");
    for idx in 0..tests.len() {
        let _ = writeln!(
            out,
            "  let r{idx} := KayoSpec.__kayo_vec_{idx}\n  IO.println s!\"@@@KAYO_VEC {idx} {{r{idx}.utf8ByteSize}}\"\n  IO.println r{idx}"
        );
    }
    if out.contains("sorry")
        || out.contains("\naxiom ")
        || out.contains("\nunsafe ")
        || out.contains("implemented_by")
    {
        return Err(LangError::Backend {
            backend: "lean",
            detail: "emitted batch Lean 4 violated zero-sorry/zero-axiom/zero-unsafe contract"
                .to_owned(),
        });
    }
    Ok((out, boundary))
}

enum DataItem<'a> {
    Struct(&'a StructDecl),
    Enum(&'a EnumDecl),
}

fn build_data_dep_graph<'a>(
    items: &BTreeMap<&'a str, DataItem<'a>>,
    machines: &BTreeSet<&'a str>,
) -> BTreeMap<&'a str, Vec<&'a str>> {
    let mut adj: BTreeMap<&'a str, Vec<&'a str>> = BTreeMap::new();
    for (&name, item) in items {
        let mut deps = BTreeSet::new();
        match item {
            DataItem::Struct(s) => {
                for f in &s.fields {
                    collect_named_types(&f.ty, &mut deps);
                }
            }
            DataItem::Enum(e) => {
                for v in &e.variants {
                    match &v.kind {
                        VariantKind::Unit => {}
                        VariantKind::Tuple(ts) => {
                            for t in ts {
                                collect_named_types(t, &mut deps);
                            }
                        }
                        VariantKind::Struct(fs) => {
                            for f in fs {
                                collect_named_types(&f.ty, &mut deps);
                            }
                        }
                    }
                }
            }
        }
        let edges: Vec<&'a str> = deps
            .into_iter()
            .filter_map(|d| {
                items
                    .keys()
                    .chain(machines.iter())
                    .find(|&&k| k == d)
                    .copied()
            })
            .collect();
        adj.insert(name, edges);
    }
    adj
}

/// Tarjan's strongly connected components algorithm in reverse topological order
/// (callees / referenced types before callers / referencing types).
fn tarjan_scc<'a>(
    nodes: impl IntoIterator<Item = &'a str>,
    adj: &BTreeMap<&'a str, Vec<&'a str>>,
) -> Vec<Vec<&'a str>> {
    struct State<'a> {
        index: usize,
        indices: BTreeMap<&'a str, usize>,
        lowlink: BTreeMap<&'a str, usize>,
        on_stack: BTreeSet<&'a str>,
        stack: Vec<&'a str>,
        sccs: Vec<Vec<&'a str>>,
    }
    impl<'a> State<'a> {
        fn strongconnect(&mut self, v: &'a str, adj: &BTreeMap<&'a str, Vec<&'a str>>) {
            self.indices.insert(v, self.index);
            self.lowlink.insert(v, self.index);
            self.index += 1;
            self.stack.push(v);
            self.on_stack.insert(v);
            if let Some(neighbors) = adj.get(v) {
                for &w in neighbors {
                    if !self.indices.contains_key(w) {
                        self.strongconnect(w, adj);
                        let lw = self.lowlink[w];
                        let lv = self.lowlink[v];
                        self.lowlink.insert(v, lv.min(lw));
                    } else if self.on_stack.contains(w) {
                        let iw = self.indices[w];
                        let lv = self.lowlink[v];
                        self.lowlink.insert(v, lv.min(iw));
                    }
                }
            }
            if self.lowlink[v] == self.indices[v] {
                let mut comp = Vec::new();
                while let Some(w) = self.stack.pop() {
                    self.on_stack.remove(w);
                    comp.push(w);
                    if w == v {
                        break;
                    }
                }
                self.sccs.push(comp);
            }
        }
    }

    let mut state = State {
        index: 0,
        indices: BTreeMap::new(),
        lowlink: BTreeMap::new(),
        on_stack: BTreeSet::new(),
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    for v in nodes {
        if !state.indices.contains_key(v) {
            state.strongconnect(v, adj);
        }
    }
    state.sccs
}

fn data_items(core: &CoreProgram) -> BTreeMap<&str, DataItem<'_>> {
    let mut items: BTreeMap<&str, DataItem<'_>> = BTreeMap::new();
    for s in &core.structs {
        items.insert(s.name.as_str(), DataItem::Struct(s));
    }
    for e in &core.enums {
        items.insert(e.name.as_str(), DataItem::Enum(e));
    }
    items
}

fn collect_shared_pinned_types(
    core: &CoreProgram,
    items: &BTreeMap<&str, DataItem<'_>>,
    deps: &BTreeMap<&str, Vec<&str>>,
    adj: &BTreeMap<&str, Vec<&str>>,
    late: &BTreeSet<&str>,
) -> BTreeSet<String> {
    let mut shared_pinned = BTreeSet::new();
    for tapes in core.tape_groups.values() {
        for t in tapes {
            collect_named_types(&t.ty, &mut shared_pinned);
        }
    }
    for h in &core.hooks {
        for f in &h.fns {
            for p in &f.params {
                collect_named_types(&p.ty, &mut shared_pinned);
            }
            collect_named_types(&f.ret_ty, &mut shared_pinned);
        }
    }
    for c in &core.consts {
        collect_named_types(&c.ty, &mut shared_pinned);
    }
    let has_deferred_machine_dep = items
        .keys()
        .any(|name| deps[name].iter().any(|dep| late.contains(dep)));
    if has_deferred_machine_dep {
        for m in &core.machines {
            if let Some(em) = &m.emits {
                collect_named_types(em, &mut shared_pinned);
            }
            for t in &m.tapes {
                collect_named_types(&t.ty, &mut shared_pinned);
            }
            for st in &m.states {
                match &st.kind {
                    VariantKind::Unit => {}
                    VariantKind::Tuple(ts) => {
                        for t in ts {
                            collect_named_types(t, &mut shared_pinned);
                        }
                    }
                    VariantKind::Struct(fs) => {
                        for f in fs {
                            collect_named_types(&f.ty, &mut shared_pinned);
                        }
                    }
                }
            }
        }
    }
    let mut stack: Vec<String> = shared_pinned.iter().cloned().collect();
    while let Some(name) = stack.pop() {
        if let Some(children) = adj.get(name.as_str()) {
            for &child in children {
                if shared_pinned.insert(child.to_owned()) {
                    stack.push(child.to_owned());
                }
            }
        }
    }
    shared_pinned
}

fn emit_data_decls_topo<'a>(
    project: &mut Project,
    core: &'a CoreProgram,
) -> Vec<(Vec<&'a str>, bool)> {
    let mut deferred = Vec::new();
    let mut late: BTreeSet<_> = core.machines.iter().map(|m| m.name.as_str()).collect();
    let items = data_items(core);
    let deps = build_data_dep_graph(&items, &late);
    let mut adj = deps.clone();
    for edges in adj.values_mut() {
        edges.retain(|e| items.contains_key(e));
    }

    let shared_pinned = if project.is_modular() {
        collect_shared_pinned_types(core, &items, &deps, &adj, &late)
    } else {
        BTreeSet::new()
    };

    // Module import reachability map so a type placed in `Spec/<Owner>.lean` never references a
    // type placed in a module that `<Owner>` does not transitively import.
    let mut transitive_imports: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for m in &core.modules {
        let mut reach = BTreeSet::from([m.id.as_str()]);
        for imp in &m.imports {
            reach.insert(imp.as_str());
            if let Some(sub) = transitive_imports.get(imp.as_str()) {
                reach.extend(sub.iter().copied());
            }
        }
        transitive_imports.insert(m.id.as_str(), reach);
    }

    let mut placed_owner: BTreeMap<&str, Option<&str>> = BTreeMap::new();

    for mut scc in tarjan_scc(items.keys().copied(), &adj) {
        scc.sort_unstable();
        let recursive = scc.len() > 1 || adj[scc[0]].contains(&scc[0]);
        if scc
            .iter()
            .any(|name| deps[name].iter().any(|dep| late.contains(dep)))
        {
            late.extend(scc.iter().copied());
            deferred.push((scc, recursive));
        } else {
            let owner = if project.is_modular()
                && !scc.iter().any(|name| shared_pinned.contains(*name))
            {
                let mut owners: BTreeSet<&str> = BTreeSet::new();
                for name in &scc {
                    if let Some(m) = core.decl_modules.get(Ns::Type, name) {
                        owners.insert(m.as_str());
                    } else {
                        owners.clear();
                        break;
                    }
                }
                if owners.len() == 1 {
                    let candidate = *owners.iter().next().unwrap_or(&"");
                    let can_see_all_deps = transitive_imports.get(candidate).is_some_and(|reach| {
                        scc.iter().all(|name| {
                            adj[name].iter().all(|dep| {
                                match placed_owner.get(dep).copied().flatten() {
                                    None => true, // lives in Spec/Types.lean
                                    Some(dep_owner) => reach.contains(dep_owner),
                                }
                            })
                        })
                    });
                    can_see_all_deps.then_some(candidate)
                } else {
                    None
                }
            } else {
                None
            };
            for &name in &scc {
                placed_owner.insert(name, owner);
            }
            let (type_out, impl_out) = project.type_targets(owner);
            data::emit_decls(type_out, &scc, &items);
            data::emit_traversals(impl_out, &scc, &items, recursive);
        }
    }
    deferred
}

fn collect_named_types(ty: &TypeExpr, out: &mut BTreeSet<String>) {
    match ty {
        TypeExpr::Named(n, args) => {
            out.insert(n.clone());
            for a in args {
                collect_named_types(a, out);
            }
        }
        TypeExpr::Option(t) | TypeExpr::List(t) | TypeExpr::Set(t) | TypeExpr::Trace(t) => {
            collect_named_types(t, out);
        }
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, ..) => {
            collect_named_types(a, out);
            collect_named_types(b, out);
        }
        _ => {}
    }
}

fn lean_tape_group_type(ty: &TypeExpr, core: &CoreProgram) -> String {
    match ty {
        TypeExpr::Named(n, args)
            if args.is_empty() && core.machines.iter().any(|m| m.name == *n) =>
        {
            format!("{n}__Inst")
        }
        TypeExpr::Map(k, v) => format!(
            "(KayoMap {} {})",
            lean_tape_group_type(k, core),
            lean_tape_group_type(v, core)
        ),
        TypeExpr::Option(t) => format!("(Option {})", lean_tape_group_type(t, core)),
        TypeExpr::List(t) => format!("(List {})", lean_tape_group_type(t, core)),
        TypeExpr::Tuple(a, b, ..) => format!(
            "({} × {})",
            lean_tape_group_type(a, core),
            lean_tape_group_type(b, core)
        ),
        other => lean_type(other),
    }
}

fn emit_lean_tape_groups(out: &mut String, core: &CoreProgram) {
    for (gname, tapes) in &core.tape_groups {
        let _ = writeln!(out, "structure Group{gname} where");
        for t in tapes {
            let _ = writeln!(
                out,
                "  {} : {}",
                lean_ident(&t.name),
                lean_tape_group_type(&t.ty, core)
            );
        }
        out.push_str("  deriving Repr, BEq\n\n");
        let _ = writeln!(out, "class Has{gname} (S : Type) where");
        let _ = writeln!(out, "  get : S → Group{gname}");
        let _ = writeln!(out, "  set : S → Group{gname} → S\n");
    }
}

fn emit_lean_hooks(out: &mut String, core: &CoreProgram) {
    for h in &core.hooks {
        let _ = writeln!(out, "structure {}Hooks where", h.name);
        for f in &h.fns {
            let sig = f
                .params
                .iter()
                .map(|p| lean_type(&p.ty))
                .chain(std::iter::once(lean_type(&f.ret_ty)))
                .collect::<Vec<_>>()
                .join(" → ");
            let _ = writeln!(out, "  {} : {sig}", lean_ident(&f.name));
        }
        out.push('\n');
    }

    out.push_str("structure __KayoHooks where\n");
    if core.hooks.is_empty() {
        out.push_str("  __dummy : Unit := ()\n");
    } else {
        for h in &core.hooks {
            for f in &h.fns {
                let key_ty = lean_hook_key_type(&f.params);
                let ret_ty = lean_type(&f.ret_ty);
                let field = format!("{}_{}", h.name.to_ascii_lowercase(), f.name);
                let _ = writeln!(out, "  {field} : List ({key_ty} × {ret_ty}) := []");
            }
        }
    }
    out.push_str("  deriving Repr\n\n");
    out.push_str("def __KayoHooks.empty : __KayoHooks := {}\n\n");

    for h in &core.hooks {
        for f in &h.fns {
            let ret_ty = lean_type(&f.ret_ty);
            let field = format!("{}_{}", h.name.to_ascii_lowercase(), f.name);
            let param_binders: Vec<String> = f
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| format!("(a{i} : {})", lean_type(&p.ty)))
                .collect();
            let key_expr = lean_hook_key_expr(f.params.len());
            let binders_s = if param_binders.is_empty() {
                String::new()
            } else {
                format!(" {}", param_binders.join(" "))
            };
            let _ = writeln!(
                out,
                "def __kayo_hook_{field} (hooks : __KayoHooks){binders_s} : KayoRes {ret_ty} :=\n  match hooks.{field}.find? (fun p => p.1 == {key_expr}) with\n  | Option.some p => KayoRes.ok p.2\n  | Option.none => KayoRes.refused \"hook-unbound\"\n"
            );
        }
    }
}

fn lean_hook_key_type(params: &[crate::lang::core_ir::Param]) -> String {
    match params {
        [] => "Unit".to_owned(),
        [p] => lean_type(&p.ty),
        ps => {
            let mut acc = lean_type(&ps[ps.len() - 1].ty);
            for p in ps[..ps.len() - 1].iter().rev() {
                acc = format!("({} × {acc})", lean_type(&p.ty));
            }
            acc
        }
    }
}

fn lean_hook_key_expr(arity: usize) -> String {
    match arity {
        0 => "()".to_owned(),
        1 => "a0".to_owned(),
        n => {
            let mut acc = format!("a{}", n - 1);
            for i in (0..n - 1).rev() {
                acc = format!("(a{i}, {acc})");
            }
            acc
        }
    }
}

fn emit_lean_consts(out: &mut String, core: &CoreProgram, types: &TypeCtx) {
    let mut sorted: Vec<&CoreConst> = Vec::with_capacity(core.consts.len());
    let mut visited = BTreeSet::new();
    let by_name: BTreeMap<&str, &CoreConst> =
        core.consts.iter().map(|c| (c.name.as_str(), c)).collect();
    for c in &core.consts {
        visit_const_topo(c.name.as_str(), &by_name, &mut visited, &mut sorted);
    }
    for c in sorted {
        let mut ectx = LeanEmitCtx::new(core, types, LeanMonad::Res);
        let ty_s = lean_type(&c.ty);
        let rhs = ectx.emit_expr(&c.value, Some(&c.ty));
        let _ = writeln!(
            out,
            "def {} : {ty_s} :=\n  let __kayo_hooks := __KayoHooks.empty\n  match ({rhs} : KayoRes {ty_s}) with\n  | .ok v => v\n  | .refused _ => default\n",
            lean_ident(&c.name)
        );
    }
}

fn visit_const_topo<'a>(
    name: &'a str,
    by_name: &BTreeMap<&'a str, &'a CoreConst>,
    visited: &mut BTreeSet<&'a str>,
    out: &mut Vec<&'a CoreConst>,
) {
    if !visited.insert(name) {
        return;
    }
    if let Some(&c) = by_name.get(name) {
        let mut refs = BTreeSet::new();
        collect_expr_vars(&c.value, &mut refs);
        for r in refs {
            if r != name
                && let Some(&k) = by_name.keys().find(|&&k| k == r)
            {
                visit_const_topo(k, by_name, visited, out);
            }
        }
        out.push(c);
    }
}

fn emit_lean_query(out: &mut String, core: &CoreProgram, types: &TypeCtx, q: &QueryDecl) {
    let mut ectx = LeanEmitCtx::new(core, types, LeanMonad::Res);
    let mut params = vec!["(__kayo_hooks : __KayoHooks)".to_owned()];
    for p in &q.params {
        ectx.locals.insert(p.name.clone(), p.ty.clone());
        params.push(format!("({} : {})", lean_ident(&p.name), lean_type(&p.ty)));
    }
    let body = ectx.emit_expr(&q.body, Some(&q.ret_ty));
    let _ = writeln!(
        out,
        "def __kayo_query_{} {} : Outcome {} :=\n  {body}\n",
        lean_ident(&q.name),
        params.join(" "),
        lean_type(&q.ret_ty)
    );
}

#[expect(
    clippy::too_many_lines,
    reason = "emits Expr, ForallVal (with WF & fuel-free statements), Steps, and Runs laws"
)]
fn emit_lean_law(out: &mut String, core: &CoreProgram, types: &TypeCtx, law: &LawDecl) {
    let lname = lean_ident(&law.name);
    let mut ectx = LeanEmitCtx::new(core, types, LeanMonad::Res);
    match &law.body {
        LawBody::Expr(e) => {
            let mut callees = BTreeSet::new();
            collect_expr_callees(e, &mut callees);
            let uses_fuel = callees.iter().any(|c| types.fuel.contains_key(c));
            if uses_fuel {
                ectx.law_fuel_param = true;
                let b = ectx.emit_expr(e, Some(&TypeExpr::Bool));
                let _ = writeln!(
                    out,
                    "def __kayo_law_{lname}_fuel (__kayo_fuel : Nat) (__kayo_hooks : __KayoHooks) : Outcome Bool :=\n  {b}\n"
                );
                let _ = writeln!(
                    out,
                    "def __kayo_law_{lname} (__kayo_hooks : __KayoHooks) : Outcome Bool :=\n  __kayo_law_{lname}_fuel defaultFuel __kayo_hooks\n"
                );
                let _ = writeln!(
                    out,
                    "def law_{lname} : Prop :=\n  ∀ (__kayo_fuel : Nat) (__res : Bool), __kayo_law_{lname}_fuel __kayo_fuel __KayoHooks.empty = Outcome.ok __res → __res = true\n"
                );
            } else {
                let b = ectx.emit_expr(e, Some(&TypeExpr::Bool));
                let _ = writeln!(
                    out,
                    "def __kayo_law_{lname} (__kayo_hooks : __KayoHooks) : Outcome Bool :=\n  {b}\n"
                );
                let _ = writeln!(
                    out,
                    "def law_{lname} : Prop :=\n  __kayo_law_{lname} __KayoHooks.empty = Outcome.ok true\n"
                );
            }
        }
        LawBody::ForallVal { params, body } => {
            let mut ps = vec!["(__kayo_hooks : __KayoHooks)".to_owned()];
            let mut prop_ps = Vec::new();
            let mut arg_names = Vec::new();
            let mut wf_hyps = Vec::new();
            for p in params {
                ectx.locals.insert(p.name.clone(), p.ty.clone());
                let pn = lean_ident(&p.name);
                let pt = lean_type(&p.ty);
                ps.push(format!("({pn} : {pt})"));
                prop_ps.push(format!("({pn} : {pt})"));
                arg_names.push(pn.clone());
                if matches!(p.ty, TypeExpr::Map(..) | TypeExpr::Set(..)) {
                    wf_hyps.push(format!("{pn}.WF → "));
                }
            }
            let wf_prefix = wf_hyps.join("");
            let mut callees = BTreeSet::new();
            collect_expr_callees(body, &mut callees);
            let uses_fuel = callees.iter().any(|c| types.fuel.contains_key(c));
            if uses_fuel {
                ectx.law_fuel_param = true;
                let b = ectx.emit_expr(body, Some(&TypeExpr::Bool));
                let _ = writeln!(
                    out,
                    "def __kayo_law_{lname}_fuel (__kayo_fuel : Nat) {} : Outcome Bool :=\n  {b}\n",
                    ps.join(" ")
                );
                let _ = writeln!(
                    out,
                    "def __kayo_law_{lname} {} : Outcome Bool :=\n  __kayo_law_{lname}_fuel defaultFuel __kayo_hooks {}\n",
                    ps.join(" "),
                    arg_names.join(" ")
                );
                let _ = writeln!(
                    out,
                    "def law_{lname} : Prop :=\n  ∀ {}, {wf_prefix}∀ (__kayo_fuel : Nat) (__res : Bool), __kayo_law_{lname}_fuel __kayo_fuel __KayoHooks.empty {} = Outcome.ok __res → __res = true\n",
                    prop_ps.join(" "),
                    arg_names.join(" ")
                );
            } else {
                let b = ectx.emit_expr(body, Some(&TypeExpr::Bool));
                let _ = writeln!(
                    out,
                    "def __kayo_law_{lname} {} : Outcome Bool :=\n  {b}\n",
                    ps.join(" ")
                );
                let _ = writeln!(
                    out,
                    "def law_{lname} : Prop :=\n  ∀ {}, {wf_prefix}__kayo_law_{lname} __KayoHooks.empty {} = Outcome.ok true\n",
                    prop_ps.join(" "),
                    arg_names.join(" ")
                );
            }
        }
        LawBody::Steps {
            s1,
            s2,
            machine,
            body,
            ..
        } => {
            let st_ty = TypeExpr::Named(format!("{machine}__Step"), Vec::new());
            let ev_ty = core
                .machines
                .iter()
                .find(|m| m.name == *machine)
                .and_then(|m| m.emits.as_ref())
                .map_or_else(|| "Unit".to_owned(), lean_type);
            ectx.locals.insert(s1.clone(), st_ty.clone());
            ectx.locals.insert(s2.clone(), st_ty);
            let b = ectx.emit_expr(body, Some(&TypeExpr::Bool));
            let rs1 = lean_ident(s1);
            let rs2 = lean_ident(s2);
            let _ = writeln!(
                out,
                "def __kayo_law_{lname} (__kayo_hooks : __KayoHooks) (tr : List {machine}StepRec) : Outcome Bool :=\n  let rec go : List {machine}StepRec → Outcome Bool\n    | {rs1} :: {rs2} :: rest => do\n      let ok ← {b}\n      if ok then go ({rs2} :: rest) else pure false\n    | _ => pure true\n  go tr\n"
            );
            let _ = writeln!(
                out,
                "def law_{lname} : Prop :=\n  ∀ (hooks : __KayoHooks) (c1 c2 : {machine}Cfg) (ev0 ev : Option {ev_ty}) (lbl : {machine}Label), {machine}Step hooks c1 lbl (.ok c2 ev) → __kayo_law_{lname} hooks [{{ tapes := c1.tapes, state := c1.state, event := ev0 }}, {{ tapes := c2.tapes, state := c2.state, event := ev }}] = Outcome.ok true\n"
            );
        }
        LawBody::Runs {
            first,
            mid,
            last,
            machine,
            body,
            ..
        } => {
            let st_ty = TypeExpr::Named(format!("{machine}__Step"), Vec::new());
            ectx.locals.insert(first.clone(), st_ty.clone());
            ectx.locals.insert(last.clone(), st_ty.clone());
            if let Some(mvar) = mid {
                ectx.locals
                    .insert(mvar.clone(), TypeExpr::List(Box::new(st_ty)));
            }
            let b = ectx.emit_expr(body, Some(&TypeExpr::Bool));
            let rf = lean_ident(first);
            let rl = lean_ident(last);
            let mid_bind = mid.as_deref().map_or_else(String::new, |m| {
                format!("let {} := kayoListInit tr.tail; ", lean_ident(m))
            });
            let _ = writeln!(
                out,
                "def __kayo_law_{lname} (__kayo_hooks : __KayoHooks) (tr : List {machine}StepRec) : Outcome Bool :=\n  match tr with\n  | [] => pure true\n  | [_] => pure true\n  | _ => do\n    let {rf} ← KayoLift.kLift (kayoListFirst tr)\n    let {rl} ← KayoLift.kLift (kayoListLast tr)\n    {mid_bind}{b}\n"
            );
            let _ = writeln!(
                out,
                "def law_{lname} : Prop :=\n  ∀ (hooks : __KayoHooks) (tr : List {machine}StepRec), {machine}Run hooks tr → __kayo_law_{lname} hooks tr = Outcome.ok true\n"
            );
        }
    }
}

fn emit_lean_test_main(out: &mut String, core: &CoreProgram, types: &TypeCtx) {
    let Some(test) = core.tests.first() else {
        out.push_str("def __kayo_test_main : String :=\n  \"finished:unit\"\n\n");
        return;
    };
    let mut ectx = LeanEmitCtx::new(core, types, LeanMonad::Res);
    let hooks_e = ectx.emit_hooks_override(&test.hook_binds);
    let body_e = ectx.emit_expr(&test.body, None);
    let _ = writeln!(
        out,
        "def __kayo_test_main : String :=\n  let res : Outcome _ := do\n    let __kayo_hooks := __KayoHooks.empty\n    let __kayo_hooks ← {hooks_e}\n    {body_e}\n  kayoFormatOutcome res\n"
    );
}

fn topo_sort_machines(machines: &[CoreMachine]) -> Vec<&CoreMachine> {
    let by_name: BTreeMap<&str, &CoreMachine> =
        machines.iter().map(|m| (m.name.as_str(), m)).collect();
    let mut visited = BTreeSet::new();
    let mut out = Vec::with_capacity(machines.len());
    for m in machines {
        visit_machine_topo(m.name.as_str(), &by_name, &mut visited, &mut out);
    }
    out
}

fn visit_machine_topo<'a>(
    name: &'a str,
    by_name: &BTreeMap<&'a str, &'a CoreMachine>,
    visited: &mut BTreeSet<&'a str>,
    out: &mut Vec<&'a CoreMachine>,
) {
    if !visited.insert(name) {
        return;
    }
    if let Some(&m) = by_name.get(name) {
        if let Some(base) = &m.refines
            && let Some(&bk) = by_name.keys().find(|&&k| k == base.as_str())
        {
            visit_machine_topo(bk, by_name, visited, out);
        }
        out.push(m);
    }
}

fn collect_expr_vars(expr: &crate::lang::core_ir::Expr, out: &mut BTreeSet<String>) {
    if let Some(name) = expr.reference() {
        out.insert(name.to_owned());
    }
    crate::lang::core_ir::for_each_child(expr, &mut |child| collect_expr_vars(child, out));
}

fn collect_expr_callees(expr: &crate::lang::core_ir::Expr, out: &mut BTreeSet<String>) {
    if let crate::lang::core_ir::Expr::Call { callee, .. } = expr {
        out.insert(callee.clone());
    }
    crate::lang::core_ir::for_each_child(expr, &mut |child| collect_expr_callees(child, out));
}

pub(super) fn emit_lean_variant(out: &mut String, v: &VariantDecl, owner: &str, tps: &[String]) {
    let owner_app = lean_type_app(owner, tps);
    match &v.kind {
        VariantKind::Unit => {
            let _ = writeln!(out, "  | {} : {owner_app}", v.name);
        }
        VariantKind::Tuple(ts) => {
            let sig = ts
                .iter()
                .map(lean_type)
                .chain(std::iter::once(owner_app))
                .collect::<Vec<_>>()
                .join(" → ");
            let _ = writeln!(out, "  | {} : {sig}", v.name);
        }
        VariantKind::Struct(fs) => {
            let sig = fs
                .iter()
                .map(|f| format!("({} : {})", lean_ident(&f.name), lean_type(&f.ty)))
                .chain(std::iter::once(owner_app))
                .collect::<Vec<_>>()
                .join(" → ");
            let _ = writeln!(out, "  | {} : {sig}", v.name);
        }
    }
}

fn lean_type_params(tps: &[String]) -> String {
    if tps.is_empty() {
        String::new()
    } else {
        format!(" ({} : Type)", tps.join(" "))
    }
}

fn lean_fn_type_params(tps: &[String]) -> String {
    if tps.is_empty() {
        String::new()
    } else {
        let mut s = format!(" {{{} : Type}}", tps.join(" "));
        for tp in tps {
            let _ = write!(s, " [BEq {tp}] [KayoCanon {tp}] [KayoKeyOrd {tp}] [KayoCmp {tp}]");
        }
        s
    }
}

fn lean_canon_binders(tps: &[String]) -> String {
    if tps.is_empty() {
        String::new()
    } else {
        let mut s = format!(" {{{} : Type}}", tps.join(" "));
        for tp in tps {
            let _ = write!(s, " [KayoCanon {tp}]");
        }
        s
    }
}

fn lean_type_app(name: &str, tps: &[String]) -> String {
    if tps.is_empty() {
        name.to_owned()
    } else {
        format!("({name} {})", tps.join(" "))
    }
}

pub(super) fn lean_type(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Unit => "Unit".to_owned(),
        TypeExpr::Bool => "Bool".to_owned(),
        TypeExpr::U8 => "UInt8".to_owned(),
        TypeExpr::U16 => "UInt16".to_owned(),
        TypeExpr::U32 => "UInt32".to_owned(),
        TypeExpr::U64 => "UInt64".to_owned(),
        TypeExpr::I64 => "Int64".to_owned(),
        TypeExpr::Int => "Int".to_owned(),
        TypeExpr::U256 => "KayoU256".to_owned(),
        TypeExpr::F32 => "KayoF32".to_owned(),
        TypeExpr::F64 => "KayoF64".to_owned(),
        TypeExpr::Str => "String".to_owned(),
        TypeExpr::Bytes => "KayoBytes".to_owned(),
        TypeExpr::Option(t) => format!("(Option {})", lean_type(t)),
        TypeExpr::Result(t, e) => format!("(Except {} {})", lean_type(e), lean_type(t)),
        TypeExpr::List(t) => format!("(List {})", lean_type(t)),
        TypeExpr::Trace(m) => match m.as_ref() {
            TypeExpr::Named(mn, _) => format!("(List {mn}StepRec)"),
            other => format!("(List {})", lean_type(other)),
        },
        TypeExpr::Pool(m) => match m.as_ref() {
            TypeExpr::Named(mn, _) => format!("Pool__{mn}"),
            other => format!("(KayoMap UInt64 {})", lean_type(other)),
        },
        TypeExpr::Set(t) => format!("(KayoSet {})", lean_type(t)),
        TypeExpr::Map(k, v) => format!("(KayoMap {} {})", lean_type(k), lean_type(v)),
        TypeExpr::Tuple(a, b, ..) => format!("({} × {})", lean_type(a), lean_type(b)),
        TypeExpr::Named(n, args) => {
            if let Some(m) = n.strip_suffix("__Step") {
                return format!("{m}StepRec");
            }
            if args.is_empty() {
                n.clone()
            } else {
                let mapped: Vec<String> = args.iter().map(lean_type).collect();
                format!("({n} {})", mapped.join(" "))
            }
        }
    }
}

pub(super) fn lean_ident(raw: &str) -> String {
    match raw {
        "def" | "theorem" | "lemma" | "example" | "abbrev" | "opaque" | "match" | "with"
        | "where" | "let" | "in" | "if" | "then" | "else" | "end" | "structure" | "inductive"
        | "class" | "instance" | "by" | "fun" | "do" | "partial" | "sorry" | "axiom" | "unsafe"
        | "mutual" | "open" | "namespace" | "prefix" | "postfix" | "suffix" | "infix"
        | "infixl" | "infixr" | "from" | "to" | "at" | "have" | "show" | "suffices" | "calc"
        | "return" | "for" | "try" | "catch" | "finally" | "unless" | "repeat" | "while"
        | "break" | "continue" | "import" | "export" | "section" | "variable" | "universe"
        | "deriving" | "macro" | "macro_rules" | "syntax" | "notation" | "set_option"
        | "private" | "protected" | "noncomputable" | "local" | "scoped" | "meta" | "attribute"
        | "mut" | "nomatch" | "nofun" | "rec" | "cond" | "elab" | "elab_rules" | "simproc"
        | "unif_hint" => {
            format!("«{raw}»")
        }
        _ => raw.to_owned(),
    }
}
