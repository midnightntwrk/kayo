#![forbid(unsafe_code)]
//! `LeanLayer` (`A4`): emits deterministic, `set_option autoImplicit false`, zero-`sorry`,
//! zero-`axiom`, zero-`unsafe` Lean 4 modules (`Spec.lean` + `lakefile.lean`) that both
//! constructively type-check (lenses, exact codec roundtrip theorems, machine `step_sound` proofs,
//! `law` propositions) AND execute to exact canonical parity under `lean --run`.

pub mod audit;
pub mod certify;
pub mod meta;
pub mod obligations;
pub mod stmt_digest;
pub mod trace_val;
pub mod v2;
pub use certify::certify;
pub use meta::{MetaConfig, MetaKind, MetaModule, MetaVerdict, emit_meta, emit_meta_module};
pub use stmt_digest::{
    ExportDigests, ExportIndex, claim_digest, compute_claim_digests, compute_export_digests,
};
pub use trace_val::{
    TraceValidationReport, assert_false_law_unprovable_in_lean, emit_trace_validation_module,
    validate_core_eval_trace_in_lean,
};
mod data;
mod direct;
mod expr;
mod functions;
mod grammar;
mod layout;
mod machine;
mod mapping;
mod names;
pub(crate) mod prelude;
pub(crate) mod project;
mod reserved;
mod support;
mod wf;

#[cfg(test)]
mod const_generic_tests;
#[cfg(test)]
mod wf_tests;
pub use layout::{LeanLayout, SpecRoot};
pub use project::{GeneratedLibrary, TOOLCHAIN};
pub use support::{ConstGenericUse, LeanClosingPolicy, LeanProfile, LeanUnsupported};

use crate::lang::ast::ConstNatExpr;
use crate::lang::backend::lean::expr::{LeanEmitCtx, LeanMonad};
use crate::lang::backend::lean::machine::emit_lean_machine;
use crate::lang::backend::{Backend, BackendOutput, EmittedFile};
use crate::lang::core_ir::DeclNamespace as Ns;
use crate::lang::core_ir::{CoreConst, CoreGenericParam, CoreMachine, CoreProgram};
use crate::lang::core_ir::{
    EnumDecl, FnDecl, FnOrigin, LawBody, LawDecl, QueryDecl, StructDecl, TypeExpr, VariantDecl,
    VariantKind,
};

pub(super) fn is_synthesized_tool_fn(f: &FnDecl) -> bool {
    f.origin == FnOrigin::Synthesized && f.name.starts_with("__tool__")
}
use crate::lang::instantiate::InstantiationSpec;
use crate::lang::span::LangError;
use crate::lang::typed_ir::{machine_repr_name, pool_repr_name};
use functions::{TypeCtx, emit_lean_fns_topo};
use project::Project;
use support::{LeanSupport, check_lean_support};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// `LeanLayer` Lean 4 code generator.
pub struct LeanBackend;

impl Backend for LeanBackend {
    fn emit(&self, core: &CoreProgram) -> Result<BackendOutput, LangError> {
        let support =
            check_lean_support(core, LeanProfile::Exec).map_err(LeanUnsupported::into_error)?;
        emit_lean_package(core, core, LeanClosingPolicy::Open, &support)
    }
}

impl LeanBackend {
    /// Emit a Lean package for `compile_spec`.
    ///
    /// The source program is lowered as written. When it uses a const parameter where Lean needs
    /// a closed declaration, its [`LeanClosingPolicy::Executable`] program is lowered instead.
    /// The manifest identifies the source program and records the policy.
    pub(crate) fn emit_compiled(core: &CoreProgram) -> Result<BackendOutput, LangError> {
        match check_lean_support(core, LeanProfile::Exec) {
            Ok(support) => emit_lean_package(core, core, LeanClosingPolicy::Open, &support),
            Err(
                LeanUnsupported::ConstGenericFuelFn { .. }
                | LeanUnsupported::ConstGenericMachine { .. },
            ) => {
                let policy = LeanClosingPolicy::Executable;
                let closed = policy.close(core)?;
                let support = check_lean_support(&closed, LeanProfile::Exec)
                    .map_err(LeanUnsupported::into_error)?;
                emit_lean_package(core, &closed, policy, &support)
            }
            Err(e) => Err(e.into_error()),
        }
    }
}

/// The package of `source`, whose `Spec.lean` lowers `emitted`, the program of `source` under
/// `policy`.
fn emit_lean_package(
    source: &CoreProgram,
    emitted: &CoreProgram,
    policy: LeanClosingPolicy,
    support: &LeanSupport,
) -> Result<BackendOutput, LangError> {
    let (spec_lean, _) = supported_source(emitted, support)?;
    let lakefile = "import Lake\nopen Lake DSL\n\npackage «kayo-spec» where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n\nlean_lib «Spec»\n".to_owned();
    let manifest = emit_lean_manifest_json(source, emitted, policy)?;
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

fn emit_lean_manifest_json(
    core: &CoreProgram,
    emitted: &CoreProgram,
    policy: LeanClosingPolicy,
) -> Result<String, LangError> {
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
        "closing_policy": policy.name(),
        "semantic_digest": core.semantic_digest,
        "emitted_semantic_digest": emitted.semantic_digest,
        "def_digests": def_digests,
    }))
    .map_err(|e| LangError::Backend {
        backend: "lean",
        detail: e.to_string(),
    })
}

/// The comparison sharder recognizes this block in legacy standalone sources.
/// New sources include it once in the shared prelude.
pub(crate) const RULE_MONAD: &str = extract_rule_monad(include_str!(
    "../../../../../../lean/kayo-prelude/KayoPrelude/Rule.lean"
));

/// Extracts the first `namespace KayoSpec` block from `Rule.lean`.
///
/// Accepts both LF and CRLF line endings so compilation succeeds even on Windows checkouts
/// where `core.autocrlf` rewrites `Rule.lean` before `include_str!`.
const fn extract_rule_monad(module: &str) -> &str {
    const OPEN_LF: &str = "\nnamespace KayoSpec\n\n";
    const CLOSE_LF: &str = "\nend KayoSpec\n";
    const OPEN_CRLF: &str = "\r\nnamespace KayoSpec\r\n\r\n";
    const CLOSE_CRLF: &str = "\r\nend KayoSpec\r\n";

    let (start, open_len, close) = match find(module, OPEN_LF) {
        Some(at) => (at, OPEN_LF.len(), CLOSE_LF),
        None => match find(module, OPEN_CRLF) {
            Some(at) => (at, OPEN_CRLF.len(), CLOSE_CRLF),
            None => panic!("marker is missing"),
        },
    };
    let (_, body) = module.split_at(start + open_len);
    let Some(end) = find(body, close) else {
        panic!("marker is missing");
    };
    body.split_at(end).0
}

/// Offset of the first `needle` in `text`, or `None` when absent.
const fn find(text: &str, needle: &str) -> Option<usize> {
    let (text, needle) = (text.as_bytes(), needle.as_bytes());
    if needle.len() > text.len() {
        return None;
    }
    let mut at = 0;
    while at + needle.len() <= text.len() {
        let mut i = 0;
        while i < needle.len() && text[at + i] == needle[i] {
            i += 1;
        }
        if i == needle.len() {
            return Some(at);
        }
        at += 1;
    }
    None
}

fn emit_lean_spec_world1(
    out: &mut String,
    core: &CoreProgram,
    support: &LeanSupport,
) -> Result<(), LangError> {
    prelude::standalone(out);
    out.replace_range(..prelude::OPTIONS.len(), project::options());
    let mut project = Project::default();
    emit_world(&mut project, core, support)?;
    out.push_str(&project.shared);
    Ok(())
}

fn emit_world(
    project: &mut Project<'_>,
    core: &CoreProgram,
    support: &LeanSupport,
) -> Result<(), LangError> {
    let LeanSupport { planned: types, order, .. } = support;
    let deferred = emit_data_decls_topo(project, core);
    project.flush_shared_types();
    let shared_machine_types =
        !project.is_modular() || shared_needs_machine_types(core, !deferred.is_empty());
    emit_lean_tape_groups(&mut project.shared, core);
    for m in topo_sort_machines(&core.machines) {
        let out = if shared_machine_types {
            &mut project.shared
        } else {
            project.source(Ns::Machine, &m.name)
        };
        machine::emit_machine_types(
            out,
            core,
            m,
            m.state_enum(&core.machines),
            &core.tape_groups,
        );
    }
    if !deferred.is_empty() {
        let items = data_items(core);
        for (scc, recursive) in deferred {
            data::emit(&mut project.shared, core, &scc, &items, recursive);
        }
    }
    emit_lean_hooks(&mut project.shared, core);
    if !core.consts.is_empty() {
        crate::lang::core_eval::check_constants(core).map_err(|e| project::backend_error(&e))?;
    }
    let deferred_consts = deferred_lean_consts(core);
    emit_lean_consts_filtered(project, core, types, &deferred_consts);
    crate::lang::backend::check_tier_a_explicit_grammars(core, "lean", "LeanBackend")?;
    crate::lang::backend::check_backend_call_targets(core, "lean", false)?;
    for g in &core.grammars {
        let mut grammar = String::new();
        grammar::try_emit_lean_grammar(&mut grammar, core, g).map_err(|detail| {
            LangError::Backend {
                backend: "lean",
                detail,
            }
        })?;
        emit_grammar_sections(project.source(Ns::Grammar, &g.name), &grammar);
        project.record(&names::declared(&grammar), Ns::Grammar, &g.name, names::GRAMMAR);
    }
    emit_lean_fns_topo(project, core, types, &deferred_consts)?;
    for m in &core.mappings {
        let out = project.source(Ns::Mapping, &m.name);
        let start = out.len();
        mapping::emit(out, types, m);
        let text = names::declared(&out[start..]);
        project.record(&text, Ns::Mapping, &m.name, names::MAPPING);
    }
    for m in topo_sort_machines(&core.machines) {
        emit_lean_machine(project.source(Ns::Machine, &m.name), core, types, m);
    }
    let queries: BTreeMap<_, _> = core.queries.iter().map(|q| (q.name.as_str(), q)).collect();
    let laws: BTreeMap<_, _> = core.laws.iter().map(|l| (l.name.as_str(), l)).collect();
    for name in order {
        let name = name.as_str();
        if let Some(q) = queries.get(name) {
            emit_lean_query(project.source(Ns::Query, name), core, types, q);
        } else {
            let out = project.source(Ns::Law, name);
            let start = out.len();
            emit_lean_law(out, core, types, laws[name])?;
            let text = names::declared(&out[start..]);
            project.record(&text, Ns::Law, name, names::LAW);
        }
    }
    Ok(())
}

// Each LR lambda has its own elaboration constraints. Bound the pending
// metavariables per array literal while preserving the production indices.
fn emit_grammar_sections(out: &mut String, grammar: &str) {
    const ARRAY: &str = " : Array (List Value → Option Value) := ";
    let header = format!("def reductions{ARRAY}#[\n  ");
    let Some((before, rules, after)) = grammar.split_once(&header).and_then(|(before, tail)| {
        tail.split_once("\n]\n")
            .map(|(rules, after)| (before, rules, after))
    }) else {
        out.push_str(grammar);
        return;
    };
    let rules = rules.split(",\n  ").collect::<Vec<_>>();
    if rules.len() <= 32 {
        out.push_str(grammar);
        return;
    }
    out.push_str(before);
    let mut arrays = Vec::new();
    for (i, chunk) in rules.chunks(32).enumerate() {
        let name = format!("reductions{i}");
        let _ = writeln!(out, "def {name}{ARRAY}#[\n  {}\n]", chunk.join(",\n  "));
        arrays.push(name);
    }
    let _ = writeln!(out, "def reductions{ARRAY}{}", arrays.join(" ++ "));
    out.push_str(after);
}

#[cfg(test)]
fn emit_lean_spec(core: &CoreProgram) -> Result<String, LangError> {
    single_source(core).map(|(source, _)| source)
}

/// `Spec.lean` for the first test of `core`, and the length of its World-1 prefix.
pub(crate) fn single_source(core: &CoreProgram) -> Result<(String, usize), LangError> {
    let support =
        check_lean_support(core, LeanProfile::Exec).map_err(LeanUnsupported::into_error)?;
    supported_source(core, &support)
}

fn supported_source(
    core: &CoreProgram,
    support: &LeanSupport,
) -> Result<(String, usize), LangError> {
    let mut out = String::with_capacity(16_384);
    emit_lean_spec_world1(&mut out, core, support)?;
    let boundary = out.len();
    // 11. World-2 isolated test entrypoint (`core.tests.first()` only!)
    emit_lean_test_main(&mut out, core, &support.types);
    out.push_str("end KayoSpec\n");
    Ok((out, boundary))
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

/// The closed program that Lean v1 executes.
///
/// # Errors
/// Returns the [`LangError`] of [`CoreProgram::executable`].
pub(crate) fn lean_exec_program(core: &CoreProgram) -> Result<Cow<'_, CoreProgram>, LangError> {
    LeanClosingPolicy::Executable.close(core)
}

pub(crate) fn batch_source(
    core: &CoreProgram,
    tests: &[&crate::lang::core_ir::TestDecl],
) -> Result<(String, usize), LangError> {
    let with_tests;
    let closed;
    let (core, batch_tests): (&CoreProgram, Vec<&crate::lang::core_ir::TestDecl>) =
        if lean_exec_program(core).is_ok_and(|closed| std::ptr::eq(closed.as_ref(), core)) {
            (core, tests.to_vec())
        } else {
            with_tests = core.with_tests(tests.iter().copied().cloned().collect())?;
            closed = lean_exec_program(&with_tests)?;
            (&closed, closed.tests.iter().collect())
        };
    let support =
        check_lean_support(core, LeanProfile::Exec).map_err(LeanUnsupported::into_error)?;
    let types = &support.types;
    let mut out = String::with_capacity(16_384);
    emit_lean_spec_world1(&mut out, core, &support)?;
    let boundary = out.len();
    for (idx, test) in batch_tests.iter().enumerate() {
        let mut ectx = LeanEmitCtx::new(core, types, LeanMonad::Res);
        let hooks_e = ectx.emit_hooks_override(&test.hook_binds);
        let body_e = ectx.emit_expr(&test.body, None);
        let _ = writeln!(
            out,
            "def __kayo_vec_{idx} : String :=\n  let res : Outcome _ := do\n    let __kayo_hooks := __KayoHooks.empty\n    let __kayo_hooks ← {hooks_e}\n    {body_e}\n  kayoFormatOutcome res\n"
        );
    }
    emit_batch_main(&mut out, batch_tests.len());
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

// One `do` block over a large batch exceeds the elaborator's heartbeat limit per declaration.
fn emit_batch_main(out: &mut String, tests: usize) {
    const CHUNK: usize = 64;
    out.push_str(
        "def __kayo_print_vec (idx : Nat) (res : String) : IO Unit := do\n  IO.println s!\"@@@KAYO_VEC {idx} {res.utf8ByteSize}\"\n  IO.println res\n",
    );
    let chunks = tests.div_ceil(CHUNK);
    for chunk in 0..chunks {
        let _ = writeln!(out, "def __kayo_print_chunk_{chunk} : IO Unit := do");
        for idx in chunk * CHUNK..tests.min((chunk + 1) * CHUNK) {
            let _ = writeln!(out, "  __kayo_print_vec {idx} __kayo_vec_{idx}");
        }
    }
    out.push_str("end KayoSpec\n\ndef main : IO Unit := do\n");
    for chunk in 0..chunks {
        let _ = writeln!(out, "  KayoSpec.__kayo_print_chunk_{chunk}");
    }
    if chunks == 0 {
        out.push_str("  pure ()\n");
    }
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
    for h in core.hooks.iter().filter(|h| h.generic_params.is_empty()) {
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
    let shared_needs_machines = items
        .keys()
        .any(|name| deps[name].iter().any(|dep| late.contains(dep)))
        || shared_pinned.iter().any(|name| late.contains(name.as_str()));
    if shared_needs_machines {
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

fn shared_needs_machine_types(core: &CoreProgram, deferred_non_empty: bool) -> bool {
    if deferred_non_empty {
        return true;
    }
    let machines: BTreeSet<&str> = core.machines.iter().map(|m| m.name.as_str()).collect();
    if machines.is_empty() {
        return false;
    }
    let mut refs = BTreeSet::new();
    for tapes in core.tape_groups.values() {
        for t in tapes {
            collect_named_types(&t.ty, &mut refs);
        }
    }
    for h in core.hooks.iter().filter(|h| h.generic_params.is_empty()) {
        for f in &h.fns {
            collect_fn_sig_named_types(&f.params, &f.ret_ty, &mut refs);
        }
    }
    for c in &core.consts {
        collect_named_types(&c.ty, &mut refs);
    }
    refs.iter().any(|n| machines.contains(n.as_str()))
}

pub(super) fn needs_builtin_span(core: &CoreProgram) -> bool {
    !core.structs.iter().any(|s| s.name == "Span")
        && !core.enums.iter().any(|e| e.name == "Span")
        && !core.machines.iter().any(|m| m.name == "Span")
        && core_references_span(core)
}

fn emit_builtin_span_if_used(project: &mut Project<'_>, core: &CoreProgram) {
    if !needs_builtin_span(core) {
        return;
    }
    let field = |name: &str| crate::lang::core_ir::FieldDecl {
        name: name.to_owned(),
        ty: TypeExpr::U64,
    };
    let span_decl = StructDecl {
        name: "Span".to_owned(),
        linearity: crate::lang::ast::Linearity::Copyable,
        generic_params: Vec::new(),
        type_refs: std::collections::BTreeSet::new(),
        fields: vec![field("start"), field("end"), field("line"), field("col")],
    };
    let span_items = BTreeMap::from([("Span", DataItem::Struct(&span_decl))]);
    let parts = project.type_targets(None);
    data::emit_decls(&mut parts.decls, core, &["Span"], &span_items);
    data::emit_traversal(
        &mut parts.cmp,
        core,
        &["Span"],
        &span_items,
        false,
        data::TraversalKind::Cmp,
    );
    data::emit_traversal(
        &mut parts.canon,
        core,
        &["Span"],
        &span_items,
        false,
        data::TraversalKind::Canon,
    );
}

fn core_ty_has_span(ty: &crate::lang::core_ir::CoreTy) -> bool {
    use crate::lang::core_ir::CoreTy;
    match ty {
        CoreTy::Struct(n, args) | CoreTy::Enum(n, args) => {
            n == "Span" || args.iter().any(core_ty_has_span)
        }
        CoreTy::Option(t) | CoreTy::List(t) | CoreTy::Set(t) => core_ty_has_span(t),
        CoreTy::Result(a, b) | CoreTy::Map(a, b) | CoreTy::Pair(a, b) => {
            core_ty_has_span(a) || core_ty_has_span(b)
        }
        _ => false,
    }
}

fn collect_variant_named_types(kind: &VariantKind, names: &mut BTreeSet<String>) {
    match kind {
        VariantKind::Unit => {}
        VariantKind::Tuple(ts) => {
            for t in ts {
                collect_named_types(t, names);
            }
        }
        VariantKind::Struct(fs) => {
            for f in fs {
                collect_named_types(&f.ty, names);
            }
        }
    }
}

fn collect_fn_sig_named_types(
    params: &[crate::lang::core_ir::Param],
    ret_ty: &TypeExpr,
    names: &mut BTreeSet<String>,
) {
    for p in params {
        collect_named_types(&p.ty, names);
    }
    collect_named_types(ret_ty, names);
}

fn collect_machine_named_types(
    m: &crate::lang::core_ir::CoreMachine,
    names: &mut BTreeSet<String>,
) {
    if let Some(em) = &m.emits {
        collect_named_types(em, names);
    }
    for t in &m.tapes {
        collect_named_types(&t.ty, names);
    }
    for st in &m.states {
        collect_variant_named_types(&st.kind, names);
    }
    for r in &m.rules {
        if let Some((_, ty)) = &r.input {
            collect_named_types(ty, names);
        }
        for (_, ty) in &r.extra_inputs {
            collect_named_types(ty, names);
        }
        if let Some(ty) = &r.ret_ty {
            collect_named_types(ty, names);
        }
    }
}

fn core_references_span(core: &CoreProgram) -> bool {
    let mut names = BTreeSet::new();
    for s in &core.structs {
        for f in &s.fields {
            collect_named_types(&f.ty, &mut names);
        }
    }
    for e in &core.enums {
        for v in &e.variants {
            collect_variant_named_types(&v.kind, &mut names);
        }
    }
    for f in core.fns.iter().filter(|f| !is_synthesized_tool_fn(f)) {
        collect_fn_sig_named_types(&f.params, &f.ret_ty, &mut names);
    }
    for c in &core.consts {
        collect_named_types(&c.ty, &mut names);
    }
    for tapes in core.tape_groups.values() {
        for t in tapes {
            collect_named_types(&t.ty, &mut names);
        }
    }
    for h in core.hooks.iter().filter(|h| h.generic_params.is_empty()) {
        for f in &h.fns {
            collect_fn_sig_named_types(&f.params, &f.ret_ty, &mut names);
        }
    }
    for a in &core.abis {
        for f in &a.fns {
            collect_fn_sig_named_types(&f.params, &f.ret_ty, &mut names);
        }
        for r in &a.rules {
            for p in &r.params {
                collect_named_types(&p.ty, &mut names);
            }
            if let Some(ty) = &r.ret_ty {
                collect_named_types(ty, &mut names);
            }
        }
    }
    for m in &core.machines {
        collect_machine_named_types(m, &mut names);
    }
    for q in &core.queries {
        collect_fn_sig_named_types(&q.params, &q.ret_ty, &mut names);
    }
    for r in &core.relations {
        for p in &r.params {
            collect_named_types(&p.ty, &mut names);
        }
    }
    for law in core
        .laws
        .iter()
        .chain(core.law_groups.iter().flat_map(|g| g.laws.iter()))
    {
        if let crate::lang::core_ir::LawBody::ForallVal { params, .. } = &law.body {
            for p in params {
                collect_named_types(&p.ty, &mut names);
            }
        }
    }
    if names.contains("Span") {
        return true;
    }
    let mut found = false;
    core.for_each_expr(|e| {
        if !found && core_ty_has_span(e.ty()) {
            found = true;
        }
    });
    found
}

/// The data types of `core` that refer to a machine, directly or through another data type.
fn machine_data_types(core: &CoreProgram) -> Vec<&str> {
    let mut late: BTreeSet<_> = core.machines.iter().map(|m| m.name.as_str()).collect();
    let deps = build_data_dep_graph(&data_items(core), &late);
    let mut out = Vec::new();
    loop {
        let next: Vec<&str> = deps
            .iter()
            .filter(|(name, edges)| !late.contains(*name) && edges.iter().any(|e| late.contains(e)))
            .map(|(&name, _)| name)
            .collect();
        if next.is_empty() {
            return out;
        }
        late.extend(next.iter().copied());
        out.extend(next);
    }
}

/// Emit the types `scc` and their instances into the module `owner`, or into the shared types.
fn emit_owned_data(
    project: &mut Project<'_>,
    core: &CoreProgram,
    owner: Option<&str>,
    scc: &[&str],
    items: &BTreeMap<&str, DataItem<'_>>,
    recursive: bool,
) {
    let parts = project.type_targets(owner);
    let starts = [parts.decls.len(), parts.cmp.len(), parts.canon.len()];
    data::emit_decls(&mut parts.decls, core, scc, items);
    data::emit_traversal(&mut parts.cmp, core, scc, items, recursive, data::TraversalKind::Cmp);
    data::emit_traversal(&mut parts.canon, core, scc, items, recursive, data::TraversalKind::Canon);
    let texts = [&parts.decls, &parts.cmp, &parts.canon];
    let texts = std::array::from_fn::<_, 3, _>(|i| names::declared(&texts[i][starts[i]..]));
    for text in &texts {
        for name in scc {
            project.record(text, Ns::Type, name, names::TYPE);
        }
    }
}

fn emit_data_decls_topo<'a>(
    project: &mut Project<'_>,
    core: &'a CoreProgram,
) -> Vec<(Vec<&'a str>, bool)> {
    let mut deferred = Vec::new();
    let mut late: BTreeSet<_> = core.machines.iter().map(|m| m.name.as_str()).collect();
    let items = data_items(core);
    emit_builtin_span_if_used(project, core);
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
            let imported = project.imported_owner(Ns::Type, scc[0]).map(str::to_owned);
            let pinned = scc.iter().any(|name| shared_pinned.contains(*name));
            if pinned {
                project.import_shared(imported.clone());
            }
            let owner = if imported.is_some() {
                core.decl_modules.get(Ns::Type, scc[0]).map(String::as_str)
            } else if project.is_modular() && !pinned {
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
            emit_owned_data(project, core, owner, &scc, &items, recursive);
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
        TypeExpr::Option(t)
        | TypeExpr::List(t)
        | TypeExpr::Set(t)
        | TypeExpr::Trace(t)
        | TypeExpr::Pool(t)
        | TypeExpr::MachineStates(t, _) => {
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
        TypeExpr::Named(n, args) if core.machines.iter().any(|m| m.name == *n) => {
            machine_repr_name(&InstantiationSpec::machine(n, args.clone()).mangled_name())
        }
        TypeExpr::Map(k, v) => format!(
            "(KayoMap {} {})",
            lean_tape_group_type(k, core),
            lean_tape_group_type(v, core)
        ),
        TypeExpr::MachineStates(t, _) => lean_tape_group_type(t, core),
        TypeExpr::Option(t) => format!("(Option {})", lean_tape_group_type(t, core)),
        TypeExpr::List(t) => format!("(List {})", lean_tape_group_type(t, core)),
        TypeExpr::Tuple(a, b, ..) => format!(
            "({} × {})",
            lean_tape_group_type(a, core),
            lean_tape_group_type(b, core)
        ),
        other => lean_type(core, other),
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
    let plain_hooks: Vec<_> = core
        .hooks
        .iter()
        .filter(|h| h.generic_params.is_empty())
        .collect();
    for h in &plain_hooks {
        let _ = writeln!(out, "structure {}Hooks where", h.name);
        for f in &h.fns {
            let sig = f
                .params
                .iter()
                .map(|p| lean_type(core, &p.ty))
                .chain(std::iter::once(lean_type(core, &f.ret_ty)))
                .collect::<Vec<_>>()
                .join(" → ");
            let _ = writeln!(out, "  {} : {sig}", lean_ident(&f.name));
        }
        out.push('\n');
    }

    out.push_str("structure __KayoHooks where\n");
    if plain_hooks.is_empty() {
        out.push_str("  __dummy : Unit := ()\n");
    } else {
        for h in &plain_hooks {
            for f in &h.fns {
                let key_ty = lean_hook_key_type(core, &f.params);
                let ret_ty = lean_type(core, &f.ret_ty);
                let field = hook_field(&h.name, &f.name);
                let _ = writeln!(out, "  {field} : List ({key_ty} × {ret_ty}) := []");
            }
        }
    }
    out.push_str("  deriving Repr\n\n");
    out.push_str("def __KayoHooks.empty : __KayoHooks := {}\n\n");

    for h in &plain_hooks {
        for f in &h.fns {
            let ret_ty = lean_type(core, &f.ret_ty);
            let field = hook_field(&h.name, &f.name);
            let param_binders: Vec<String> = f
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| format!("(a{i} : {})", lean_type(core, &p.ty)))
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

/// Field of `__KayoHooks` with the results of the operation `op` of `effect`.
fn hook_field(effect: &str, op: &str) -> String {
    format!("{}_{op}", effect.to_ascii_lowercase())
}

fn lean_hook_key_type(core: &CoreProgram, params: &[crate::lang::core_ir::Param]) -> String {
    match params {
        [] => "Unit".to_owned(),
        [p] => lean_type(core, &p.ty),
        ps => {
            let mut acc = lean_type(core, &ps[ps.len() - 1].ty);
            for p in ps[..ps.len() - 1].iter().rev() {
                acc = format!("({} × {acc})", lean_type(core, &p.ty));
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

fn expr_calls_non_builtin(e: &crate::lang::core_ir::Expr) -> bool {
    if let crate::lang::core_ir::Expr::Call { target, .. } = e
        && !matches!(target, crate::lang::core_ir::CalleeTarget::Builtin(_))
    {
        return true;
    }
    let mut found = false;
    crate::lang::core_ir::for_each_child(e, &mut |child| {
        if !found && expr_calls_non_builtin(child) {
            found = true;
        }
    });
    found
}

/// Names of `const` items whose initializers transitively call a user `fn`, `grammar`,
/// or other non-builtin declaration and therefore must be emitted after the declarations
/// they invoke (interleaved topologically with functions) rather than in the early shared
/// preamble.
fn deferred_lean_consts(core: &CoreProgram) -> BTreeSet<&str> {
    let mut deferred: BTreeSet<&str> = core
        .consts
        .iter()
        .filter(|c| expr_calls_non_builtin(&c.value))
        .map(|c| c.name.as_str())
        .collect();
    if deferred.is_empty() {
        return deferred;
    }
    loop {
        let mut changed = false;
        for c in &core.consts {
            if deferred.contains(c.name.as_str()) {
                continue;
            }
            let mut refs = BTreeSet::new();
            collect_expr_consts(&c.value, &mut refs);
            if refs.iter().any(|r| deferred.contains(r.as_str())) {
                deferred.insert(c.name.as_str());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    deferred
}

enum TopoValueItem<'a> {
    FnGroup(usize),
    Const(&'a CoreConst),
}

struct TopoValueCtx<'a> {
    groups: &'a [Vec<String>],
    fn_by_name: BTreeMap<&'a str, &'a FnDecl>,
    fn_to_group: BTreeMap<&'a str, usize>,
    const_by_name: BTreeMap<&'a str, &'a CoreConst>,
    visited_groups: Vec<bool>,
    visited_consts: BTreeSet<&'a str>,
    ordered: Vec<TopoValueItem<'a>>,
}

impl<'a> TopoValueCtx<'a> {
    fn visit_group(&mut self, idx: usize) {
        if self.visited_groups[idx] {
            return;
        }
        self.visited_groups[idx] = true;
        let mut dep_groups = Vec::new();
        let mut dep_consts = Vec::new();
        for fn_name in &self.groups[idx] {
            if let Some(&f) = self.fn_by_name.get(fn_name.as_str()) {
                let mut calls = BTreeSet::new();
                let mut vars = BTreeSet::new();
                for e in f
                    .requires
                    .iter()
                    .chain(&f.decreases)
                    .chain(std::iter::once(&f.body))
                {
                    collect_expr_callees(e, &mut calls);
                    collect_expr_consts(e, &mut vars);
                }
                for callee in calls {
                    if let Some(&j) = self.fn_to_group.get(callee.as_str())
                        && j != idx
                    {
                        dep_groups.push(j);
                    }
                }
                for var in vars {
                    if let Some((&cname, _)) = self.const_by_name.get_key_value(var.as_str()) {
                        dep_consts.push(cname);
                    }
                }
            }
        }
        for j in dep_groups {
            self.visit_group(j);
        }
        for cname in dep_consts {
            self.visit_const(cname);
        }
        self.ordered.push(TopoValueItem::FnGroup(idx));
    }

    fn visit_const(&mut self, cname: &'a str) {
        if !self.visited_consts.insert(cname) {
            return;
        }
        let Some(&c) = self.const_by_name.get(cname) else {
            return;
        };
        let mut calls = BTreeSet::new();
        let mut vars = BTreeSet::new();
        collect_expr_callees(&c.value, &mut calls);
        collect_expr_consts(&c.value, &mut vars);
        let dep_groups: Vec<usize> = calls
            .iter()
            .filter_map(|callee| self.fn_to_group.get(callee.as_str()).copied())
            .collect();
        let dep_consts: Vec<&'a str> = vars
            .iter()
            .filter(|v| v.as_str() != cname)
            .filter_map(|v| {
                self.const_by_name
                    .get_key_value(v.as_str())
                    .map(|(&k, _)| k)
            })
            .collect();
        for j in dep_groups {
            self.visit_group(j);
        }
        for dep in dep_consts {
            self.visit_const(dep);
        }
        self.ordered.push(TopoValueItem::Const(c));
    }
}

fn order_fns_and_deferred_consts<'a>(
    core: &'a CoreProgram,
    groups: &'a [Vec<String>],
    deferred: &BTreeSet<&str>,
) -> Vec<TopoValueItem<'a>> {
    let mut ctx = TopoValueCtx {
        groups,
        fn_by_name: core
            .fns
            .iter()
            .filter(|f| !is_synthesized_tool_fn(f))
            .map(|f| (f.name.as_str(), f))
            .collect(),
        fn_to_group: groups
            .iter()
            .enumerate()
            .flat_map(|(i, g)| g.iter().map(move |n| (n.as_str(), i)))
            .collect(),
        const_by_name: core
            .consts
            .iter()
            .filter(|c| deferred.contains(c.name.as_str()))
            .map(|c| (c.name.as_str(), c))
            .collect(),
        visited_groups: vec![false; groups.len()],
        visited_consts: BTreeSet::new(),
        ordered: Vec::with_capacity(groups.len() + deferred.len()),
    };
    for i in 0..groups.len() {
        ctx.visit_group(i);
    }
    for c in &core.consts {
        if deferred.contains(c.name.as_str()) {
            ctx.visit_const(c.name.as_str());
        }
    }
    ctx.ordered
}

fn emit_lean_const(
    out: &mut String,
    core: &CoreProgram,
    types: &TypeCtx,
    c: &CoreConst,
    type_used: &BTreeSet<&str>,
) {
    let mut ectx = LeanEmitCtx::new(core, types, LeanMonad::Res);
    let ty_s = lean_type(core, &c.ty);
    let rhs = ectx.emit_expr(&c.value, Some(&c.ty));
    let _ = writeln!(
        out,
        "def {} : {ty_s} :=\n  let __kayo_hooks := __KayoHooks.empty\n  match ({rhs} : KayoRes {ty_s}) with\n  | .ok v => v\n  | .refused _ => default\n",
        lean_ident(&c.name)
    );
    if let Some(k) = c.nat_value.filter(|_| type_used.contains(c.name.as_str())) {
        let _ = writeln!(
            out,
            "theorem __kayo_const_{}_eq : {} = ({k} : {ty_s}) := by first | decide +kernel | rfl\n",
            c.name,
            lean_ident(&c.name)
        );
    }
}

/// Modules that the module `id` imports, directly or through other modules.
fn imported_modules(core: &CoreProgram, id: &str) -> BTreeSet<String> {
    let mut reached = BTreeSet::new();
    let mut pending = vec![id];
    while let Some(id) = pending.pop() {
        for module in core.modules.iter().filter(|m| m.id == id) {
            for dep in &module.imports {
                if reached.insert(dep.clone()) {
                    pending.push(dep);
                }
            }
        }
    }
    reached
}

fn emit_lean_consts_filtered(
    project: &mut Project<'_>,
    core: &CoreProgram,
    types: &TypeCtx,
    exclude: &BTreeSet<&str>,
) {
    let mut sorted: Vec<&CoreConst> = Vec::with_capacity(core.consts.len());
    let mut visited = BTreeSet::new();
    let by_name: BTreeMap<&str, &CoreConst> = core
        .consts
        .iter()
        .filter(|c| !exclude.contains(c.name.as_str()))
        .map(|c| (c.name.as_str(), c))
        .collect();
    for c in &core.consts {
        if !exclude.contains(c.name.as_str()) {
            visit_const_topo(c.name.as_str(), &by_name, &mut visited, &mut sorted);
        }
    }
    let type_used = core.type_index_consts();
    for c in sorted {
        if project.imported_owner(Ns::Constant, &c.name).is_none()
            && let Some(owner) = core.decl_modules.get(Ns::Constant, &c.name)
        {
            // The initializer can refer to every module that the module of the constant imports.
            project.import_shared(imported_modules(core, owner));
        }
        let out = project.shared_or_imported(Ns::Constant, &c.name);
        let start = out.len();
        emit_lean_const(out, core, types, c, &type_used);
        let text = names::declared(&out[start..]);
        project.record(&text, Ns::Constant, &c.name, names::CONSTANT);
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
        collect_expr_consts(&c.value, &mut refs);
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

fn expr_contains_try(e: &crate::lang::core_ir::Expr) -> bool {
    if matches!(e, crate::lang::core_ir::Expr::Try(..)) {
        return true;
    }
    let mut found = false;
    crate::lang::core_ir::for_each_child(e, &mut |child| {
        if !found && expr_contains_try(child) {
            found = true;
        }
    });
    found
}

fn wrap_query_body(core: &CoreProgram, monad: LeanMonad, ret_ty: &TypeExpr, body: String) -> String {
    let ty = lean_type(core, ret_ty);
    match monad {
        LeanMonad::Res => body,
        LeanMonad::Opt => format!(
            "match ({body} : KayoRule {ty}) with | .ok v => .ok v | .propNone => .ok Option.none | .refused c => .refused c | .timeout => .timeout"
        ),
        LeanMonad::Err => {
            let err = if let TypeExpr::Result(_, e) = ret_ty {
                lean_type(core, e)
            } else {
                "Unit".to_owned()
            };
            format!(
                "(KayoBody.finish ({body} : KayoBody Unit Unit {err} {ty}) Except.error).run (fun _ => .timeout)"
            )
        }
    }
}

fn emit_lean_query(out: &mut String, core: &CoreProgram, types: &TypeCtx, q: &QueryDecl) {
    let monad = if expr_contains_try(&q.body) {
        match &q.ret_ty {
            TypeExpr::Option(_) => LeanMonad::Opt,
            TypeExpr::Result(..) => LeanMonad::Err,
            _ => LeanMonad::Res,
        }
    } else {
        LeanMonad::Res
    };
    let mut ectx = LeanEmitCtx::new(core, types, monad);
    let mut params = vec!["(__kayo_hooks : __KayoHooks)".to_owned()];
    for p in &q.params {
        ectx.locals.insert(p.name.clone(), p.ty.clone());
        params.push(format!("({} : {})", lean_ident(&p.name), lean_type(core, &p.ty)));
    }
    let body = wrap_query_body(core, monad, &q.ret_ty, ectx.emit_expr(&q.body, Some(&q.ret_ty)));
    let _ = writeln!(
        out,
        "def __kayo_query_{} {} : Outcome {} :=\n  {body}\n",
        q.name,
        params.join(" "),
        lean_type(core, &q.ret_ty)
    );
    if types.world_fuel.contains(&q.name) {
        ectx.law_fuel_param = true;
        let body = wrap_query_body(core, monad, &q.ret_ty, ectx.emit_expr(&q.body, Some(&q.ret_ty)));
        let _ = writeln!(
            out,
            "def __kayo_query_{}_fuel (__kayo_fuel : Nat) {} : Outcome {} :=\n  {body}\n",
            q.name,
            params.join(" "),
            lean_type(core, &q.ret_ty)
        );
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "emits Expr, ForallVal (with WF & fuel-free statements), Steps, and Runs laws"
)]
fn emit_lean_law(
    out: &mut String,
    core: &CoreProgram,
    types: &TypeCtx,
    law: &LawDecl,
) -> Result<(), LangError> {
    let lname = &law.name;
    let premises = wf::law_premises(core, law).map_err(LeanUnsupported::into_error)?;
    let mut ectx = LeanEmitCtx::new(core, types, LeanMonad::Res);
    match &law.body {
        LawBody::Expr(e) => {
            if types.world_fuel.contains(&law.name) {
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
                    "def law_{lname} : Prop :=\n  FuelLawValid (fun __kayo_fuel => __kayo_law_{lname}_fuel __kayo_fuel __KayoHooks.empty)\n"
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
            for p in params {
                ectx.locals.insert(p.name.clone(), p.ty.clone());
                let pn = lean_ident(&p.name);
                let pt = lean_type(core, &p.ty);
                ps.push(format!("({pn} : {pt})"));
                prop_ps.push(format!("({pn} : {pt})"));
                arg_names.push(pn);
            }
            if types.world_fuel.contains(&law.name) {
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
                    "def law_{lname} : Prop :=\n  ∀ {}, {premises}FuelLawValid (fun __kayo_fuel => __kayo_law_{lname}_fuel __kayo_fuel __KayoHooks.empty {})\n",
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
                    "def law_{lname} : Prop :=\n  ∀ {}, {premises}__kayo_law_{lname} __KayoHooks.empty {} = Outcome.ok true\n",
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
                .map_or_else(|| "Unit".to_owned(), |t| lean_type(core, t));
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
                "def law_{lname} : Prop :=\n  ∀ (hooks : __KayoHooks) (c1 c2 : {machine}Cfg) (ev0 ev : Option {ev_ty}) (lbl : {machine}Label), {premises}__kayo_law_{lname} hooks [{{ tapes := c1.tapes, state := c1.state, event := ev0 }}, {{ tapes := c2.tapes, state := c2.state, event := ev }}] = Outcome.ok true\n"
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
                "def law_{lname} : Prop :=\n  ∀ (hooks : __KayoHooks) (tr : List {machine}StepRec), {premises}__kayo_law_{lname} hooks tr = Outcome.ok true\n"
            );
        }
    }
    Ok(())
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
        out.push(m);
    }
}

fn collect_expr_consts(expr: &crate::lang::core_ir::Expr, out: &mut BTreeSet<String>) {
    if let crate::lang::core_ir::Expr::Const(name, _) = expr {
        out.insert(name.clone());
    }
    crate::lang::core_ir::for_each_child(expr, &mut |child| collect_expr_consts(child, out));
}

fn collect_expr_callees(expr: &crate::lang::core_ir::Expr, out: &mut BTreeSet<String>) {
    if let crate::lang::core_ir::Expr::Call { callee, .. } = expr {
        out.insert(callee.clone());
    }
    crate::lang::core_ir::for_each_child(expr, &mut |child| collect_expr_callees(child, out));
}

pub(super) fn emit_lean_variant(
    out: &mut String,
    scope: &impl StepScope,
    v: &VariantDecl,
    owner: &str,
    tps: &[String],
) {
    let owner_app = lean_type_app(owner, tps);
    match &v.kind {
        VariantKind::Unit => {
            let _ = writeln!(out, "  | {} : {owner_app}", v.name);
        }
        VariantKind::Tuple(ts) => {
            let sig = ts
                .iter()
                .map(|t| lean_type(scope, t))
                .chain(std::iter::once(owner_app))
                .collect::<Vec<_>>()
                .join(" → ");
            let _ = writeln!(out, "  | {} : {sig}", v.name);
        }
        VariantKind::Struct(fs) => {
            let sig = fs
                .iter()
                .map(|f| format!("({} : {})", lean_ident(&f.name), lean_type(scope, &f.ty)))
                .chain(std::iter::once(owner_app))
                .collect::<Vec<_>>()
                .join(" → ");
            let _ = writeln!(out, "  | {} : {sig}", v.name);
        }
    }
}

fn is_const_nat(p: &CoreGenericParam) -> bool {
    matches!(p, CoreGenericParam::ConstNat { .. })
}

/// Names of the const `Nat` parameters of `ps`, in declaration order.
fn const_nat_names(ps: &[CoreGenericParam]) -> Vec<String> {
    ps.iter()
        .filter(|p| is_const_nat(p))
        .map(|p| lean_ident(p.name()))
        .collect()
}

/// Explicit header binders of a data declaration, in declaration order: `(T : Type)` for a type
/// parameter and `(N : Nat)` for a const `Nat` parameter.
fn lean_type_params(ps: &[CoreGenericParam]) -> String {
    let mut out = String::new();
    let mut i = 0;
    while i < ps.len() {
        let nat = is_const_nat(&ps[i]);
        let run = ps[i..]
            .iter()
            .take_while(|p| is_const_nat(p) == nat)
            .count();
        let names: Vec<String> = ps[i..i + run]
            .iter()
            .map(|p| lean_ident(p.name()))
            .collect();
        let sort = if nat { "Nat" } else { "Type" };
        let _ = write!(out, " ({} : {sort})", names.join(" "));
        i += run;
    }
    out
}

/// Binders that only close over the parameters of a type: implicit `{T : Type}` with one
/// instance binder per class in `classes`, and implicit `{N : Nat}` without any instance binder.
fn lean_implicit_binders(ps: &[CoreGenericParam], classes: &[&str]) -> String {
    let tps: Vec<&str> = ps
        .iter()
        .filter(|p| !is_const_nat(p))
        .map(CoreGenericParam::name)
        .collect();
    let mut s = String::new();
    if !tps.is_empty() {
        let _ = write!(s, " {{{} : Type}}", tps.join(" "));
        for tp in &tps {
            for class in classes {
                let _ = write!(s, " [{class} {tp}]");
            }
        }
    }
    let nats = const_nat_names(ps);
    if !nats.is_empty() {
        let _ = write!(s, " {{{} : Nat}}", nats.join(" "));
    }
    s
}

/// Binders of a function: implicit `{T : Type}` with its instance binders, then one explicit
/// `(N : Nat)` per const `Nat` parameter, followed by `(__kayo_h_N : min ≤ N)` when its bound is
/// positive.
fn lean_fn_type_params(ps: &[CoreGenericParam]) -> String {
    let tps: Vec<&str> = ps
        .iter()
        .filter(|p| !is_const_nat(p))
        .map(CoreGenericParam::name)
        .collect();
    let mut s = String::new();
    if !tps.is_empty() {
        let _ = write!(s, " {{{} : Type}}", tps.join(" "));
        for tp in &tps {
            let _ = write!(
                s,
                " [BEq {tp}] [KayoCanon {tp}] [KayoKeyOrd {tp}] [KayoCmp {tp}]"
            );
        }
    }
    for p in ps {
        if let CoreGenericParam::ConstNat { name, min } = p {
            let n = lean_ident(name);
            let _ = write!(s, " ({n} : Nat)");
            if *min > 0 {
                let _ = write!(s, " ({} : {min} ≤ {n})", lean_bound_hyp(name));
            }
        }
    }
    s
}

/// Name of the bound hypothesis `__kayo_h_N : min ≤ N` of const `Nat` parameter `name`.
fn lean_bound_hyp(name: &str) -> String {
    format!("__kayo_h_{name}")
}

fn lean_canon_binders(ps: &[CoreGenericParam]) -> String {
    lean_implicit_binders(ps, &["KayoCanon"])
}

fn lean_type_app(name: &str, tps: &[String]) -> String {
    if tps.is_empty() {
        name.to_owned()
    } else {
        format!("({name} {})", tps.join(" "))
    }
}

/// Lean terms that replace const `Nat` parameters while a declared type is rendered.
pub(super) type NatAtoms = BTreeMap<String, String>;

pub(super) trait StepScope {
    fn is_machine_step(&self, name: &str) -> bool;

    fn machine_step_name<'a>(&self, name: &'a str) -> Option<&'a str> {
        self.is_machine_step(name)
            .then(|| name.strip_suffix("__Step"))
            .flatten()
    }
}

impl StepScope for CoreProgram {
    fn is_machine_step(&self, name: &str) -> bool {
        name.strip_suffix("__Step").is_some_and(|m| {
            self.machines.iter().any(|mc| mc.name == m)
                && !self.structs.iter().any(|s| s.name == name)
                && !self.enums.iter().any(|e| e.name == name)
        })
    }
}

impl StepScope for TypeCtx {
    fn is_machine_step(&self, name: &str) -> bool {
        name.strip_suffix("__Step")
            .is_some_and(|m| self.machines.contains_key(m) && !self.is_user_type(name))
    }
}

pub(super) struct WithTypeParams<'a, S: StepScope + ?Sized> {
    pub scope: &'a S,
    pub params: &'a [CoreGenericParam],
}

impl<S: StepScope + ?Sized> StepScope for WithTypeParams<'_, S> {
    fn is_machine_step(&self, name: &str) -> bool {
        !self.params.iter().any(|p| p.name() == name) && self.scope.is_machine_step(name)
    }
}

pub(super) fn lean_type(scope: &impl StepScope, ty: &TypeExpr) -> String {
    lean_type_subst(scope, ty, &NatAtoms::new())
}

/// [`lean_type`] of `ty` with every const `Nat` parameter of `atoms` replaced by its term, without
/// renormalizing: the result is the type Lean computes when it instantiates a declaration whose
/// explicit `Nat` binders receive these terms.
pub(super) fn lean_type_subst(
    scope: &impl StepScope,
    ty: &TypeExpr,
    atoms: &NatAtoms,
) -> String {
    let go = |t: &TypeExpr| lean_type_subst(scope, t, atoms);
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
        TypeExpr::Option(t) => format!("(Option {})", go(t)),
        TypeExpr::Result(t, e) => format!("(Except {} {})", go(e), go(t)),
        TypeExpr::List(t) => format!("(List {})", go(t)),
        TypeExpr::Trace(m) => match m.unrestricted() {
            TypeExpr::Named(mn, _) => format!("(List {mn}StepRec)"),
            other => format!("(List {})", go(other)),
        },
        TypeExpr::Pool(m) => match m.unrestricted() {
            TypeExpr::Named(mn, args) => {
                pool_repr_name(&InstantiationSpec::machine(mn, args.clone()).mangled_name())
            }
            other => format!("(KayoMap UInt64 {})", go(other)),
        },
        TypeExpr::Set(t) => format!("(KayoSet {})", go(t)),
        TypeExpr::Map(k, v) => format!("(KayoMap {} {})", go(k), go(v)),
        TypeExpr::Tuple(a, b, ..) => format!("({} × {})", go(a), go(b)),
        TypeExpr::Named(n, args) => {
            if args.is_empty()
                && let Some(m) = scope.machine_step_name(n)
            {
                return format!("{m}StepRec");
            }
            if args.is_empty() {
                atoms.get(n).cloned().unwrap_or_else(|| n.clone())
            } else {
                let mapped: Vec<String> = args.iter().map(go).collect();
                format!("({n} {})", mapped.join(" "))
            }
        }
        TypeExpr::ConstNat(expr) => lean_const_nat_subst(expr, atoms),
        TypeExpr::MachineStates(m, _) => go(m),
    }
}

/// Renders a type-level natural as a Lean `Nat` term: the terms in name order, then the constant.
///
/// A negative constant under positive coefficients is a truncating `Nat` subtraction after the
/// sum, which equals the integer value whenever that value is non-negative; `omega` decides it
/// from the `__kayo_h_N : min ≤ N` hypotheses in scope. A negative coefficient is evaluated in `Int`
/// and truncated with `Int.toNat`.
fn lean_const_nat(expr: &ConstNatExpr) -> String {
    lean_const_nat_subst(expr, &NatAtoms::new())
}

fn lean_const_nat_subst(expr: &ConstNatExpr, atoms: &NatAtoms) -> String {
    if let Some(n) = expr.is_lit() {
        return n.to_string();
    }
    let atom = |name: &String| atoms.get(name).cloned().unwrap_or_else(|| name.clone());
    if expr.terms().values().any(|c| *c < 0) {
        let mut parts: Vec<String> = expr
            .terms()
            .iter()
            .map(|(name, coeff)| format!("({coeff}) * ({} : Int)", atom(name)))
            .collect();
        parts.push(format!("({})", expr.constant()));
        return format!("(Int.toNat ({}))", parts.join(" + "));
    }
    let mut parts: Vec<String> = expr
        .terms()
        .iter()
        .map(|(name, coeff)| {
            if *coeff == 1 {
                atom(name)
            } else {
                format!("{coeff} * {}", atom(name))
            }
        })
        .collect();
    let constant = expr.constant();
    if parts.is_empty() {
        return format!("(Int.toNat ({constant}))");
    }
    if parts.len() == 1 && constant == 0 && expr.terms().values().all(|c| *c == 1) {
        return parts.remove(0);
    }
    // Lean parses `(a + b) + c` and `a + b + c` to the same term.
    let unwrapped = parts[0]
        .strip_prefix('(')
        .and_then(|p| p.strip_suffix(')'))
        .filter(|inner| balanced(inner))
        .map(str::to_owned);
    if let Some(inner) = unwrapped {
        parts[0] = inner;
    }
    let sum = parts.join(" + ");
    match constant {
        0 => format!("({sum})"),
        1.. => format!("({sum} + {constant})"),
        _ => format!("({sum} - {})", constant.unsigned_abs()),
    }
}

/// Whether every `)` of `text` closes a `(` of `text`.
fn balanced(text: &str) -> bool {
    let mut depth = 0_usize;
    for c in text.chars() {
        match c {
            '(' => depth += 1,
            ')' => {
                if depth == 0 {
                    return false;
                }
                depth -= 1;
            }
            _ => {}
        }
    }
    depth == 0
}

/// Const `Nat` index that `ty` denotes in a generic-argument position. A lone parameter may be
/// spelled as a bare name.
fn nat_index(ty: &TypeExpr, nats: &BTreeSet<String>) -> Option<ConstNatExpr> {
    match ty {
        TypeExpr::ConstNat(e) => Some(e.clone()),
        TypeExpr::Named(n, args) if args.is_empty() && nats.contains(n) => {
            Some(ConstNatExpr::var(n.clone()))
        }
        _ => None,
    }
}

/// Solves the const `Nat` parameters `nats` of a declared type `pattern` against `actual`: an
/// index `c * N + k` over one parameter gives `N = (actual - k) / c` when the division is exact.
pub(super) fn match_nat_type(
    pattern: &TypeExpr,
    actual: &TypeExpr,
    nats: &BTreeSet<String>,
    solution: &mut BTreeMap<String, ConstNatExpr>,
) {
    if let Some(p) = nat_index(pattern, nats) {
        let Some(a) = nat_index(actual, &BTreeSet::new()).or_else(|| match actual {
            TypeExpr::Named(n, args) if args.is_empty() => Some(ConstNatExpr::var(n.clone())),
            _ => None,
        }) else {
            return;
        };
        let mut terms = p.terms().iter();
        if let (Some((name, coeff)), None) = (terms.next(), terms.next())
            && nats.contains(name)
            && *coeff > 0
            && !solution.contains_key(name)
            && let Some(constant) = a.constant().checked_sub(p.constant())
            && constant % coeff == 0
            && a.terms().values().all(|c| c % coeff == 0)
        {
            let solved = ConstNatExpr::from_parts(
                constant / coeff,
                a.terms()
                    .iter()
                    .map(|(n, c)| (n.clone(), c / coeff))
                    .collect(),
            );
            solution.insert(name.clone(), solved);
        }
        return;
    }
    match (pattern, actual) {
        (TypeExpr::MachineStates(p, _), a) => match_nat_type(p, a, nats, solution),
        (p, TypeExpr::MachineStates(a, _)) => match_nat_type(p, a, nats, solution),
        (TypeExpr::Named(p, ps), TypeExpr::Named(a, as_)) if p == a && ps.len() == as_.len() => {
            for (p, a) in ps.iter().zip(as_) {
                match_nat_type(p, a, nats, solution);
            }
        }
        (TypeExpr::Option(p), TypeExpr::Option(a))
        | (TypeExpr::List(p), TypeExpr::List(a))
        | (TypeExpr::Set(p), TypeExpr::Set(a)) => match_nat_type(p, a, nats, solution),
        (TypeExpr::Result(p, q), TypeExpr::Result(a, b))
        | (TypeExpr::Map(p, q), TypeExpr::Map(a, b))
        | (TypeExpr::Tuple(p, q, ..), TypeExpr::Tuple(a, b, ..)) => {
            match_nat_type(p, a, nats, solution);
            match_nat_type(q, b, nats, solution);
        }
        _ => {}
    }
}

/// Solves the type parameters `params` of a declared type `pattern` against `actual`.
pub(super) fn match_type_params(
    pattern: &TypeExpr,
    actual: &TypeExpr,
    params: &BTreeSet<String>,
    solution: &mut BTreeMap<String, TypeExpr>,
) {
    match (pattern, actual) {
        (TypeExpr::MachineStates(p, _), a) => match_type_params(p, a, params, solution),
        (p, TypeExpr::MachineStates(a, _)) => match_type_params(p, a, params, solution),
        (TypeExpr::Named(p, ps), _) if ps.is_empty() && params.contains(p) => {
            solution.entry(p.clone()).or_insert_with(|| actual.clone());
        }
        (TypeExpr::Named(p, ps), TypeExpr::Named(a, as_)) if p == a && ps.len() == as_.len() => {
            for (p, a) in ps.iter().zip(as_) {
                match_type_params(p, a, params, solution);
            }
        }
        (TypeExpr::Option(p), TypeExpr::Option(a))
        | (TypeExpr::List(p), TypeExpr::List(a))
        | (TypeExpr::Set(p), TypeExpr::Set(a)) => match_type_params(p, a, params, solution),
        (TypeExpr::Result(p, q), TypeExpr::Result(a, b))
        | (TypeExpr::Map(p, q), TypeExpr::Map(a, b))
        | (TypeExpr::Tuple(p, q, ..), TypeExpr::Tuple(a, b, ..)) => {
            match_type_params(p, a, params, solution);
            match_type_params(q, b, params, solution);
        }
        _ => {}
    }
}

/// Generic parameters of data type `name`.
pub(super) fn data_generics<'a>(core: &'a CoreProgram, name: &str) -> &'a [CoreGenericParam] {
    core.structs
        .iter()
        .find(|s| s.name == name)
        .map(|s| s.generic_params.as_slice())
        .or_else(|| {
            core.enums
                .iter()
                .find(|e| e.name == name)
                .map(|e| e.generic_params.as_slice())
        })
        .unwrap_or_default()
}

/// Whether a rendered index is closed arithmetic, which Lean evaluates during unification.
fn closed_index(lean: &str) -> bool {
    lean.chars()
        .all(|c| c.is_ascii_digit() || matches!(c, '+' | '-' | '*' | '(' | ')' | ' '))
}

/// Rendered index pairs of the const `Nat` arguments of `T<…>`, when `from` and `to` are the
/// same instance of a const-generic data type up to those indices.
fn data_index_pairs(
    core: &CoreProgram,
    scope: &impl StepScope,
    from: (&TypeExpr, &NatAtoms),
    to: (&TypeExpr, &NatAtoms),
) -> Option<(String, Vec<(String, String)>)> {
    let (TypeExpr::Named(name, from_args), TypeExpr::Named(to_name, to_args)) = (from.0, to.0)
    else {
        return None;
    };
    let generics = data_generics(core, name);
    if name != to_name
        || generics.len() != from_args.len()
        || generics.len() != to_args.len()
        || !generics.iter().any(is_const_nat)
    {
        return None;
    }
    let mut pairs = Vec::new();
    for ((g, f), t) in generics.iter().zip(from_args).zip(to_args) {
        let rendered = (
            lean_type_subst(scope, f, from.1),
            lean_type_subst(scope, t, to.1),
        );
        if is_const_nat(g) {
            pairs.push(rendered);
        } else if rendered.0 != rendered.1 {
            return None;
        }
    }
    Some((name.clone(), pairs))
}

/// `term`, whose Lean type is `from`, viewed at the Presburger-equal type `to`.
///
/// Each side is a declared type with the terms that replace its const `Nat` parameters. Equal
/// renderings and closed indices need no cast. A const-generic data type is transported by its
/// scoped `T.__kayo_cast`, a list of one by `T.__kayo_castList`, and any other shape by a
/// type-level `cast`.
pub(super) fn lean_index_cast(
    core: &CoreProgram,
    scope: &impl StepScope,
    term: &str,
    from: (&TypeExpr, &NatAtoms),
    to: (&TypeExpr, &NatAtoms),
) -> String {
    let from_lean = lean_type_subst(scope, from.0, from.1);
    let target = lean_type_subst(scope, to.0, to.1);
    if differs_in_closed_indices(scope, from, to) {
        return term.to_owned();
    }
    if let Some((_, pairs)) = data_index_pairs(core, scope, from, to) {
        return v2::index_cast(
            &format!(".{}", data::CAST),
            term,
            &pairs,
            &target,
            v2::INDEX_CAST_PROOF,
        );
    }
    if let (TypeExpr::List(f), TypeExpr::List(t)) = (from.0, to.0)
        && let Some((name, pairs)) =
            data_index_pairs(core, scope, (f.as_ref(), from.1), (t.as_ref(), to.1))
    {
        return v2::index_cast(
            &format!("{name}.{}", data::CAST_LIST),
            term,
            &pairs,
            &target,
            v2::INDEX_CAST_PROOF,
        );
    }
    v2::index_cast(
        "_root_.cast",
        term,
        &[(from_lean, target.clone())],
        &target,
        v2::INDEX_CAST_PROOF,
    )
}

/// Whether the Lean renderings of `from` and `to` are equal up to closed indices, which Lean
/// evaluates during unification.
fn differs_in_closed_indices(
    scope: &impl StepScope,
    from: (&TypeExpr, &NatAtoms),
    to: (&TypeExpr, &NatAtoms),
) -> bool {
    let (from_lean, to_lean) = (
        lean_type_subst(scope, from.0, from.1),
        lean_type_subst(scope, to.0, to.1),
    );
    if from_lean == to_lean || (closed_index(&from_lean) && closed_index(&to_lean)) {
        return true;
    }
    let both =
        |f: &TypeExpr, t: &TypeExpr| differs_in_closed_indices(scope, (f, from.1), (t, to.1));
    match (from.0, to.0) {
        (TypeExpr::Named(f, fs), TypeExpr::Named(t, ts)) => {
            f == t
                && !fs.is_empty()
                && fs.len() == ts.len()
                && fs.iter().zip(ts).all(|(f, t)| both(f, t))
        }
        (TypeExpr::Option(f), TypeExpr::Option(t))
        | (TypeExpr::List(f), TypeExpr::List(t))
        | (TypeExpr::Set(f), TypeExpr::Set(t)) => both(f, t),
        (TypeExpr::Result(f, g), TypeExpr::Result(t, u))
        | (TypeExpr::Map(f, g), TypeExpr::Map(t, u))
        | (TypeExpr::Tuple(f, g, ..), TypeExpr::Tuple(t, u, ..)) => both(f, t) && both(g, u),
        _ => false,
    }
}

/// Whether `ty` mentions a data type with a const `Nat` parameter.
pub(super) fn mentions_indexed_data(core: &CoreProgram, ty: &TypeExpr) -> bool {
    let go = |t: &TypeExpr| mentions_indexed_data(core, t);
    match ty {
        TypeExpr::Named(n, args) => {
            data_generics(core, n).iter().any(is_const_nat) || args.iter().any(go)
        }
        TypeExpr::Option(t)
        | TypeExpr::List(t)
        | TypeExpr::Set(t)
        | TypeExpr::Trace(t)
        | TypeExpr::Pool(t)
        | TypeExpr::MachineStates(t, _) => go(t),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, ..) => go(a) || go(b),
        _ => false,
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
        | "unif_hint" | "ensures" | "requires" | "given" | "throws" | "invariant"
        | "decreasing" | "termination_by" | "decreasing_by" | "forall" | "exists" | "Type"
        | "Prop" | "Sort" | "initialize" | "public" | "nonrec" | "extends" | "using"
        | "generalizing" | "matches" | "coinductive" | "include" | "omit" | "renaming"
        | "hiding" | "bif" | "haveI" | "letI" | "seal" | "unseal" | "recall" => {
            format!("«{raw}»")
        }
        _ => raw.to_owned(),
    }
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    reason = "test fixtures assert expected success directly"
)]
mod correspondence {
    use super::*;
    use crate::lang::{
        compare::canonicalize_val_for,
        core_eval::{EvalOutcome, eval_program},
        elaborate_spec,
    };
    use std::fs;

    fn check_lean(src: &str) -> String {
        let tmp = tempfile::tempdir().unwrap();
        let path = tmp.path().join("Probe.lean");
        fs::write(&path, src).unwrap();
        let result = kayo_process::ProcessSpec::new("lean")
            .env("ELAN_TOOLCHAIN", TOOLCHAIN)
            .env("LEAN_NUM_THREADS", "1")
            .arg(path)
            .run()
            .unwrap();
        let stdout = String::from_utf8_lossy(&result.stdout);
        assert!(
            result.success(),
            "{stdout}\n{}",
            String::from_utf8_lossy(&result.stderr)
        );
        stdout.into_owned()
    }

    fn parity(source: &str, expected: &str) {
        let core = elaborate_spec(source).expect("correspondence fixture");
        let actual = match eval_program(&core) {
            EvalOutcome::Finished(v) => {
                format!("finished:{}", canonicalize_val_for(&v, Some(&core)))
            }
            EvalOutcome::Refused(refusal) => format!("refused:{refusal}"),
            EvalOutcome::Incomplete { reason } => panic!("unexpected incomplete result: {reason}"),
            EvalOutcome::SoundnessFault { reason } => panic!("soundness fault: {reason}"),
        };
        let mut emitted_src = emit_lean_spec(&core).unwrap();
        emitted_src.push_str("\n#eval IO.println KayoSpec.__kayo_test_main\n");
        let stdout = check_lean(&emitted_src);
        assert!(
            stdout.lines().any(|line| line == expected),
            "{stdout}\nexpected {expected}"
        );
        assert_eq!(actual, expected, "CoreEval disagrees with the Lean result");
    }

    #[test]
    fn large_test_batches_elaborate_and_print_every_vector() {
        const TESTS: usize = 1200;
        let core = elaborate_spec("test one { 1 + 1 == 2 }").unwrap();
        for count in [0, TESTS] {
            let tests = vec![&core.tests[0]; count];
            let mut source = emit_batch_lean_spec(&core, &tests).unwrap();
            source.push_str("\n#eval main\n");
            let expected = (0..count)
                .map(|idx| format!("@@@KAYO_VEC {idx} 19\nfinished:bool(true)\n"))
                .collect::<Vec<_>>();
            assert_eq!(check_lean(&source), expected.concat());
        }
    }

    #[test]
    fn contextual_keywords_are_escaped() {
        for word in [
            "ensures",
            "requires",
            "given",
            "throws",
            "termination_by",
            "exists",
            "end",
        ] {
            assert_eq!(lean_ident(word), format!("«{word}»"));
        }
        for word in ["decreases", "ensures_all", "acc"] {
            assert_eq!(lean_ident(word), word);
        }
    }

    #[test]
    fn keyword_named_params_and_declarations_elaborate() {
        parity(
            r"
fn both(ensures: Bool, throws: Bool) -> Bool { ensures && throws }
law given: both(true, true);
test t { both(true, true) }
",
            "finished:bool(true)",
        );
    }

    #[test]
    fn negative_i64_patterns_preserve_bits_and_numeric_shift_counts() {
        parity(
            r"
fn slice(x: I64) -> U8 {
    match (x) { bits![255:8, hi:8, hi:8, rest:40] => hi, _ => 0 }
}
test bits { (slice(-1), slice(-2)) }
",
            "finished:tuple(int(255), int(255))",
        );
        let src = emit_lean_spec(&elaborate_spec("test t { 1 }").unwrap()).unwrap();
        check_lean(&format!(
            "{src}\nopen KayoSpec
example : KayoBitPattern.bitsNat (-1 : Int64) = 18446744073709551615 := by decide
example : KayoInt.kToNat (-1 : Int64) = 0 := by decide"
        ));
    }

    const MACHINE: &str = r"
effect H { fn read(k: Int) -> Int; }
machine M[H] {
    states { Start, terminal Done }
    tapes { x: Int, y: Int }
    rule go: Start -> Done { x: v => v + H::read(1) }
}
";

    #[test]
    fn local_hooks_cover_initializers_and_rules_without_leaking() {
        parity(
            &format!(
                "{MACHINE}{}",
                r"
test t with { H::read(1) => 3 } {
    let i = M::init({ x: H::read(1), y: 0 }) with { H::read(1) => 7, H::read(1) => 9 };
    let r = M::run({ x: H::read(1), y: 0 }) with { H::read(1) => 7 };
    (i.first.tapes.x, (r.last.tapes.x, H::read(1)))
}"
            ),
            "finished:tuple(int(7), tuple(int(14), int(3)))",
        );
    }

    #[test]
    fn override_errors_precede_field_errors_in_source_order() {
        for (suffix, expected) in [
            (" with { H::read(1) => 1 / 0 }", "refused:div-by-zero"),
            ("", "refused:hook-unbound"),
        ] {
            parity(
                &format!("{MACHINE}test t {{ M::init({{ y: H::read(2), x: 1 / 0 }}){suffix} }}"),
                expected,
            );
        }
    }

    #[test]
    fn step_and_trace_render_named_sorted_tapes() {
        parity(
            &format!("{MACHINE}test t {{ M::init({{ y: 2, x: 1 }}) }}"),
            "finished:list([step(M, state=ctor(M::Start), tapes={x: int(1), y: int(2)}, event=none)])",
        );
    }

    #[test]
    fn empty_list_fields_are_missing() {
        for field in ["first", "last"] {
            parity(
                &format!("test t {{ let xs: List<Int> = []; xs.{field} }}"),
                "refused:missing-field",
            );
        }
    }

    #[test]
    fn signed_tokens_reject_a_second_sign() {
        let src = emit_lean_spec(&elaborate_spec("test t { 0 }").unwrap()).unwrap();
        check_lean(&format!(
            r#"{src}
open KayoSpec
example : kayoParseIntTok "-0x10" = some (-16) := by decide
example : ["--1", "+-1", "-+1"].all (fun s => (kayoParseIntTok s).isNone) := by decide
"#
        ));
    }

    #[test]
    fn big_literals_retain_their_sealed_width_without_context() {
        use crate::lang::core_ir::{CoreTy, Expr, IntWidth};
        let core = elaborate_spec("test t { 0 }").unwrap();
        let types = TypeCtx::from_core(&core);
        let mut ctx = LeanEmitCtx::new(&core, &types, LeanMonad::Res);
        for (width, ty) in [(IntWidth::U256, "KayoU256"), (IntWidth::Int, "Int")] {
            let x = Expr::BigInt(
                "340282366920938463463374607431768211456".into(),
                CoreTy::Int(width),
            );
            assert!(ctx.emit_expr(&x, None).contains(&format!(" : {ty})")));
        }
    }

    #[test]
    fn repeated_field_binders_are_scoped_left_to_right() {
        parity(
            r"
struct Pair { a: Int, b: Int }
enum E { Both { a: Int, b: Int }, Empty }
fn f(p: Pair) -> Bool { match (p) { Pair { b: x, a: x } => true, _ => false } }
fn g(e: E) -> Bool { match (e) { E::Both { b: x, a: x } => true, _ => false } }
test t { (f(new Pair { a: 1, b: 1 }), g(E::Both { a: 1, b: 2 })) }
",
            "finished:tuple(bool(true), bool(false))",
        );
    }

    #[test]
    fn requires_wins_over_negative_and_non_decreasing_measures() {
        for (n, next) in [(-1, "n - 1"), (1, "n + 1")] {
            parity(
                &format!(
                    "
#[decreases(n)]
fn f(n: Int) -> Int requires n == 1 {{ f({next}) }}
test t {{ f({n}) }}"
                ),
                "refused:fn-requires-failed",
            );
        }
    }

    #[test]
    fn mixed_keys_obey_declaration_order_in_maps_and_sets() {
        let keys = [
            "Mixed::Record { z: 9, a: 0 }",
            "Mixed::Unit",
            "Mixed::Payload(1)",
        ];
        let mut cases = Vec::new();
        for order in [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ] {
            cases.push(format!(
                "arrange({}, {}, {})",
                keys[order[0]], keys[order[1]], keys[order[2]]
            ));
        }
        let src = format!(
            r"
enum Mixed {{ Record {{ z: Int, a: Int }}, Unit, Payload(Int) }}
fn arrange(x: Mixed, y: Mixed, z: Mixed) -> (Map<Mixed, Set<Mixed> >, Set<Mixed>) {{
    let m: Map<Mixed, Set<Mixed> > = Map::empty();
    let s: Set<Mixed> = Set::empty();
    let all = Set::insert(Set::insert(Set::insert(s, x), y), z);
    (Map::insert(Map::insert(Map::insert(m, x, all), y, all), z, all), all)
}}
test t {{ [{}] }}",
            cases.join(", ")
        );
        let rendered = [
            "ctor_struct(Mixed::Record{a: int(0), z: int(9)})",
            "ctor(Mixed::Unit)",
            "ctor(Mixed::Payload(int(1)))",
        ];
        let set = format!("set({{{}}})", rendered.join(", "));
        let map = rendered.map(|key| format!("{key} => {set}")).join(", ");
        parity(
            &src,
            &format!(
                "finished:list([{}])",
                vec![format!("tuple(map({{{map}}}), {set})"); 6].join(", ")
            ),
        );
    }

    #[test]
    fn fuel_laws_reject_permanent_timeout_refusal_and_false() {
        let core = elaborate_spec(
            r"
partial fn loop_forever(n: Int) -> Int { loop_forever(n) }
fn through(n: Int) -> Int { loop_forever(n) }
query q(n: Int) -> Int { through(n) }
law impossible: forall n: Int. q(n) == 0;
test t { 0 }
",
        )
        .unwrap();
        let src = emit_lean_spec(&core).unwrap();
        assert!(src.contains("∀ (n : Int), FuelLawValid"));
        for name in [
            "__kayo_query_q",
            "__kayo_fn_through",
            "__kayo_fn_loop_forever",
        ] {
            assert!(src.contains(&format!("{name}_fuel __kayo_fuel")), "{name}");
        }
        check_lean(&format!(
            r#"{src}
open KayoSpec
example : ¬ FuelLawValid (fun _ => .timeout) := by rintro ⟨⟨_, h⟩, _⟩; cases h
example : ¬ FuelLawValid (fun _ => .refused "failed") := by rintro ⟨⟨_, h⟩, _⟩; cases h
example : ¬ FuelLawValid (fun _ => .ok false) := by rintro ⟨⟨_, h⟩, _⟩; cases h
example : FuelLawValid (fun k => if k = 0 then .timeout else .ok true) := by
  exact ⟨⟨1, rfl⟩, fun k => by cases k <;> simp⟩
"#
        ));
    }

    #[test]
    fn fuel_law_witness_can_depend_on_the_input() {
        let core = elaborate_spec(
            r"
partial fn countdown(n: Int) -> Int {
    if n <= 0 { 0 } else { countdown(n - 1) }
}
law partial_law: forall n: Int. countdown(n) == 0;
test t { 0 }
",
        )
        .unwrap();
        let mut src = emit_lean_spec(&core).unwrap();
        let t = TypeCtx::from_core(&core);
        let mut selected = BTreeSet::new();
        names::Equation::Zero.include(&mut selected);
        names::Equation::RequestRun.include(&mut selected);
        src.push_str("\nnamespace KayoSpec\n");
        functions::emit_dispatch_equations(
            &mut src,
            &t,
            &t.fuel["countdown"],
            &core.fns[0],
            &selected,
        );
        src.push_str("\nend KayoSpec\n");
        src.push_str(
            r"
open KayoSpec
theorem countdown_step (k : Nat) (n : Int) :
    __kayo_fn_countdown_fuel (k + 1) n =
      if n ≤ 0 then .ok 0 else __kayo_fn_countdown_fuel k (n - 1) := by
  rw [countdown_succ]
  have sub : KayoInt.kSub n 1 = .ok (n - 1) := rfl
  simp only [__kayo_body_countdown, decide_eq_true_eq]
  split
  · rfl
  · simp only [KayoProg.run_bind, KayoProg.run_kLift, sub, countdown_request_run]

theorem countdown_valid : law_partial_law := by
  intro n
  have run (k : Nat) (i : Int) :
      __kayo_fn_countdown_fuel k i = if i.toNat < k then .ok 0 else .timeout := by
    induction k generalizing i with
    | zero => simp [countdown_zero]
    | succ k ih =>
      rw [countdown_step, ih]
      repeat' first | rfl | omega | split
  constructor
  · refine ⟨n.toNat + 1, ?_⟩
    dsimp only [__kayo_law_partial_law_fuel]
    rw [run, ite_eq_left (Nat.lt_succ_self _)]
    rfl
  · intro k
    dsimp only [__kayo_law_partial_law_fuel]
    rw [run]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
",
        );
        check_lean(&src);
    }

    #[test]
    fn raw_nan_payloads_cannot_inhabit_the_float_carriers() {
        let src = emit_lean_spec(&elaborate_spec("test t { 0 }").unwrap()).unwrap();
        check_lean(&format!(
            r"{src}
open KayoSpec
example (x : KayoF32) : canon32 x.bits = x.bits := x.canonical
example (x : KayoF64) : canon64 x.bits = x.bits := x.canonical
example (x : KayoF32) : x.bits ≠ 0x7f800001#32 := by
  intro h
  have c := x.canonical
  rw [h] at c
  exact (by decide : canon32 0x7f800001#32 ≠ 0x7f800001#32) c
example : (KayoF64.fromBits 0xfff0000000000001).toBits = 0x7ff8000000000000 := by decide
"
        ));
    }

    #[test]
    fn stateless_effect_tool_machine_does_not_emit_synthetic_tool_fns_in_lean() {
        let core = elaborate_spec(
            r"
pub effect Echo {
    fn ping(x: U64) -> U64;
}
fn do_ping(x: U64) -> U64 { x + 1 }
pub machine EchoTool : Echo {
    rule ping = do_ping;
}
test smoke { do_ping(41) == 42 }
",
        )
        .expect("elaborate stateless effect tool");
        let expected_synth =
            kayo_lang_core::lang::core_ir::synthesized_tool_fn_name("EchoTool", "ping");
        assert!(
            core.fns
                .iter()
                .any(|f| f.name == expected_synth && f.origin == FnOrigin::Synthesized),
            "CoreProgram.fns must preserve {expected_synth} for execution backends"
        );

        let output = LeanBackend.emit(&core).expect("LeanBackend emit");
        let spec_lean = &output
            .files
            .iter()
            .find(|f| f.path == "Spec.lean")
            .expect("Spec.lean")
            .contents;
        let manifest_json = &output
            .files
            .iter()
            .find(|f| f.path == "manifest.json")
            .expect("manifest.json")
            .contents;

        assert!(
            !spec_lean.contains(&expected_synth),
            "Spec.lean must not emit synthetic __tool__ functions:\n{spec_lean}"
        );
        assert!(
            !manifest_json.contains(&expected_synth),
            "manifest.json must not include synthetic __tool__ functions:\n{manifest_json}"
        );
        assert!(
            spec_lean.contains("__kayo_fn_do_ping"),
            "source function do_ping must still be emitted in Spec.lean"
        );

        let v2_pkg = v2::V2Package::from_core(&core, "EchoPkg").expect("V2Package emit");
        assert!(
            v2_pkg
                .spec
                .iter()
                .chain(&v2_pkg.impl_subject)
                .all(|d| !d.name.contains("__tool__") && !d.source.contains("__tool__")),
            "V2Package must not emit synthetic __tool__ functions"
        );
    }

    #[test]
    fn machine_types_are_declared_before_functions_referencing_traces_and_states() {
        let src = r"
pub machine Spec {
    tapes {
        x: U8,
    }
    rule set(v: U8) {
        x: _ => v,
    }
}
pub machine Impl {
    tapes {
        x: U8,
    }
    states {
        Ready,
        Busy,
    }
    rule set(v: U8): Ready -> Busy {
        x: _ => v,
    }
    rule finish: Busy -> Ready {
        x: v => v,
    }
}
pub fn abs(i: Trace<Impl>, s: Trace<Spec>) -> Bool {
    i.last.state is Impl::Ready && i.last.tapes.x == s.last.tapes.x
}
test t {
    let i = Impl::init({ x: 0 }).set(7).resume();
    let s = Spec::init({ x: 0 }).set(7);
    abs(i, s)
}
";
        let core = elaborate_spec(src).expect("elaborate trace abs spec");
        let lean = emit_lean_spec(&core).expect("emit Lean spec");
        let fn_pos = lean.find("def __kayo_fn_abs").expect("__kayo_fn_abs");
        for decl in [
            "inductive ImplState",
            "structure ImplStepRec",
            "structure SpecStepRec",
        ] {
            let decl_pos = lean.find(decl).unwrap_or_else(|| panic!("missing `{decl}`"));
            assert!(
                decl_pos < fn_pos,
                "`{decl}` ({decl_pos}) must be emitted before `__kayo_fn_abs` ({fn_pos})"
            );
        }
        parity(src, "finished:bool(true)");
    }

    #[test]
    fn extract_rule_monad_accepts_lf_and_crlf() {
        let lf = include_str!("../../../../../../lean/kayo-prelude/KayoPrelude/Rule.lean");
        let crlf = lf.replace('\n', "\r\n");
        let from_lf = super::extract_rule_monad(lf);
        let from_crlf = super::extract_rule_monad(&crlf);
        assert_eq!(from_lf, super::RULE_MONAD);
        assert_eq!(from_crlf.replace("\r\n", "\n"), from_lf);
    }
}
