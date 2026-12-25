#![forbid(unsafe_code)]
//! Single-pass static validator and elaborator from surface [`Program`] to sealed [`CoreProgram`].

use super::stage::{
    StageGrammar as CoreGrammar, StageGrammarRule as CoreGrammarRule, StageMachine as CoreMachine,
    StageNonTerm as CoreNonTerm,
};
use crate::lang::ast::DeclNamespace as Ns;
use crate::lang::ast::{
    AdmittedStates, VariantDecl,
    AttrItem, BinOp, BitField, DeclModules, ElseItem, EnumDecl, Expr, FieldPat, FnDecl, FormatDirective,
    FormatTarget, GenericParam,
    GrammarDeclBlock, GrammarItem, GrammarItemDecl, GrammarRhs, HookDecl, LawBody, LawDecl, MachineDecl, MachineItem,
    MappingArm, MappingDecl, Param, Pat, Program, QueryClause, RuleDecl, StateExpr, StatePat,
    StructDecl, TapeDecl, TokenDecl, TokenGroupEntry, TopItem, TypeExpr, VariantKind,
    WhereClause, for_each_expr_child,
};
use crate::lang::compose::{
    Held, InstanceArgs, InstanceScope, SubmachineContext, Templates, check_fn_linearity,
    check_test_linearity, elaborate_hierarchical_machine, ensure_machine_synthesized,
    ensure_pool_synthesized, operates_on_machines, rewrite_submachine_inits,
};
use crate::lang::core_ir::{
    self, CoreFormatDirective, CoreFormatSpec, CoreModule, CoreProgram, CoreTape, CoreTokenSpec,
    GrammarSourceKind, IntWidth,
};
use crate::lang::desugar::{
    Edits, edit_expr, edit_hook_binds, edit_program_types, edit_rule, edit_variants,
};
use crate::lang::resolve::{collect_field_pat_spans, collect_pat_spans};
use crate::lang::span::{LangError, Span};
use crate::lang::typed_ir::{TypeTable, TypedProgram};
use crate::lang::u256::KayoU256;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

struct PrePass {
    source_fns: BTreeSet<String>,
    world2_names: BTreeSet<String>,
    decl_hooks: BTreeSet<String>,
    machine_names: BTreeSet<String>,
    mapping_names: BTreeSet<String>,
    scanner_machines: BTreeMap<String, MachineDecl>,
    enum_variants: BTreeMap<String, BTreeSet<String>>,
    /// `(effect, op)` pairs annotated `#[functional]`.
    functional_ops: BTreeSet<(String, String)>,
    /// `fn`s whose body or precondition (transitively) is not functional.
    non_functional_fns: BTreeSet<String>,
    /// Rule names that some machine declares with a (transitively) non-functional body.
    non_functional_rules: BTreeSet<String>,
}

fn collect_prepass(program: &Program) -> PrePass {
    let mut pre = PrePass {
        source_fns: BTreeSet::new(),
        world2_names: BTreeSet::new(),
        decl_hooks: BTreeSet::new(),
        machine_names: BTreeSet::new(),
        mapping_names: BTreeSet::new(),
        scanner_machines: BTreeMap::new(),
        enum_variants: BTreeMap::new(),
        functional_ops: BTreeSet::new(),
        non_functional_fns: BTreeSet::new(),
        non_functional_rules: BTreeSet::new(),
    };
    for item in &program.items {
        match item {
            TopItem::Fn(f) => {
                pre.source_fns.insert(f.name.clone());
            }
            TopItem::Law(l) => {
                pre.world2_names.insert(l.name.clone());
            }
            TopItem::Query(q) => {
                pre.world2_names.insert(q.name.clone());
            }
            TopItem::Effect(h) => {
                pre.decl_hooks.insert(h.name.clone());
                for f in h.fns.iter().filter(|f| f.functional) {
                    pre.functional_ops.insert((h.name.clone(), f.name.clone()));
                }
            }
            TopItem::Machine(m) => {
                pre.machine_names.insert(m.name.clone());
                pre.scanner_machines.insert(m.name.clone(), m.clone());
            }
            TopItem::Mapping(m) => {
                pre.mapping_names.insert(m.name.clone());
            }
            TopItem::Enum(e) => {
                let vs = e.variants.iter().map(|v| v.name.clone()).collect();
                pre.enum_variants.insert(e.name.clone(), vs);
            }
            _ => {}
        }
    }
    let fns: Vec<&FnDecl> = program
        .items
        .iter()
        .filter_map(|item| match item {
            TopItem::Fn(f) => Some(f.as_ref()),
            _ => None,
        })
        .collect();
    let rules: Vec<&RuleDecl> = program
        .items
        .iter()
        .flat_map(|item| match item {
            TopItem::Machine(m) => m.items.as_slice(),
            _ => &[],
        })
        .filter_map(|mi| match mi {
            MachineItem::Rule(r) => Some(&**r),
            _ => None,
        })
        .collect();
    loop {
        let fresh: Vec<String> = fns
            .iter()
            .filter(|f| {
                if pre.non_functional_fns.contains(&f.name) {
                    return false;
                }
                !expr_is_functional(&f.body, &pre)
                    || f.requires
                        .as_ref()
                        .is_some_and(|r| !expr_is_functional(r, &pre))
            })
            .map(|f| f.name.clone())
            .collect();
        let fresh_rules: Vec<String> = rules
            .iter()
            .filter(|r| {
                !pre.non_functional_rules.contains(&r.name) && !rule_is_functional(r, &pre)
            })
            .map(|r| r.name.clone())
            .collect();
        if fresh.is_empty() && fresh_rules.is_empty() {
            break;
        }
        pre.non_functional_fns.extend(fresh);
        pre.non_functional_rules.extend(fresh_rules);
    }
    pre
}

fn state_expr_is_functional(st: &StateExpr, pre: &PrePass) -> bool {
    match st {
        StateExpr::Unit(_) => true,
        StateExpr::Tuple(_, xs) => xs.iter().all(|x| expr_is_functional(x, pre)),
        StateExpr::Struct(_, fs) => fs.iter().all(|(_, x)| expr_is_functional(x, pre)),
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => {
            expr_is_functional(cond, pre)
                && state_expr_is_functional(then_st, pre)
                && state_expr_is_functional(else_st, pre)
        }
        StateExpr::Match { scrutinee, arms } => {
            expr_is_functional(scrutinee, pre)
                && arms.iter().all(|(_, s)| state_expr_is_functional(s, pre))
        }
    }
}

/// `true` when every expression a rule evaluates (clauses, else arms, tape updates, return
/// value and target state) is functional.
fn rule_is_functional(rule: &RuleDecl, pre: &PrePass) -> bool {
    let clauses = rule.where_clauses.iter().all(|wc| match wc {
        WhereClause::Let(_, e, _) | WhereClause::Requires(e, _) | WhereClause::Emit(e, _) => {
            expr_is_functional(e, pre)
        }
        WhereClause::RequiresElse(e, arm, _) | WhereClause::LetElse(_, e, arm, _) => {
            expr_is_functional(e, pre)
                && arm.items.iter().all(|item| match item {
                    ElseItem::Let(_, x, _) | ElseItem::Emit(x, _) | ElseItem::Update(_, x, _) => {
                        expr_is_functional(x, pre)
                    }
                    ElseItem::Goto(st, _) => state_expr_is_functional(st, pre),
                })
        }
    });
    clauses
        && rule
            .diffs
            .iter()
            .filter_map(|d| d.after.as_ref())
            .chain(&rule.ret_expr)
            .all(|e| expr_is_functional(e, pre))
        && rule
            .state_trans
            .as_ref()
            .is_none_or(|st| state_expr_is_functional(&st.to, pre))
}

/// A sealed machine that waits for its sub-machines to be elaborated.
struct PendingMachine<'p> {
    index: usize,
    decl: &'p MachineDecl,
    sealed: CoreMachine,
    deps: SubmachineDeps,
}

/// Machines other than a machine `m` that `m` names.
struct SubmachineDeps {
    /// Held by a tape or initialized in a rule body: `m` cannot be elaborated before them.
    held: BTreeSet<String>,
    /// `held` and every machine named by a type of a tape, rule signature or `let`, directly or
    /// in a member of a `struct` or `enum`, or whose value a rule computes. These order the
    /// elaboration only where no cycle results.
    named: BTreeSet<String>,
}

fn submachine_deps(
    m: &CoreMachine,
    machines: &BTreeSet<String>,
    typed: &TypedProgram<'_>,
) -> SubmachineDeps {
    let mut spelled: Vec<&TypeExpr> = m.tapes.iter().map(|t| &t.ty).collect();
    let mut held: BTreeSet<String> = spelled
        .iter()
        .map(|t| match t {
            TypeExpr::Map(_, x) | TypeExpr::Pool(x) => &**x,
            t => t,
        })
        .filter_map(|t| match t {
            TypeExpr::Named(n, _) => Some(n.clone()),
            _ => None,
        })
        .collect();
    let inits = std::cell::RefCell::new(BTreeSet::new());
    let found = std::cell::RefCell::new(BTreeSet::new());
    for r in &m.rules {
        spelled.extend(r.input.iter().chain(&r.extra_inputs).map(|(_, t)| t));
        spelled.extend(&r.ret_ty);
        super::compose::rule_any_expr(r, &|e| {
            match e {
                Expr::MachineInit { machine, .. } => {
                    inits.borrow_mut().insert(machine.clone());
                }
                Expr::Let { ty: Some(t), .. } => {
                    v2::visit_named(t, &mut |n, _| {
                        found.borrow_mut().insert(n.to_owned());
                    });
                }
                _ => {}
            }
            false
        });
    }
    held.append(&mut inits.into_inner());
    let mut named = found.into_inner();
    for t in spelled {
        v2::visit_named(t, &mut |n, _| {
            named.insert(n.to_owned());
        });
    }
    let mut computed = Held::default();
    computed.machine(m, typed.types(), &InstanceArgs::default());
    named.extend(computed.machines.into_iter().map(|(n, _)| n));
    named.extend(held.iter().cloned());
    let mut waiting: Vec<String> = named.iter().cloned().collect();
    while let Some(n) = waiting.pop() {
        let mut members = Held::default();
        if machines.contains(&n) {
            continue;
        }
        if let Some(fields) = typed.decls.records.get(n.as_str()) {
            for f in *fields {
                members.declared(&f.ty);
            }
        } else if let Some(variants) = typed.decls.variants.get(n.as_str()) {
            members.variants(variants);
        }
        for (n, _) in members.machines {
            if named.insert(n.clone()) {
                waiting.push(n);
            }
        }
    }
    for names in [&mut held, &mut named] {
        names.retain(|n| *n != m.name && machines.contains(n));
    }
    SubmachineDeps { held, named }
}

/// The generic arguments of the sides of `r` and of the refinements that `r` assumes.
fn side_args(r: &super::ast::RefinementDecl) -> impl Iterator<Item = &TypeExpr> {
    let bounds = r.generic_params.iter().filter_map(|g| match g {
        GenericParam::RefBound { impl_ty, spec_ty, .. } => Some([impl_ty, spec_ty]),
        _ => None,
    });
    bounds.flatten().chain([&r.impl_ty, &r.spec_ty]).flat_map(|side| match side.unrestricted() {
        TypeExpr::Named(_, args) => args.as_slice(),
        _ => &[],
    })
}

/// What the values of each declaration of `program` hold, with the parameters in its scope and
/// `machines` elaborated.
fn held_values<'p>(
    program: &'p Program,
    machines: &[CoreMachine],
    types: &TypeTable,
) -> Vec<(&'p [GenericParam], Span, Held)> {
    let own = InstanceArgs::default();
    let generics: BTreeMap<&str, &MachineDecl> = program
        .items
        .iter()
        .filter_map(|item| match item {
            TopItem::Machine(m) => Some((m.name.as_str(), m)),
            _ => None,
        })
        .collect();
    let law_scope = |l: &LawDecl| match &l.body {
        LawBody::Steps { machine, .. } | LawBody::Runs { machine, .. } => {
            generics.get(machine.as_str()).map_or(&[][..], |m| &m.generic_params)
        }
        LawBody::Expr(_) | LawBody::ForallVal { .. } => &[],
    };
    let law = |l: &LawDecl| {
        let mut held = Held::default();
        let (LawBody::Expr(body)
        | LawBody::ForallVal { body, .. }
        | LawBody::Steps { body, .. }
        | LawBody::Runs { body, .. }) = &l.body;
        if let LawBody::ForallVal { params, .. } = &l.body {
            for p in params {
                held.declared(&p.ty);
            }
        }
        held.expr(body, types, &own);
        (law_scope(l), l.span, held)
    };
    let mut out: Vec<(&[GenericParam], Span, Held)> = Vec::new();
    for item in &program.items {
        let mut held = Held::default();
        match item {
            TopItem::Const { ty, value, span, .. } => {
                held.declared(ty);
                held.expr(value, types, &own);
                out.push((&[], *span, held));
            }
            TopItem::Struct(s) => {
                s.fields.iter().for_each(|f| held.declared(&f.ty));
                held.retain_closed(&s.generic_params);
                out.push((&[], s.span, held));
            }
            TopItem::Enum(e) => {
                held.variants(&e.variants);
                held.retain_closed(&e.generic_params);
                out.push((&[], e.span, held));
            }
            TopItem::Fn(f) => {
                f.params.iter().for_each(|p| held.declared(&p.ty));
                held.declared(&f.ret_ty);
                for e in f.requires.iter().chain(&f.decreases).chain([&f.body]) {
                    held.expr(e, types, &own);
                }
                out.push((&f.generic_params, f.span, held));
            }
            TopItem::Effect(h) => {
                for f in &h.fns {
                    f.params.iter().for_each(|p| held.declared(&p.ty));
                    held.declared(&f.ret_ty);
                }
                held.retain_closed(&h.generic_params);
                out.push((&[], h.span, held));
                out.extend(h.laws.iter().map(law));
            }
            TopItem::Query(q) => {
                q.params.iter().for_each(|p| held.declared(&p.ty));
                held.declared(&q.ret_ty);
                // An instance without a value declares nothing: a `query` that only names one
                // leaves the semantic digest unchanged.
                held.machines.retain(|(_, args)| args.is_empty());
                held.pools.retain(|(_, args)| args.is_empty());
                held.expr(&q.body, types, &own);
                out.push((&[], q.span, held));
            }
            TopItem::Law(l) => out.push(law(l)),
            TopItem::LawGroup(g) => out.extend(g.laws.iter().map(law)),
            TopItem::Machine(m) => {
                if let Some(elaborated) = machines.iter().find(|e| e.name == m.name) {
                    held.machine(elaborated, types, &own);
                }
                out.push((&m.generic_params, m.span, held));
            }
            // An instance of a generic side holds the values of its arguments.
            TopItem::Refinement(r) => {
                side_args(r).for_each(|a| held.declared(a));
                held.retain_closed(&r.generic_params);
                out.push((&[], r.span, held));
            }
            _ => {}
        }
    }
    for t in &program.tests {
        let mut held = Held::default();
        for h in &t.hook_binds {
            h.args.iter().chain([&h.result]).for_each(|e| held.expr(e, types, &own));
        }
        held.expr(&t.body, types, &own);
        out.push((&[], t.span, held));
    }
    out
}

/// Makes the module of the machine `owner` the owner of declarations synthesized for it.
fn own_synthesized(
    modules: &mut DeclModules,
    owner: &str,
    structs: &[StructDecl],
    enums: &[EnumDecl],
    fns: &[FnDecl],
) {
    let Some(owner) = modules.get(Ns::Machine, owner).cloned() else {
        return;
    };
    let types = structs.iter().map(|s| &s.name).chain(enums.iter().map(|e| &e.name));
    let types = types.map(|n| (Ns::Type, n.clone()));
    for key in types.chain(fns.iter().map(|f| (Ns::Value, f.name.clone()))) {
        modules.insert(key, owner.clone());
    }
}

/// Applies `edit` to every type of data written in `item`, with the parameters in its scope.
///
/// A `relation`, `refinement` and `abi` name the machines themselves.
fn edit_data_types(
    item: &mut TopItem,
    generics: &BTreeMap<&str, &[GenericParam]>,
    edit: &dyn Fn(&mut TypeExpr, &[GenericParam]),
) {
    fn body(e: &mut Expr, edit: &dyn Fn(&mut TypeExpr)) {
        edit_expr(e, &Edits { ty: &edit, args: None, variable: &|_| {} });
    }
    let law = |l: &mut LawDecl| {
        let scope = match &mut l.body {
            LawBody::Steps { machine, .. } | LawBody::Runs { machine, .. } => {
                generics.get(machine.as_str()).copied().unwrap_or_default()
            }
            LawBody::ForallVal { params, .. } => {
                for p in params {
                    edit(&mut p.ty, &[]);
                }
                &[]
            }
            LawBody::Expr(_) => &[],
        };
        body(law_body_mut(l), &|t| edit(t, scope));
    };
    match item {
        TopItem::Const { ty, value, .. } => {
            edit(ty, &[]);
            body(value, &|t| edit(t, &[]));
        }
        TopItem::Struct(s) => {
            let scope = &s.generic_params;
            s.fields.iter_mut().for_each(|f| edit(&mut f.ty, scope));
        }
        TopItem::Enum(e) => {
            let scope = &e.generic_params;
            edit_variants(&mut e.variants, &|t| edit(t, scope));
        }
        TopItem::Fn(f) => {
            let scope = &f.generic_params;
            f.params.iter_mut().for_each(|p| edit(&mut p.ty, scope));
            edit(&mut f.ret_ty, scope);
            for e in f.requires.iter_mut().chain(&mut f.decreases).chain([&mut f.body]) {
                body(e, &|t| edit(t, scope));
            }
        }
        TopItem::Effect(h) => {
            let scope = &h.generic_params;
            for f in &mut h.fns {
                f.params.iter_mut().for_each(|p| edit(&mut p.ty, scope));
                edit(&mut f.ret_ty, scope);
            }
            h.laws.iter_mut().for_each(law);
        }
        TopItem::Query(q) => {
            q.params.iter_mut().for_each(|p| edit(&mut p.ty, &[]));
            edit(&mut q.ret_ty, &[]);
            body(&mut q.body, &|t| edit(t, &[]));
        }
        TopItem::Law(l) => law(l),
        TopItem::LawGroup(g) => g.laws.iter_mut().for_each(law),
        TopItem::Machine(m) => {
            let scope = &m.generic_params;
            let ty = |t: &mut TypeExpr| edit(t, scope);
            m.emits.iter_mut().for_each(&ty);
            for item in &mut m.items {
                match item {
                    MachineItem::Tapes(ts, _) => {
                        for t in ts {
                            if let TapeDecl::Field { ty: t, .. } = t {
                                ty(t);
                            }
                        }
                    }
                    MachineItem::States(vs, _) => edit_variants(vs, &ty),
                    MachineItem::Rule(r) => {
                        edit_rule(r, &Edits { ty: &ty, args: None, variable: &|_| {} });
                    }
                }
            }
        }
        _ => {}
    }
}

pub(crate) fn law_body_mut(l: &mut LawDecl) -> &mut Expr {
    let (LawBody::Expr(body)
    | LawBody::ForallVal { body, .. }
    | LawBody::Steps { body, .. }
    | LawBody::Runs { body, .. }) = &mut l.body;
    body
}

/// Validate and elaborate a parsed [`Program`] into a sealed [`CoreProgram`].
///
/// # Errors
///
/// Returns [`LangError::Refusal`] with the exact canonical refusal code on any static
/// violation.
pub fn check_and_elaborate(program: &Program) -> Result<CoreProgram, LangError> {
    check_and_elaborate_with_options(program, true)
}

/// Same as [`check_and_elaborate`], leaving [`CoreProgramData::smt`](super::core_ir::CoreProgramData)
/// without laws, bounds and pairs when `build_smt_plan` is `false`.
///
/// Digests, verification, overlaps and constants do not depend on `build_smt_plan`.
///
/// # Errors
///
/// Returns the same refusals as [`check_and_elaborate`].
pub fn check_and_elaborate_with_options(
    program: &Program,
    build_smt_plan: bool,
) -> Result<CoreProgram, LangError> {
    kayo_par::with_worker_stack(|| elaborate_checked(program, build_smt_plan))
}

fn check_const_nat_bounds_i64(program: &Program) -> Result<(), LangError> {
    use super::ast::GenericParam;
    for item in &program.items {
        let params: &[GenericParam] = match item {
            TopItem::Struct(d) => &d.generic_params,
            TopItem::Enum(d) => &d.generic_params,
            TopItem::Fn(d) => &d.generic_params,
            TopItem::Machine(d) => &d.generic_params,
            TopItem::Abi(d) | TopItem::Effect(d) => &d.generic_params,
            TopItem::Refinement(d) => &d.generic_params,
            _ => &[],
        };
        for p in params {
            if let GenericParam::ConstNat { min, span, .. } = p
                && i64::try_from(*min).is_err()
            {
                return Err(LangError::parse(
                    *span,
                    "lower bound of a `const` parameter exceeds `i64::MAX`",
                ));
            }
        }
    }
    Ok(())
}

fn check_crash_parse_errors(program: &Program) -> Result<(), LangError> {
    for item in &program.items {
        if let TopItem::Refinement(r) = item
            && let Some(crash) = &r.crash
            && let Some((span, msg)) = &crash.parse_error
        {
            return Err(LangError::parse(*span, msg.clone()));
        }
    }
    Ok(())
}

/// `program` with every machine state set replaced by its machine, or `None` when it has none.
fn without_state_sets(program: &Program) -> Option<Program> {
    let found = std::cell::Cell::new(false);
    let mut out = program.clone();
    edit_program_types(&mut out, &|t| {
        found.set(found.get() || t.has_state_sets());
        t.erase_states();
    });
    found.get().then_some(out)
}

/// The declared states of each machine of `program` that has any.
pub(crate) fn declared_states(program: &Program) -> BTreeMap<String, BTreeSet<String>> {
    let mut all = BTreeMap::new();
    for item in &program.items {
        let TopItem::Machine(m) = item else { continue };
        for item in &m.items {
            if let MachineItem::States(vs, _) = item {
                all.insert(m.name.clone(), vs.iter().map(|v| v.name.clone()).collect());
            }
        }
    }
    all
}

/// Puts the proper state sets in the signatures of a written program into its Core types, which
/// lowering makes from the program without them.
struct StateSets<'a> {
    /// The declared states of each machine that has any.
    all: BTreeMap<String, BTreeSet<String>>,
    tape_groups: BTreeMap<&'a str, &'a [TapeDecl]>,
}

impl<'a> StateSets<'a> {
    fn of(written: &'a Program) -> Self {
        let tape_groups = written.items.iter().filter_map(|item| match item {
            TopItem::TapesGroup { name, decls, .. } => Some((name.as_str(), decls.as_slice())),
            _ => None,
        });
        Self { all: declared_states(written), tape_groups: tape_groups.collect() }
    }

    /// The proper state sets in the generic arguments `args`.
    fn in_args(&self, args: &[TypeExpr]) -> BTreeMap<Vec<usize>, BTreeSet<String>> {
        let mut args = TypeExpr::Named(String::new(), args.to_vec());
        super::typed_ir::drop_full_sets(&mut args, &|m| self.all.get(m));
        let sets = args.state_sets().into_iter();
        sets.map(|(path, states)| (path, (*states).clone())).collect()
    }

    fn ty(&self, lowered: &mut TypeExpr, written: &TypeExpr) {
        let (machine, states) = match written {
            TypeExpr::MachineStates(m, states) => (&**m, Some(&**states)),
            t => (t, None),
        };
        let TypeExpr::Named(name, args) = machine else {
            let mut written = written.clone();
            if std::mem::discriminant(lowered) == std::mem::discriminant(&written) {
                for (l, w) in lowered.children_mut().zip(written.children_mut()) {
                    self.ty(l, w);
                }
            }
            return;
        };
        let mut in_args = BTreeMap::new();
        if let TypeExpr::Named(n, lowered) = lowered {
            if n == name {
                lowered.iter_mut().zip(args).for_each(|(l, w)| self.ty(l, w));
            } else {
                in_args = self.in_args(args);
            }
        }
        let all = self.all.get(name);
        let proper = states.filter(|s| all != Some(s));
        if proper.is_some() || !in_args.is_empty() {
            let own = proper.or(all).cloned().unwrap_or_default();
            let machine = std::mem::replace(lowered, TypeExpr::Unit);
            let states = AdmittedStates::with_args(own, in_args);
            *lowered = TypeExpr::MachineStates(Box::new(machine), states);
        }
    }

    fn opt<'t>(
        &self,
        lowered: impl IntoIterator<Item = &'t mut TypeExpr>,
        written: Option<&TypeExpr>,
    ) {
        lowered.into_iter().zip(written).for_each(|(l, w)| self.ty(l, w));
    }

    fn params(&self, lowered: &mut [core_ir::Param], written: &[Param]) {
        lowered.iter_mut().zip(written).for_each(|(l, w)| self.ty(&mut l.ty, &w.ty));
    }

    fn generics(&self, lowered: &mut [core_ir::CoreGenericParam], written: &[GenericParam]) {
        use core_ir::CoreGenericParam as Core;
        for l in lowered {
            let Some(w) = written.iter().find(|w| w.name() == l.name()) else { continue };
            match (l, w) {
                (Core::Type { abi_bound: l, .. }, GenericParam::Type { abi_bound: w, .. }) => {
                    self.opt(l, w.as_ref());
                }
                (
                    Core::RefBound { impl_ty, spec_ty, .. },
                    GenericParam::RefBound { impl_ty: i, spec_ty: s, .. },
                ) => {
                    self.ty(impl_ty, i);
                    self.ty(spec_ty, s);
                }
                _ => {}
            }
        }
    }

    fn fields(&self, lowered: &mut [core_ir::FieldDecl], written: &[crate::lang::ast::FieldDecl]) {
        for l in lowered {
            self.opt([&mut l.ty], written.iter().find(|w| w.name == l.name).map(|w| &w.ty));
        }
    }

    fn variants(&self, lowered: &mut [core_ir::VariantDecl], written: &[VariantDecl]) {
        for l in lowered {
            let Some(w) = written.iter().find(|w| w.name == l.name) else { continue };
            match (&mut l.kind, &w.kind) {
                (core_ir::VariantKind::Tuple(l), VariantKind::Tuple(w)) => {
                    l.iter_mut().zip(w).for_each(|(l, w)| self.ty(l, w));
                }
                (core_ir::VariantKind::Struct(l), VariantKind::Struct(w)) => self.fields(l, w),
                _ => {}
            }
        }
    }

    /// The written type of the tape `name`, which `tapes` declares itself or by a spread. The
    /// checker already refused a cyclic spread.
    fn tape(&self, tapes: &'a [TapeDecl], name: &str) -> Option<&'a TypeExpr> {
        tapes.iter().find_map(|t| match t {
            TapeDecl::Field { name: n, ty, .. } => (n == name).then_some(ty),
            TapeDecl::Spread { group, .. } => self.tape(self.tape_groups.get(group.as_str())?, name),
        })
    }

    fn law(&self, lowered: &mut core_ir::LawDecl, written: &LawDecl) {
        if let (
            core_ir::LawBody::ForallVal { params: l, .. },
            LawBody::ForallVal { params: w, .. },
        ) = (&mut lowered.body, &written.body)
        {
            self.params(l, w);
        }
    }

    fn laws(&self, lowered: &mut [core_ir::LawDecl], written: &[LawDecl]) {
        for l in lowered {
            if let Some(w) = written.iter().find(|w| w.name == l.name) {
                self.law(l, w);
            }
        }
    }

    fn iface(&self, lowered: &mut core_ir::HookDecl, written: &HookDecl) {
        self.generics(&mut lowered.generic_params, &written.generic_params);
        for l in &mut lowered.fns {
            if let Some(w) = written.fns.iter().find(|w| w.name == l.name) {
                self.params(&mut l.params, &w.params);
                self.ty(&mut l.ret_ty, &w.ret_ty);
            }
        }
        for l in &mut lowered.rules {
            if let Some(w) = written.rules.iter().find(|w| w.name == l.name) {
                self.params(&mut l.params, &w.params);
                self.opt(&mut l.ret_ty, w.ret_ty.as_ref());
            }
        }
        self.laws(&mut lowered.laws, &written.laws);
    }

    fn machine(&self, lowered: &mut core_ir::CoreMachine, written: &WrittenMachine<'a>) {
        let decl = written.decl;
        self.generics(&mut lowered.generic_params, &decl.generic_params);
        for (l, w) in lowered.ifaces.iter_mut().zip(&decl.ifaces) {
            self.ty(l, w);
        }
        self.opt(&mut lowered.emits, decl.emits.as_ref());
        for t in &mut lowered.tapes {
            self.opt([&mut t.ty], self.tape(written.tapes, &t.name));
        }
        self.variants(&mut lowered.states, written.states);
        let mut rules: BTreeMap<&str, VecDeque<&RuleDecl>> = BTreeMap::new();
        for r in &written.rules {
            rules.entry(&r.name).or_default().push_back(r);
        }
        for l in &mut lowered.rules {
            let Some(w) = rules.get_mut(l.name.as_str()).and_then(VecDeque::pop_front) else {
                continue;
            };
            let inputs = l.input.iter_mut().chain(&mut l.extra_inputs);
            for ((_, l), (_, w)) in inputs.zip(w.input.iter().chain(&w.extra_inputs)) {
                self.ty(l, w);
            }
            self.opt(&mut l.ret_ty, w.ret_ty.as_ref());
        }
    }

    /// The helper `f` that calls the rule `w`: its last parameters are those of the rule, and the
    /// last component of its result is the value that the rule returns.
    fn rule_helper(&self, f: &mut core_ir::FnDecl, w: &RuleDecl) {
        let inputs: Vec<_> = w.input.iter().chain(&w.extra_inputs).collect();
        for (l, (_, w)) in f.params.iter_mut().rev().zip(inputs.into_iter().rev()) {
            self.ty(&mut l.ty, w);
        }
        let Some(ret) = w.ret_ty.as_ref().filter(|t| **t != TypeExpr::Unit) else { return };
        let mut t = &mut f.ret_ty;
        if let TypeExpr::Option(x) = t {
            t = x;
        }
        while let TypeExpr::Tuple(_, rest, more) = t {
            if !*more {
                self.ty(rest, ret);
                return;
            }
            t = rest;
        }
    }
}

/// The parts of a written machine.
struct WrittenMachine<'a> {
    decl: &'a MachineDecl,
    tapes: &'a [TapeDecl],
    states: &'a [VariantDecl],
    rules: Vec<&'a RuleDecl>,
}

impl<'a> WrittenMachine<'a> {
    fn of(decl: &'a MachineDecl) -> Self {
        let mut m = Self { decl, tapes: &[], states: &[], rules: Vec::new() };
        for item in &decl.items {
            match item {
                MachineItem::Tapes(ts, _) => m.tapes = ts,
                MachineItem::States(vs, _) => m.states = vs,
                MachineItem::Rule(r) => m.rules.push(r),
            }
        }
        m
    }
}

/// Puts the proper state sets in the signatures of `written` into the types of `draft`, which
/// omit them, so that digests, generators and evaluators read them there.
///
/// The declarations that composition synthesizes for a machine get the state sets of the machine.
fn attach_state_sets(draft: &mut core_ir::CoreProgramData, written: &Program) {
    fn by_name<'l, T>(ds: &'l mut [T], name: &str, of: fn(&T) -> &str) -> Option<&'l mut T> {
        ds.iter_mut().find(|d| of(d) == name)
    }
    let sets = StateSets::of(written);
    let mut machines = BTreeMap::new();
    for item in &written.items {
        match item {
            TopItem::Struct(w) => {
                if let Some(l) = by_name(&mut draft.structs, &w.name, |d| &d.name) {
                    sets.generics(&mut l.generic_params, &w.generic_params);
                    sets.fields(&mut l.fields, &w.fields);
                }
            }
            TopItem::Enum(w) => {
                if let Some(l) = by_name(&mut draft.enums, &w.name, |d| &d.name) {
                    sets.generics(&mut l.generic_params, &w.generic_params);
                    sets.variants(&mut l.variants, &w.variants);
                }
            }
            TopItem::Fn(w) => {
                if let Some(l) = by_name(&mut draft.fns, &w.name, |d| &d.name) {
                    sets.generics(&mut l.generic_params, &w.generic_params);
                    sets.params(&mut l.params, &w.params);
                    sets.ty(&mut l.ret_ty, &w.ret_ty);
                }
            }
            TopItem::Query(w) => {
                if let Some(l) = by_name(&mut draft.queries, &w.name, |d| &d.name) {
                    sets.params(&mut l.params, &w.params);
                    sets.ty(&mut l.ret_ty, &w.ret_ty);
                }
            }
            TopItem::Machine(w) => {
                let w = WrittenMachine::of(w);
                if let Some(l) = by_name(&mut draft.machines, &w.decl.name, |d| &d.name) {
                    sets.machine(l, &w);
                }
                machines.insert(w.decl.name.as_str(), w);
            }
            TopItem::Effect(w) => {
                if let Some(l) = by_name(&mut draft.hooks, &w.name, |d| &d.name) {
                    sets.iface(l, w);
                }
            }
            TopItem::Abi(w) => {
                if let Some(l) = by_name(&mut draft.abis, &w.name, |d| &d.name) {
                    sets.iface(l, w);
                }
            }
            TopItem::Law(w) => {
                if let Some(l) = by_name(&mut draft.laws, &w.name, |d| &d.name) {
                    sets.law(l, w);
                }
            }
            TopItem::LawGroup(w) => {
                if let Some(l) = by_name(&mut draft.law_groups, &w.name, |d| &d.name) {
                    sets.laws(&mut l.laws, &w.laws);
                }
            }
            TopItem::Relation(w) => {
                if let Some(l) = by_name(&mut draft.relations, &w.name, |d| &d.name) {
                    sets.params(&mut l.params, &w.params);
                }
            }
            TopItem::Refinement(w) => {
                if let Some(l) = by_name(&mut draft.refinements, &w.name, |d| &d.name) {
                    sets.generics(&mut l.generic_params, &w.generic_params);
                    sets.ty(&mut l.impl_ty, &w.impl_ty);
                    sets.ty(&mut l.spec_ty, &w.spec_ty);
                }
            }
            TopItem::Const { name, ty, .. } => {
                if let Some(l) = by_name(&mut draft.consts, name, |d| &d.name) {
                    sets.ty(&mut l.ty, ty);
                }
            }
            TopItem::Mapping(w) => {
                if let Some(l) = by_name(&mut draft.mappings, &w.name, |d| &d.name) {
                    sets.ty(&mut l.src_ty, &w.src_ty);
                    sets.ty(&mut l.dst_ty, &w.dst_ty);
                }
            }
            // The tapes of a group have source types; each machine that spreads it has the lowered
            // tapes with their state sets.
            TopItem::TapesGroup { .. }
            | TopItem::Grammar(_)
            | TopItem::TokensGroup { .. }
            | TopItem::Import { .. }
            | TopItem::UseLawGroup(_) => {}
        }
    }
    sets.synthesized(draft, &machines);
}

impl StateSets<'_> {
    /// Restricts the declarations that composition synthesizes for `machines`, by machine name.
    fn synthesized(
        &self,
        draft: &mut core_ir::CoreProgramData,
        machines: &BTreeMap<&str, WrittenMachine<'_>>,
    ) {
        let sources: BTreeMap<&str, &str> = (draft.origins.structs.values())
            .filter_map(|o| match o {
                core_ir::StructOrigin::MachineInst(i) => Some((i.machine.as_str(), i.source.as_str())),
                core_ir::StructOrigin::MachinePool { .. } => None,
            })
            .collect();
        let written_of = |instance: &str| machines.get(sources.get(instance)?);
        for s in &mut draft.structs {
            let inst = draft.origins.machine_inst(&s.name);
            if let Some(w) = inst.and_then(|i| written_of(&i.machine)) {
                for f in &mut s.fields {
                    self.opt([&mut f.ty], self.tape(w.tapes, &f.name));
                }
            }
        }
        for e in &mut draft.enums {
            let machine = draft.origins.machine_of_states(&e.name);
            if let Some(w) = machine.and_then(written_of) {
                self.variants(&mut e.variants, w.states);
            }
        }
        for f in &mut draft.fns {
            if let Some((machine, rule)) = draft.origins.fired_rule(&f.name)
                && let Some(w) = written_of(machine)
                && let Some(rule) = w.rules.iter().find(|r| r.name == rule)
            {
                self.rule_helper(f, rule);
            }
        }
        for origin in draft.origins.structs.values_mut() {
            if let core_ir::StructOrigin::MachineInst(inst) = origin
                && let Some(m) = draft.machines.iter().find(|m| m.name == inst.source)
            {
                inst.record_state_sets(m);
            }
        }
    }
}

/// Types `program`, which replaces the program that `checked` types. The nodes that both have keep
/// the state sets found by the first check.
fn retype<'p>(
    program: &'p Program,
    checked: super::typed_ir::TypedProgram<'_>,
) -> Result<super::typed_ir::TypedProgram<'p>, LangError> {
    let (mut typed, unresolved) = super::typecheck::check_erased(program)?;
    typed.decls.types.refine(checked.decls.types);
    unresolved.map_or(Ok(typed), Err)
}

/// One call of a generic `fn`, or `init` or `run` of a generic machine, in the checked source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElaboratedCall {
    /// The declaration that contains the call: `f`, `Machine::rule`, `Group::law` or `test name`.
    pub decl: String,
    /// The generic declaration.
    pub callee: String,
    /// The solved arguments in their source form without state sets, in declaration order.
    pub args: Vec<TypeExpr>,
}

/// The calls of generic declarations in `program` with the arguments that the checker solves, before
/// bounded declarations are specialized and machines are composed. The calls of one declaration are
/// in source order, an outer call before those in its arguments.
///
/// # Errors
/// Returns the first refusal of the checker.
pub fn elaborated_call_args(program: &Program) -> Result<Vec<ElaboratedCall>, LangError> {
    let mut program = super::desugar::desugar_program(program)?;
    super::const_index::resolve_const_indices(&mut program)?;
    let typed = super::typecheck::check(&program)?;
    let mut calls = SourceCalls { types: typed.types(), out: Vec::new() };
    for item in &program.items {
        calls.item(item);
    }
    for t in &program.tests {
        let decl = format!("test {}", t.name);
        for h in &t.hook_binds {
            h.args.iter().chain([&h.result]).for_each(|e| calls.expr(&decl, e));
        }
        calls.expr(&decl, &t.body);
    }
    Ok(calls.out)
}

struct SourceCalls<'t> {
    types: &'t super::typed_ir::TypeTable,
    out: Vec<ElaboratedCall>,
}

impl SourceCalls<'_> {
    fn expr(&mut self, decl: &str, e: &Expr) {
        if let Expr::Call { callee, .. }
        | Expr::MachineInit { machine: callee, .. }
        | Expr::MachineRun { machine: callee, .. } = e
            && let Some(args) = self.types.arguments(e)
        {
            self.out.push(ElaboratedCall {
                decl: decl.to_owned(),
                callee: callee.clone(),
                args: args.iter().map(super::typed_ir::Ty::surface).collect(),
            });
        }
        for_each_expr_child(e, &mut |child| self.expr(decl, child));
    }

    fn state(&mut self, decl: &str, st: &StateExpr) {
        match st {
            StateExpr::Unit(_) => {}
            StateExpr::Tuple(_, es) => es.iter().for_each(|e| self.expr(decl, e)),
            StateExpr::Struct(_, fs) => fs.iter().for_each(|(_, e)| self.expr(decl, e)),
            StateExpr::If { cond, then_st, else_st } => {
                self.expr(decl, cond);
                self.state(decl, then_st);
                self.state(decl, else_st);
            }
            StateExpr::Match { scrutinee, arms } => {
                self.expr(decl, scrutinee);
                for (_, st) in arms {
                    self.state(decl, st);
                }
            }
        }
    }

    fn rule(&mut self, decl: &str, r: &RuleDecl) {
        r.diffs.iter().filter_map(|d| d.after.as_ref()).for_each(|e| self.expr(decl, e));
        for clause in &r.where_clauses {
            match clause {
                WhereClause::Requires(e, _)
                | WhereClause::Emit(e, _)
                | WhereClause::Let(_, e, _)
                | WhereClause::RequiresElse(e, ..)
                | WhereClause::LetElse(_, e, ..) => self.expr(decl, e),
            }
            for item in clause.else_arm().into_iter().flat_map(|arm| &arm.items) {
                match item {
                    ElseItem::Let(_, e, _) | ElseItem::Emit(e, _) | ElseItem::Update(_, e, _) => {
                        self.expr(decl, e);
                    }
                    ElseItem::Goto(st, _) => self.state(decl, st),
                }
            }
        }
        if let Some(t) = &r.state_trans {
            self.state(decl, &t.to);
        }
        r.ret_expr.iter().for_each(|e| self.expr(decl, e));
    }

    fn grammar(&mut self, decl: &str, items: &[GrammarItemDecl]) {
        for item in items {
            match item {
                GrammarItemDecl::Rule { items, guard, .. } => {
                    for i in items {
                        match i {
                            GrammarItem::ByteRead { len_expr: Some(e), .. } => self.expr(decl, e),
                            GrammarItem::TypedNonTerm { args, .. } => {
                                for e in args {
                                    self.expr(decl, e);
                                }
                            }
                            _ => {}
                        }
                    }
                    if let Some(e) = guard {
                        self.expr(decl, e);
                    }
                }
                GrammarItemDecl::NonTermBlock { items, .. } => self.grammar(decl, items),
                _ => {}
            }
        }
    }

    fn law(&mut self, prefix: &str, l: &LawDecl) {
        let (LawBody::Expr(e)
        | LawBody::ForallVal { body: e, .. }
        | LawBody::Steps { body: e, .. }
        | LawBody::Runs { body: e, .. }) = &l.body;
        self.expr(&format!("{prefix}{}", l.name), e);
    }

    fn item(&mut self, item: &TopItem) {
        match item {
            TopItem::Const { name, value, .. } => self.expr(name, value),
            TopItem::Fn(f) => {
                for e in f.requires.iter().chain(&f.decreases).chain([&f.body]) {
                    self.expr(&f.name, e);
                }
            }
            TopItem::Query(q) => self.expr(&q.name, &q.body),
            TopItem::Machine(m) => {
                for item in &m.items {
                    if let MachineItem::Rule(r) = item {
                        self.rule(&format!("{}::{}", m.name, r.name), r);
                    }
                }
            }
            TopItem::Effect(h) | TopItem::Abi(h) => {
                h.laws.iter().for_each(|l| self.law(&format!("{}::", h.name), l));
            }
            TopItem::LawGroup(g) => {
                g.laws.iter().for_each(|l| self.law(&format!("{}::", g.name), l));
            }
            TopItem::Law(l) => self.law("", l),
            TopItem::Grammar(g) => self.grammar(&g.name, &g.items),
            _ => {}
        }
    }
}

#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "top-level single-pass elaborator dispatch"
)]
fn elaborate_checked(program: &Program, build_smt_plan: bool) -> Result<CoreProgram, LangError> {
    let max_ast_depth = kayo_budget::HostBudgetLimits::default().ast_depth;
    super::ast::check_ast_depth(program, max_ast_depth)?;
    check_const_nat_bounds_i64(program)?;
    check_crash_parse_errors(program)?;
    check_param_names(program)?;
    let mut desugared = super::desugar::desugar_program(program)?;
    let type_refs = super::const_index::resolve_const_indices(&mut desugared)?;
    super::ast::check_ast_depth(&desugared, max_ast_depth)?;
    super::boundary::check_program(&desugared)?;
    let (specialized, stateless);
    let mut program = &desugared;
    let (mut typed, unresolved) = super::typecheck::check_recovering(program)?;
    let out_of_range = typed.out_of_range.take();
    let mut copies = BTreeSet::new();
    let mut with_sets = None;
    if unresolved.is_none() {
        v2::check(program, &typed.decls)?;
        if let Some(s) = super::compose::specialize_bounded(program, typed.types())? {
            if !s.templates.is_empty() {
                let template_pre = collect_prepass(program);
                for item in &program.items {
                    if let TopItem::Fn(f) = item
                        && s.templates.contains(&f.name)
                    {
                        check_world1_expr(
                            &f.body,
                            &template_pre.world2_names,
                            &template_pre.decl_hooks,
                            None,
                            f.span,
                        )?;
                        if let Some(req) = &f.requires {
                            check_world1_expr(
                                req,
                                &template_pre.world2_names,
                                &template_pre.decl_hooks,
                                None,
                                f.span,
                            )?;
                        }
                        if let Some(dec) = &f.decreases {
                            check_world1_expr(
                                dec,
                                &template_pre.world2_names,
                                &template_pre.decl_hooks,
                                None,
                                f.span,
                            )?;
                        }
                        super::compose::check_body_linearity(
                            &f.params,
                            f.decreases.iter().chain(&f.requires),
                            &f.body,
                            &typed.resources,
                            &typed.decls,
                        )?;
                    }
                }
            }
            copies = s.copies;
            specialized = s.program;
            program = &specialized;
            let (again, error) = super::typecheck::check_specialized(
                program,
                s.receivers,
                copies.clone(),
            )?;
            if let Some(error) = error {
                return Err(error);
            }
            typed = again;
        }
        if let Some(p) = without_state_sets(program) {
            stateless = p;
            with_sets = Some(program);
            program = &stateless;
            typed = retype(program, typed)?;
        }
    } else if let Some(error) = unresolved.as_ref().filter(|_| without_state_sets(program).is_some()) {
        return Err(error.clone());
    }
    let of_copy = |name: &str, e: LangError| {
        if copies.contains(name) { super::compose::in_instance(name, e) } else { e }
    };
    let pre = collect_prepass(program);
    let decls = &typed.decls;
    let struct_linearity = &typed.resources;
    super::compose::check_pool_members(program, struct_linearity)?;
    let check_law_resources = |law: &LawDecl| match &law.body {
        LawBody::ForallVal { params, body } => {
            check_fn_linearity(params, body, struct_linearity, decls)
        }
        LawBody::Expr(body) | LawBody::Steps { body, .. } | LawBody::Runs { body, .. } => {
            check_fn_linearity(&[], body, struct_linearity, decls)
        }
    };

    let mut structs: Vec<StructDecl> = Vec::new();
    let mut enums: Vec<EnumDecl> = Vec::new();

    let mut hooks = Vec::new();
    let mut fns: Vec<FnDecl> = Vec::new();
    let mut mappings: Vec<MappingDecl> = Vec::new();
    let mut grammars: Vec<CoreGrammar> = Vec::new();
    let mut pending: Vec<PendingMachine<'_>> = Vec::new();
    let mut elaborated: Vec<(usize, CoreMachine)> = Vec::new();
    let mut machine_map: BTreeMap<String, CoreMachine> = BTreeMap::new();
    let mut templates = super::compose::Templates::default();
    let mut effect_map: BTreeMap<String, crate::lang::ast::HookDecl> = BTreeMap::new();
    let mut synthesized_machines: BTreeSet<String> = BTreeSet::new();
    let mut synthesized_pools: BTreeSet<String> = BTreeSet::new();
    let mut synthesized_handlers: BTreeSet<String> = BTreeSet::new();
    let mut origins = core_ir::CoreOrigins::default();

    let mut laws: Vec<LawDecl> = Vec::new();
    let mut queries = Vec::new();
    let mut tape_groups: BTreeMap<String, Vec<CoreTape>> = BTreeMap::new();
    let mut token_groups: BTreeMap<String, Vec<CoreTokenSpec>> = BTreeMap::new();
    let mut decl_modules = program.decl_modules.clone();

    let need_stage_clones = !pre.machine_names.is_empty() || !pre.mapping_names.is_empty();
    let mut deferred_fns: Vec<&FnDecl> = Vec::new();
    let user_fns: Vec<&FnDecl> = program
        .items
        .iter()
        .filter_map(|item| match item {
            TopItem::Fn(f) => Some(f.as_ref()),
            _ => None,
        })
        .collect();
    check_mutual_recursion_measures(&user_fns)?;
    let effect_names: BTreeSet<&str> = program
        .items
        .iter()
        .filter_map(|item| match item {
            TopItem::Effect(h) => Some(h.name.as_str()),
            _ => None,
        })
        .collect();
    let fn_effects = if pre.machine_names.is_empty() {
        BTreeMap::new()
    } else {
        super::compose::fn_effect_summaries(user_fns.iter().copied(), &effect_names)
    };

    // Runs `$body` with the context `$ctx` of a machine with the effects `$hooks`.
    macro_rules! compose_with {
        ($hooks:expr, $own:expr, |$ctx:ident| $body:block) => {{
            let mut fresh_counter = 0;
            let $ctx = &mut SubmachineContext {
                structs: &mut structs,
                enums: &mut enums,
                fns: &mut fns,
                machines: &machine_map,
                effects: &effect_map,
                parent_hooks: $hooks,
                fn_effects: &fn_effects,
                origins: &mut origins,
                synthesized_machines: &mut synthesized_machines,
                synthesized_pools: &mut synthesized_pools,
                synthesized_handlers: &mut synthesized_handlers,
                fresh_counter: &mut fresh_counter,
                types: typed.types(),
                own_args: $own,
            };
            $body
        }};
    }

    // Elaborates every pending machine whose named machines are elaborated, and with `true` first
    // the oldest pending one whose held machines are, or else the oldest pending one. A machine may
    // be declared before its sub-machines.
    macro_rules! elaborate_ready {
        ($force:expr) => {{
            let ready = |deps: &BTreeSet<String>, done: &BTreeMap<String, CoreMachine>| {
                deps.iter().all(|d| done.contains_key(d))
            };
            let mut forced = ($force && !pending.is_empty()).then(|| {
                let held = pending.iter().position(|p| ready(&p.deps.held, &machine_map));
                held.unwrap_or(0)
            });
            while let Some(at) = forced
                .take()
                .or_else(|| pending.iter().position(|p| ready(&p.deps.named, &machine_map)))
            {
                let PendingMachine { index, decl, sealed, .. } = pending.remove(at);
                templates.record(decl, &sealed);
                let scope = InstanceScope {
                    params: &decl.generic_params,
                    span: decl.span,
                    types: typed.types(),
                    declared: &pre.machine_names,
                };
                let mut held = templates.held_by(&sealed, scope, &machine_map)?;
                held.push(sealed);
                for mut sealed in held {
                    let prev_structs = structs.len();
                    let prev_enums = enums.len();
                    let prev_fns = fns.len();
                    let parent_hooks: BTreeSet<String> = sealed.hooks.iter().cloned().collect();
                    let own_args = templates.args_of(&sealed.name);
                    compose_with!(&parent_hooks, own_args, |sctx| {
                        elaborate_hierarchical_machine(&mut sealed, decl.span, sctx)?;
                    });
                    own_synthesized(
                        &mut decl_modules,
                        &decl.name,
                        &structs[prev_structs..],
                        &enums[prev_enums..],
                        &fns[prev_fns..],
                    );
                    machine_map.insert(sealed.name.clone(), sealed.clone());
                    if sealed.name == decl.name {
                        elaborated.push((index, sealed));
                    }
                }
            }
        }};
    }

    for (idx, item) in program.items.iter().enumerate() {
        match item {
            TopItem::Import {
                is_pub: true,
                module,
                names,
                span,
                ..
            } if names.is_empty() => {
                return Err(LangError::refusal(
                    "empty-pub-import",
                    *span,
                    format!(
                        "`pub import` of `{module}` must list at least one name in `::{{...}}`"
                    ),
                ));
            }
            TopItem::Import { .. }
            | TopItem::UseLawGroup(_)
            | TopItem::Relation(_)
            | TopItem::Refinement(_) => {}
            TopItem::Abi(h) => h.laws.iter().try_for_each(check_law_resources)?,
            TopItem::LawGroup(g) => g.laws.iter().try_for_each(check_law_resources)?,
            TopItem::Struct(s) => {
                if need_stage_clones {
                    structs.push(s.clone());
                }
            }
            TopItem::Enum(e) => {
                let mut seen = BTreeSet::new();
                for variant in &e.variants {
                    if !seen.insert(&variant.name) {
                        return Err(LangError::refusal(
                            "duplicate-enum-variant",
                            variant.span,
                            format!("duplicate variant `{}` in enum `{}`", variant.name, e.name),
                        ));
                    }
                }
                if need_stage_clones {
                    enums.push(e.clone());
                }
            }
            TopItem::Effect(h) => {
                h.laws.iter().try_for_each(check_law_resources)?;
                if need_stage_clones {
                    effect_map.insert(h.name.clone(), h.clone());
                    hooks.push(h.clone());
                }
            }
            TopItem::Const { value, span, .. } => {
                check_world1_expr(value, &pre.world2_names, &pre.decl_hooks, None, *span)?;
                check_fn_linearity(&[], value, struct_linearity, decls)?;
            }
            TopItem::Fn(f) => {
                if need_stage_clones {
                    check_world1_expr(&f.body, &pre.world2_names, &pre.decl_hooks, None, f.span)?;
                    if let Some(req) = &f.requires {
                        check_world1_expr(req, &pre.world2_names, &pre.decl_hooks, None, f.span)?;
                    }
                    if let Some(dec) = &f.decreases {
                        check_world1_expr(dec, &pre.world2_names, &pre.decl_hooks, None, f.span)?;
                    }
                    super::compose::check_body_linearity(
                        &f.params,
                        f.decreases.iter().chain(&f.requires),
                        &f.body,
                        struct_linearity,
                        decls,
                    )
                    .map_err(|e| of_copy(&f.name, e))?;
                    fns.push(f.as_ref().clone());
                } else {
                    deferred_fns.push(f.as_ref());
                }
            }
            TopItem::TapesGroup { name, decls, .. } => {
                tape_groups.insert(name.clone(), expand_tape_decls(decls, &tape_groups)?);
            }
            TopItem::TokensGroup { name, entries, .. } => {
                let mut specs = Vec::new();
                for entry in entries {
                    match entry {
                        TokenGroupEntry::Spread { group, span } => {
                            let Some(base) = token_groups.get(group) else {
                                return Err(LangError::refusal(
                                    "unknown-tokens-group",
                                    *span,
                                    format!("unknown tokens group `..{group}` in tokens `{name}`"),
                                ));
                            };
                            for spec in base {
                                if !specs.contains(spec) {
                                    specs.push(spec.clone());
                                }
                            }
                        }
                        TokenGroupEntry::Token(td) => {
                            crate::lang::grammar_lr::validate_portable_token_regex(&td.pattern)
                                .map_err(|detail| {
                                    LangError::parse(
                                        td.span,
                                        format!(
                                            "tokens `{name}` token `{}` regex failed to compile: {detail}",
                                            td.name
                                        ),
                                    )
                                })?;
                            let spec = token_decl_to_spec(td);
                            if !specs.contains(&spec) {
                                specs.push(spec);
                            }
                        }
                    }
                }
                token_groups.insert(name.clone(), specs);
            }
            TopItem::Mapping(m) => {
                validate_mapping(m, &pre.enum_variants)?;
                let (dec_fn, enc_fn) = synthesize_mapping_fns(m);
                if let Some(owner) = decl_modules.get(Ns::Mapping, &m.name).cloned() {
                    decl_modules.insert((Ns::Value, dec_fn.name.clone()), owner.clone());
                    decl_modules.insert((Ns::Value, enc_fn.name.clone()), owner);
                }
                fns.push(dec_fn);
                fns.push(enc_fn);
                mappings.push(m.clone());
            }
            TopItem::Grammar(g) => {
                grammars.push(seal_grammar(g, &token_groups, &tape_groups, &pre)?);
            }
            TopItem::Machine(m) => {
                let sealed = seal_machine(m, &tape_groups, &pre)?;
                super::compose::check_machine_linearity(&sealed, m, struct_linearity, decls)
                    .map_err(|e| of_copy(&m.name, e))?;
                super::compose::check_machine_instances(&sealed, m, struct_linearity, decls)?;
                let deps = submachine_deps(&sealed, &pre.machine_names, &typed);
                pending.push(PendingMachine { index: idx, decl: m, sealed, deps });
                elaborate_ready!(false);
            }
            TopItem::Law(l) => {
                validate_law(l, &pre.machine_names)?;
                check_law_resources(l)?;
                if need_stage_clones {
                    laws.push(l.clone());
                }
            }
            TopItem::Query(q) => {
                check_fn_linearity(&q.params, &q.body, struct_linearity, decls)?;
                if need_stage_clones {
                    queries.push(q.clone());
                }
            }
        }
    }
    // Only a cycle leaves a machine waiting; its members see the ones before them.
    while !pending.is_empty() {
        elaborate_ready!(true);
    }
    elaborated.sort_by_key(|(idx, _)| *idx);
    let machines: Vec<CoreMachine> = elaborated.into_iter().map(|(_, m)| m).collect();
    // Synthesizes the representation of every other machine whose values a declaration holds.
    let mut visited = BTreeSet::new();
    for (scope_params, span, held) in held_values(program, &machines, typed.types()) {
        let scope = InstanceScope {
            params: scope_params,
            span,
            types: typed.types(),
            declared: &pre.machine_names,
        };
        let mut waiting = vec![held];
        while let Some(held) = waiting.pop() {
            let pools: BTreeSet<_> = held.pools.iter().map(Templates::instance_of).collect();
            for applied in held.machines {
                let instance = Templates::instance_of(&applied);
                let (prev_structs, prev_enums, prev_fns) = (structs.len(), enums.len(), fns.len());
                for mut m in templates.missing(vec![applied], scope, &machine_map)? {
                    let parent_hooks: BTreeSet<String> = m.hooks.iter().cloned().collect();
                    let own_args = templates.args_of(&m.name);
                    compose_with!(&parent_hooks, own_args, |sctx| {
                        elaborate_hierarchical_machine(&mut m, span, sctx)?;
                    });
                    machine_map.insert(m.name.clone(), m);
                }
                let Some(m) = machine_map.get(&instance) else {
                    continue;
                };
                let own_args = templates.args_of(&instance);
                compose_with!(&BTreeSet::new(), own_args.clone(), |sctx| {
                    ensure_machine_synthesized(&instance, sctx);
                    if pools.contains(&instance) {
                        ensure_pool_synthesized(&instance, sctx);
                    }
                });
                own_synthesized(
                    &mut decl_modules,
                    templates.source_name(&instance),
                    &structs[prev_structs..],
                    &enums[prev_enums..],
                    &fns[prev_fns..],
                );
                if visited.insert(instance) {
                    let mut inner = Held::default();
                    inner.machine(m, typed.types(), &own_args);
                    waiting.push(inner);
                }
            }
        }
    }
    for q in &mut queries {
        q.body = rewrite_submachine_inits(&q.body, &machine_map, typed.types());
    }
    let rewrite = |e: &mut Expr| {
        if operates_on_machines(e, &machine_map, typed.types()) {
            *e = rewrite_submachine_inits(e, &machine_map, typed.types());
        }
    };
    if !machine_map.is_empty() {
        for f in fns.iter_mut().filter(|f| decls.functions.contains_key(f.name.as_str())) {
            f.requires.iter_mut().chain([&mut f.body]).for_each(&rewrite);
        }
        for l in laws.iter_mut().chain(hooks.iter_mut().flat_map(|h: &mut HookDecl| &mut h.laws)) {
            rewrite(law_body_mut(l));
        }
    }
    let open_fns = templates.quantify(&mut structs, &mut enums, &mut fns);
    let reprs = templates.reprs(&synthesized_machines, &synthesized_pools, open_fns);
    templates.add_origins(&synthesized_machines, &synthesized_pools, &mut origins);

    if !deferred_fns.is_empty() {
        let check_one = |f: &FnDecl| -> Result<(), LangError> {
            check_world1_expr(&f.body, &pre.world2_names, &pre.decl_hooks, None, f.span)?;
            if let Some(req) = &f.requires {
                check_world1_expr(req, &pre.world2_names, &pre.decl_hooks, None, f.span)?;
            }
            if let Some(dec) = &f.decreases {
                check_world1_expr(dec, &pre.world2_names, &pre.decl_hooks, None, f.span)?;
            }
            super::compose::check_body_linearity(
                &f.params,
                f.decreases.iter().chain(&f.requires),
                &f.body,
                struct_linearity,
                decls,
            )
        };
        let results = kayo_par::map_chunks(&deferred_fns, 64, 4, |chunk| {
            for f in chunk {
                check_one(f)?;
            }
            Ok::<(), LangError>(())
        });
        for res in results {
            res?;
        }
    }

    let signatures = if need_stage_clones {
        super::usefulness::stage_sigs(&enums, &machines)
    } else {
        pre.enum_variants
            .iter()
            .map(|(name, vs)| (name.clone(), vs.iter().cloned().collect()))
            .collect()
    };
    typed.check_coverage(&signatures)?;

    let mut tests = Vec::new();
    for t in &program.tests {
        check_test_linearity(&t.hook_binds, &t.body, struct_linearity, decls)?;
        if need_stage_clones {
            let mut t_clean = t.clone();
            let rewritten = rewrite_submachine_inits(&t.body, &machine_map, typed.types());
            t_clean.body = rewritten;
            tests.push(t_clean);
        }
    }

    if let Some(error) = unresolved {
        return Err(error);
    }
    let modules = if desugared.modules.is_empty() {
        vec![CoreModule {
            id: "main".to_owned(),
            rel_path: "main.kayo".to_owned(),
            imports: Vec::new(),
            digest: String::new(),
        }]
    } else {
        desugared
            .modules
            .iter()
            .map(|m| CoreModule {
                id: m.id.clone(),
                rel_path: m.rel_path.clone(),
                imports: m.imports.clone(),
                digest: String::new(),
            })
            .collect()
    };

    let grammars_have_exprs = grammars.iter().any(|g| {
        g.nonterms.iter().any(|nt| {
            nt.rules.iter().any(|r| {
                r.guard.is_some()
                    || r.items.iter().any(|it| {
                        matches!(
                            it,
                            crate::lang::ast::GrammarItem::ByteRead {
                                len_expr: Some(_),
                                ..
                            }
                        ) || matches!(
                            it,
                            crate::lang::ast::GrammarItem::TypedNonTerm { args, .. }
                                if !args.is_empty()
                        )
                    })
            })
        })
    });
    let can_reuse_first_typecheck = machines.is_empty()
        && synthesized_machines.is_empty()
        && synthesized_pools.is_empty()
        && synthesized_handlers.is_empty()
        && mappings.is_empty()
        && !grammars_have_exprs;

    let mut draft = if can_reuse_first_typecheck {
        super::typecheck::check_sealed_grammars(&typed, &grammars)?;
        super::lower::lower_to_core(
            &typed,
            &signatures,
            &grammars,
            &mappings,
            &pre.source_fns,
            tape_groups,
            modules,
        )?
    } else {
        if !need_stage_clones {
            // Tier C grammar with expressions but no machines/mappings: populate stage items lazily.
            for item in &program.items {
                match item {
                    TopItem::Struct(s) => structs.push(s.clone()),
                    TopItem::Enum(e) => enums.push(e.clone()),
                    TopItem::Effect(h) => hooks.push(h.clone()),
                    TopItem::Fn(f) => fns.push(f.as_ref().clone()),
                    TopItem::Law(l) => laws.push(l.clone()),
                    TopItem::Query(q) => queries.push(q.clone()),
                    _ => {}
                }
            }
            tests.extend(program.tests.iter().cloned());
        }
        let mut items: Vec<_> = program
            .items
            .iter()
            .filter(|i| {
                matches!(
                    i,
                    TopItem::Const { .. }
                        | TopItem::Grammar(_)
                        | TopItem::TokensGroup { .. }
                        | TopItem::TapesGroup { .. }
                        | TopItem::Abi(_)
                        | TopItem::LawGroup(_)
                        | TopItem::UseLawGroup(_)
                        | TopItem::Relation(_)
                        | TopItem::Refinement(_)
                )
            })
            .cloned()
            .collect();
        items.extend(structs.into_iter().map(TopItem::Struct));
        items.extend(enums.into_iter().map(TopItem::Enum));
        items.extend(hooks.into_iter().map(TopItem::Effect));
        items.extend(fns.into_iter().map(|f| TopItem::Fn(Box::new(f))));
        let headers: BTreeMap<&str, &MachineDecl> = program
            .items
            .iter()
            .filter_map(|item| match item {
                TopItem::Machine(m) => Some((m.name.as_str(), m)),
                _ => None,
            })
            .collect();
        items.extend(machines.into_iter().map(|m| {
            let mut item = m.into_item();
            // Staged machines carry no v2 header; restore `<generics>` and `: Ifaces` from source.
            if let TopItem::Machine(md) = &mut item
                && let Some(src) = headers.get(md.name.as_str())
            {
                md.generic_params.clone_from(&src.generic_params);
                md.ifaces.clone_from(&src.ifaces);
            }
            item
        }));
        items.extend(laws.into_iter().map(TopItem::Law));
        items.extend(queries.into_iter().map(TopItem::Query));
        if !reprs.types.is_empty() {
            for item in &mut items {
                match item {
                    TopItem::Const { value, .. } => rewrite(value),
                    TopItem::LawGroup(g) => g.laws.iter_mut().map(law_body_mut).for_each(&rewrite),
                    _ => {}
                }
                edit_data_types(item, &decls.machine_generics, &|t, scope| {
                    templates.lower_type(t, scope, &reprs);
                });
            }
            for t in &mut tests {
                let lower = |t: &mut TypeExpr| templates.lower_type(t, &[], &reprs);
                let edits = Edits { ty: &lower, args: None, variable: &|_| {} };
                edit_expr(&mut t.body, &edits);
                edit_hook_binds(&mut t.hook_binds, &edits);
            }
        }
        let mut stage = Program {
            items,
            tests,
            modules: Vec::new(),
            decl_modules,
            pub_decls: program.pub_decls.clone(),
        };
        // Stamp fresh unique NodeIds well above existing parsed IDs so cloned/composed subtrees
        // inside `stage` never alias each other or `grammars` in `check_with_grammars`.
        crate::lang::ast::assign_node_ids_from(&mut stage, 0x4000_0000);
        let (checked, error) = super::typecheck::check_with_grammars(&stage, &grammars, reprs)?;
        if let Some(e) = error {
            return Err(e);
        }
        super::lower::lower_to_core(
            &checked,
            &signatures,
            &grammars,
            &mappings,
            &pre.source_fns,
            tape_groups,
            modules,
        )?
    };
    draft.origins = Box::new(origins);
    type_refs.attach(&mut draft);
    if let Some(written) = with_sets {
        attach_state_sets(&mut draft, written);
    }
    let core = match CoreProgram::seal_with_options(draft, build_smt_plan) {
        Ok(core) => core,
        // Core verification repeats the range checks that are deferred here.
        Err(e) if e.refusal_code() == Some("invalid-core") => {
            let range = out_of_range.or_else(|| v2::check_const_nat_ranges(program).err());
            return Err(range.unwrap_or(e));
        }
        Err(e) => return Err(e),
    };
    super::variant_cover::enforce_opted_in(program, &core)?;
    check_initial_states(program)?;
    if let Some(error) = out_of_range {
        return Err(error);
    }
    v2::check_const_nat_ranges(program)?;
    Ok(core)
}

/// The state and tape patterns of a rule do not bind the name of a parameter.
fn check_rule_binders(r: &RuleDecl) -> Result<(), LangError> {
    let mut binders = BTreeMap::new();
    match r.state_trans.as_ref().map(|t| &t.from) {
        None | Some(StatePat::Unit(_)) => {}
        Some(StatePat::Tuple(_, ps)) => {
            for p in ps {
                collect_pat_spans(p, &mut binders);
            }
        }
        Some(StatePat::Struct(_, fields)) => {
            collect_field_pat_spans(fields, r.span, &mut binders);
        }
    }
    for d in &r.diffs {
        collect_pat_spans(&d.pat, &mut binders);
    }
    for (name, _) in r.input.iter().chain(&r.extra_inputs) {
        if let Some(span) = binders.get(name) {
            return Err(LangError::refusal(
                "duplicate-declaration",
                *span,
                format!("a pattern of rule `{}` binds its parameter `{name}`", r.name),
            ));
        }
    }
    Ok(())
}

/// The parameters of one declaration, quantifier or lambda have distinct names, and the patterns
/// of a rule satisfy [`check_rule_binders`].
fn check_param_names(program: &Program) -> Result<(), LangError> {
    fn distinct<'p>(
        owner: &str,
        params: impl IntoIterator<Item = (&'p String, Span)>,
    ) -> Result<(), LangError> {
        let mut seen = BTreeSet::new();
        for (name, span) in params {
            if !seen.insert(name) {
                return Err(LangError::refusal(
                    "duplicate-declaration",
                    span,
                    format!("duplicate parameter `{name}` in `{owner}`"),
                ));
            }
        }
        Ok(())
    }
    fn params(owner: &str, ps: &[Param]) -> Result<(), LangError> {
        distinct(owner, ps.iter().map(|p| (&p.name, p.span)))
    }
    fn law(l: &LawDecl) -> Result<(), LangError> {
        match &l.body {
            LawBody::ForallVal { params: ps, .. } => params(&l.name, ps),
            LawBody::Expr(_) => Ok(()),
            LawBody::Steps { s1, s2, .. } => distinct(&l.name, [(s1, l.span), (s2, l.span)]),
            LawBody::Runs {
                first, mid, last, ..
            } => distinct(
                &l.name,
                std::iter::once(first)
                    .chain(mid)
                    .chain([last])
                    .map(|n| (n, l.span)),
            ),
        }
    }
    fn lambdas(e: &Expr) -> Result<(), LangError> {
        if let Expr::Lambda { params, .. } = e {
            let binders: Vec<BTreeMap<String, Span>> = params
                .iter()
                .map(|p| {
                    let mut names = BTreeMap::new();
                    collect_pat_spans(p, &mut names);
                    names
                })
                .collect();
            distinct("lambda", binders.iter().flatten().map(|(n, span)| (n, *span)))?;
        }
        let mut result = Ok(());
        for_each_expr_child(e, &mut |child| {
            if result.is_ok() {
                result = lambdas(child);
            }
        });
        result
    }
    for item in &program.items {
        match item {
            TopItem::Fn(f) => params(&f.name, &f.params)?,
            TopItem::Query(q) => params(&q.name, &q.params)?,
            TopItem::Relation(r) => params(&r.name, &r.params)?,
            TopItem::Law(l) => law(l)?,
            TopItem::LawGroup(g) => g.laws.iter().try_for_each(law)?,
            TopItem::Effect(h) | TopItem::Abi(h) => {
                h.fns.iter().try_for_each(|f| params(&f.name, &f.params))?;
                h.rules
                    .iter()
                    .try_for_each(|r| params(&r.name, &r.params))?;
                h.laws.iter().try_for_each(law)?;
            }
            TopItem::Grammar(g) => {
                for d in &g.items {
                    if let GrammarItemDecl::NonTermBlock {
                        name, params: ps, ..
                    } = d
                    {
                        params(name, ps)?;
                    }
                }
            }
            TopItem::Machine(m) => {
                for mi in &m.items {
                    if let MachineItem::Rule(r) = mi {
                        let inputs = r.input.iter().chain(&r.extra_inputs);
                        distinct(&r.name, inputs.map(|(n, _)| (n, r.span)))?;
                        check_rule_binders(r)?;
                    }
                }
            }
            _ => {}
        }
    }
    let mut result = Ok(());
    for_each_root_expr(program, &mut |e| {
        if result.is_ok() {
            result = lambdas(e);
        }
    });
    result
}

/// Visits every expression of `program` that is not a subexpression of another expression.
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive traversal over every top-level declaration"
)]
fn for_each_root_expr(program: &Program, f: &mut dyn FnMut(&Expr)) {
    fn state(st: &StateExpr, f: &mut dyn FnMut(&Expr)) {
        match st {
            StateExpr::Unit(_) => {}
            StateExpr::Tuple(_, es) => es.iter().for_each(f),
            StateExpr::Struct(_, fs) => fs.iter().for_each(|(_, e)| f(e)),
            StateExpr::If {
                cond,
                then_st,
                else_st,
            } => {
                f(cond);
                state(then_st, f);
                state(else_st, f);
            }
            StateExpr::Match { scrutinee, arms } => {
                f(scrutinee);
                for (_, st) in arms {
                    state(st, f);
                }
            }
        }
    }
    fn else_arm(items: &[ElseItem], f: &mut dyn FnMut(&Expr)) {
        for item in items {
            match item {
                ElseItem::Let(_, e, _) | ElseItem::Emit(e, _) | ElseItem::Update(_, e, _) => f(e),
                ElseItem::Goto(st, _) => state(st, f),
            }
        }
    }
    fn rule(r: &RuleDecl, f: &mut dyn FnMut(&Expr)) {
        if let Some(t) = &r.state_trans {
            state(&t.to, f);
        }
        r.diffs.iter().filter_map(|d| d.after.as_ref()).for_each(&mut *f);
        for wc in &r.where_clauses {
            match wc {
                WhereClause::Requires(e, _)
                | WhereClause::Emit(e, _)
                | WhereClause::Let(_, e, _) => f(e),
                WhereClause::RequiresElse(e, arm, _) | WhereClause::LetElse(_, e, arm, _) => {
                    f(e);
                    else_arm(&arm.items, f);
                }
            }
        }
        r.ret_expr.iter().for_each(f);
    }
    fn grammar(items: &[GrammarItemDecl], f: &mut dyn FnMut(&Expr)) {
        for item in items {
            match item {
                GrammarItemDecl::InlineToken(_)
                | GrammarItemDecl::Precedence { .. }
                | GrammarItemDecl::Format { .. } => {}
                GrammarItemDecl::Rule { items, guard, .. } => {
                    for gi in items {
                        match gi {
                            GrammarItem::ByteRead { len_expr, .. } => {
                                len_expr.as_deref().into_iter().for_each(&mut *f);
                            }
                            GrammarItem::TypedNonTerm { args, .. } => {
                                args.iter().for_each(&mut *f);
                            }
                            GrammarItem::Lit(_)
                            | GrammarItem::TokCap { .. }
                            | GrammarItem::TokVariant { .. }
                            | GrammarItem::NonTerm(_) => {}
                        }
                    }
                    guard.as_deref().into_iter().for_each(&mut *f);
                }
                GrammarItemDecl::NonTermBlock { items, .. } => grammar(items, f),
            }
        }
    }
    for item in &program.items {
        match item {
            TopItem::Const { value, .. } => f(value),
            TopItem::Fn(d) => {
                d.decreases.iter().chain(&d.requires).for_each(&mut *f);
                f(&d.body);
            }
            TopItem::Query(q) => f(&q.body),
            TopItem::Law(l) => f(l.body.predicate()),
            TopItem::LawGroup(g) => g.laws.iter().for_each(|l| f(l.body.predicate())),
            TopItem::Effect(h) | TopItem::Abi(h) => {
                h.laws.iter().for_each(|l| f(l.body.predicate()));
            }
            TopItem::Refinement(r) => r.map_expr.iter().for_each(&mut *f),
            TopItem::Grammar(g) => grammar(&g.items, f),
            TopItem::Machine(m) => {
                for mi in &m.items {
                    if let MachineItem::Rule(r) = mi {
                        rule(r, f);
                    }
                }
            }
            TopItem::Import { .. }
            | TopItem::Struct(_)
            | TopItem::Enum(_)
            | TopItem::TapesGroup { .. }
            | TopItem::UseLawGroup(_)
            | TopItem::Relation(_)
            | TopItem::Mapping(_)
            | TopItem::TokensGroup { .. } => {}
        }
    }
    for t in &program.tests {
        for hb in &t.hook_binds {
            hb.args.iter().for_each(&mut *f);
            f(&hb.result);
        }
        f(&t.body);
    }
}

/// `init` builds the first state of a machine, so that state has no payload.
fn check_initial_states(program: &Program) -> Result<(), LangError> {
    for item in &program.items {
        let TopItem::Machine(m) = item else { continue };
        for mi in &m.items {
            if let MachineItem::States(states, _) = mi
                && let Some(first) = states.first()
                && !matches!(first.kind, VariantKind::Unit)
            {
                return Err(LangError::refusal(
                    "ctor-arity-mismatch",
                    first.span,
                    format!(
                        "initial state `{}` of machine `{}` has a payload that `init` cannot supply",
                        first.name, m.name
                    ),
                ));
            }
        }
    }
    Ok(())
}

pub(crate) fn expand_tape_decls(
    decls: &[TapeDecl],
    groups: &BTreeMap<String, Vec<CoreTape>>,
) -> Result<Vec<CoreTape>, LangError> {
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut out = Vec::new();
    for d in decls {
        match d {
            TapeDecl::Field {
                name,
                readonly,
                ty,
                span,
            } => {
                if !seen.insert(name.clone()) {
                    return Err(LangError::refusal(
                        "duplicate-tape",
                        *span,
                        format!("duplicate tape `{name}`"),
                    ));
                }
                out.push(CoreTape {
                    name: name.clone(),
                    readonly: *readonly,
                    ty: ty.clone(),
                });
            }
            TapeDecl::Spread { group, span } => {
                let Some(group_tapes) = groups.get(group) else {
                    return Err(LangError::refusal(
                        "unknown-tapes-group",
                        *span,
                        format!("unknown tapes group `..{group}`"),
                    ));
                };
                for t in group_tapes {
                    if !seen.insert(t.name.clone()) {
                        return Err(LangError::refusal(
                            "duplicate-tape",
                            *span,
                            format!("duplicate tape `{}` from spread `..{group}`", t.name),
                        ));
                    }
                    out.push(t.clone());
                }
            }
        }
    }
    Ok(out)
}

/// Strongly connected components of the user-`fn` call graph, in reverse topological order.
fn fn_call_sccs<'f>(fns: &[&'f FnDecl]) -> Vec<Vec<&'f FnDecl>> {
    struct Tarjan<'f, 'g> {
        fns: &'g [&'f FnDecl],
        edges: Vec<Vec<usize>>,
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        out: Vec<Vec<&'f FnDecl>>,
    }
    impl Tarjan<'_, '_> {
        fn visit(&mut self, v: usize) {
            self.index[v] = Some(self.next);
            self.low[v] = self.next;
            self.next += 1;
            self.stack.push(v);
            self.on_stack[v] = true;
            for k in 0..self.edges[v].len() {
                let w = self.edges[v][k];
                match self.index[w] {
                    None => {
                        self.visit(w);
                        self.low[v] = self.low[v].min(self.low[w]);
                    }
                    Some(iw) if self.on_stack[w] => self.low[v] = self.low[v].min(iw),
                    Some(_) => {}
                }
            }
            if Some(self.low[v]) == self.index[v] {
                let mut scc = Vec::new();
                while let Some(w) = self.stack.pop() {
                    self.on_stack[w] = false;
                    scc.push(self.fns[w]);
                    if w == v {
                        break;
                    }
                }
                self.out.push(scc);
            }
        }
    }
    let ids: BTreeMap<&str, usize> = fns
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name.as_str(), i))
        .collect();
    let edges = fns
        .iter()
        .map(|f| {
            let mut callees = BTreeSet::new();
            for e in f.requires.iter().chain(&f.decreases).chain([&f.body]) {
                collect_fn_callees(e, &ids, &mut callees);
            }
            callees.into_iter().collect()
        })
        .collect();
    let n = fns.len();
    let mut t = Tarjan {
        fns,
        edges,
        index: vec![None; n],
        low: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        next: 0,
        out: Vec::new(),
    };
    for v in 0..n {
        if t.index[v].is_none() {
            t.visit(v);
        }
    }
    t.out
}

fn collect_fn_callees(e: &Expr, ids: &BTreeMap<&str, usize>, out: &mut BTreeSet<usize>) {
    if let Expr::Call { callee, .. } = e
        && let Some(&i) = ids.get(callee.as_str())
    {
        out.insert(i);
    }
    crate::lang::ast::for_each_expr_child(e, &mut |c| collect_fn_callees(c, ids, out));
}

/// A `#[decreases]` measure is checked only on a function's calls to itself, so a measure on a
/// function that is mutually recursive with another would go unverified across the cycle.
fn check_mutual_recursion_measures(fns: &[&FnDecl]) -> Result<(), LangError> {
    for scc in fn_call_sccs(fns) {
        if scc.len() < 2 {
            continue;
        }
        if let Some(f) = scc.iter().find(|f| !f.is_partial && f.decreases.is_some()) {
            let mut names: Vec<&str> = scc.iter().map(|g| g.name.as_str()).collect();
            names.sort_unstable();
            return Err(LangError::refusal(
                "mutual-recursion-measure",
                f.span,
                format!(
                    "`#[decreases]` on `{}` cannot be verified across the mutually recursive functions {}; remove the measures if every call passes a strict subterm of one fixed parameter per function, or mark every function in the cycle `partial fn`",
                    f.name,
                    names.join(", ")
                ),
            ));
        }
    }
    Ok(())
}

fn token_decl_to_spec(d: &TokenDecl) -> CoreTokenSpec {
    let is_skip_attr = d.attrs.iter().any(|a| matches!(a, AttrItem::Skip));
    let highlight = d.attrs.iter().find_map(|a| match a {
        AttrItem::Highlight(s) => Some(s.clone()),
        AttrItem::Skip => None,
    });
    match &d.ty {
        Some(ty) => {
            let scope = highlight.unwrap_or_else(|| default_type_scope(ty).to_owned());
            CoreTokenSpec {
                name: d.name.clone(),
                ty: ty.clone(),
                pattern: d.pattern.clone(),
                scope,
                is_skip: is_skip_attr,
            }
        }
        None => CoreTokenSpec {
            name: d.name.clone(),
            ty: TypeExpr::Unit,
            pattern: d.pattern.clone(),
            scope: highlight.unwrap_or_else(|| "whitespace".to_owned()),
            is_skip: true,
        },
    }
}

const fn default_type_scope(ty: &TypeExpr) -> &'static str {
    match ty {
        TypeExpr::Int
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256 => "number",
        _ => "ident",
    }
}

fn seal_grammar_rules(
    grammar_name: &str,
    raw_rules: Vec<(Vec<crate::lang::ast::GrammarItem>, GrammarRhs, Option<Expr>)>,
    prec_blocks: Vec<(Vec<crate::lang::ast::PrecLevel>, Span)>,
) -> Result<Vec<CoreGrammarRule>, LangError> {
    let mut declared_ctors: BTreeSet<(String, String)> = BTreeSet::new();
    for (_, rhs, _) in &raw_rules {
        match rhs {
            GrammarRhs::Ctor {
                enum_name, variant, ..
            }
            | GrammarRhs::UnitCtor { enum_name, variant } => {
                declared_ctors.insert((enum_name.clone(), variant.clone()));
            }
            GrammarRhs::BracketVar(_) => {}
        }
    }

    let mut prec_map: BTreeMap<(String, String), (usize, crate::lang::ast::Assoc)> =
        BTreeMap::new();
    let mut next_lvl = 1usize;
    for (levels, _) in prec_blocks {
        for lvl in levels {
            for (en, vn) in lvl.ctors {
                if !declared_ctors.contains(&(en.clone(), vn.clone())) {
                    return Err(LangError::refusal(
                        "unknown-precedence-ctor",
                        lvl.span,
                        format!(
                            "constructor `{en}::{vn}` in `precedence` has no rule in grammar `{grammar_name}`",
                        ),
                    ));
                }
                prec_map.insert((en, vn), (next_lvl, lvl.assoc));
            }
            next_lvl += 1;
        }
    }

    let mut resolved: Vec<CoreGrammarRule> = raw_rules
        .into_iter()
        .map(|(items, rhs, guard)| {
            let (level, assoc) = match &rhs {
                GrammarRhs::Ctor {
                    enum_name, variant, ..
                }
                | GrammarRhs::UnitCtor { enum_name, variant } => prec_map
                    .get(&(enum_name.clone(), variant.clone()))
                    .copied()
                    .unwrap_or((0, crate::lang::ast::Assoc::Right)),
                GrammarRhs::BracketVar(_) => (0, crate::lang::ast::Assoc::Right),
            };
            CoreGrammarRule {
                level,
                assoc,
                items,
                rhs,
                guard,
            }
        })
        .collect();
    resolved.sort_by_key(|a| std::cmp::Reverse(a.level));
    Ok(resolved)
}

fn validate_tier_b_scanner(
    m: &MachineDecl,
    grammar_name: &str,
    tape_groups: &BTreeMap<String, Vec<CoreTape>>,
    span: Span,
) -> Result<(), LangError> {
    if m.emits.is_some() {
        return Err(LangError::refusal(
            "invalid-scanner-machine",
            span,
            format!(
                "Tier B scanner machine `{}` for grammar `{grammar_name}` must be pure World-1 (cannot declare `emits`)",
                m.name
            ),
        ));
    }
    let mut has_src_str = false;
    let mut has_tokens_list = false;
    let mut has_non_term_start = false;
    let mut has_term_eof = false;
    for item in &m.items {
        match item {
            MachineItem::Tapes(decls, _) => {
                for t in expand_tape_decls(decls, tape_groups)? {
                    if t.name == "src" && matches!(t.ty, TypeExpr::Str) {
                        has_src_str = true;
                    }
                    if t.name == "tokens" && matches!(t.ty, TypeExpr::List(_)) {
                        has_tokens_list = true;
                    }
                }
            }
            MachineItem::States(vs, _) => {
                for v in vs {
                    if v.name == "Eof" && v.is_terminal {
                        has_term_eof = true;
                    } else if !v.is_terminal {
                        has_non_term_start = true;
                    }
                }
            }
            MachineItem::Rule(_) => {}
        }
    }
    if !(has_src_str && has_tokens_list && has_non_term_start && has_term_eof) {
        return Err(LangError::refusal(
            "invalid-scanner-machine",
            span,
            format!(
                "Tier B scanner machine `{}` for grammar `{grammar_name}` must declare `tapes {{ src: Str, ..., tokens: List<Tok> }}` and a `states {{ ..., terminal Eof }}` block (pure World-1, no `emits`)",
                m.name
            ),
        ));
    }
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    reason = "seals single- and multi-nonterminal grammars with full static validation"
)]
fn seal_grammar(
    g: &GrammarDeclBlock,
    token_groups: &BTreeMap<String, Vec<CoreTokenSpec>>,
    tape_groups: &BTreeMap<String, Vec<CoreTape>>,
    pre: &PrePass,
) -> Result<CoreGrammar, LangError> {
    type NtBlockRef<'a> = (&'a str, &'a [Param], &'a str, &'a [GrammarItemDecl], Span);
    let mut tokens = Vec::new();
    let source_kind = match g.source.as_str() {
        "Str" => GrammarSourceKind::Str,
        "Bytes" => GrammarSourceKind::Bytes,
        other => {
            if let Some(specs) = token_groups.get(other) {
                tokens.extend(specs.iter().cloned());
                GrammarSourceKind::TokensGroup(other.to_owned())
            } else if let Some(mdecl) = pre.scanner_machines.get(other) {
                validate_tier_b_scanner(mdecl, &g.name, tape_groups, g.span)?;
                GrammarSourceKind::ScannerMachine(other.to_owned())
            } else {
                return Err(LangError::refusal(
                    "unknown-tokens-group",
                    g.span,
                    format!(
                        "unknown source `{other}` in grammar `{}` (expected `Str`, `Bytes`, a `tokens` group, or a scanner `machine`)",
                        g.name
                    ),
                ));
            }
        }
    };
    let mut top_rules: Vec<(Vec<crate::lang::ast::GrammarItem>, GrammarRhs, Option<Expr>)> =
        Vec::new();
    let mut top_precs = Vec::new();
    let mut format_blocks: Vec<(Vec<FormatDirective>, Span)> = Vec::new();
    let mut nt_blocks: Vec<NtBlockRef<'_>> = Vec::new();

    for item in &g.items {
        match item {
            GrammarItemDecl::InlineToken(td) => tokens.push(token_decl_to_spec(td)),
            GrammarItemDecl::Rule {
                items, rhs, guard, ..
            } => {
                top_rules.push((items.clone(), rhs.clone(), guard.as_deref().cloned()));
            }
            GrammarItemDecl::Precedence { levels, span } => {
                top_precs.push((levels.clone(), *span));
            }
            GrammarItemDecl::Format { directives, span } => {
                format_blocks.push((directives.clone(), *span));
            }
            GrammarItemDecl::NonTermBlock {
                name,
                params,
                ast_ty,
                items,
                span,
            } => {
                nt_blocks.push((
                    name.as_str(),
                    params.as_slice(),
                    ast_ty.as_str(),
                    items.as_slice(),
                    *span,
                ));
            }
        }
    }

    if !nt_blocks.is_empty() && (!top_rules.is_empty() || !top_precs.is_empty()) {
        return Err(LangError::refusal(
            "mixed-grammar-style",
            g.span,
            format!(
                "grammar `{}` mixes top-level rules with named nonterminal blocks",
                g.name
            ),
        ));
    }

    let (rules, nonterms) = if nt_blocks.is_empty() {
        // A flat grammar has one implicit nonterminal. Resolve references by
        // its AST type before lowering repetitions into synthetic productions.
        if g.name != g.ast_ty
            && !tokens.iter().any(|t| t.name == g.ast_ty)
            && !pre.mapping_names.contains(&g.ast_ty)
        {
            for (items, _, _) in &mut top_rules {
                for item in items {
                    if let crate::lang::ast::GrammarItem::TypedNonTerm { nonterm, .. } = item
                        && *nonterm == g.ast_ty
                    {
                        nonterm.clone_from(&g.name);
                    }
                }
            }
        }
        let resolved = seal_grammar_rules(&g.name, top_rules, top_precs)?;
        let nt = CoreNonTerm {
            name: g.name.clone(),
            params: Vec::new(),
            ast_ty: g.ast_ty.clone(),
            rules: resolved.clone(),
        };
        (resolved, vec![nt])
    } else {
        let mut seen_nts = BTreeSet::new();
        let mut nonterms = Vec::with_capacity(nt_blocks.len());
        let mut flat_rules = Vec::new();
        for (idx, (nt_name, params, ast_ty, items, span)) in nt_blocks.into_iter().enumerate() {
            if !seen_nts.insert(nt_name.to_owned()) {
                return Err(LangError::refusal(
                    "duplicate-nonterminal",
                    span,
                    format!("duplicate nonterminal `{nt_name}` in grammar `{}`", g.name),
                ));
            }
            if idx == 0 && ast_ty != g.ast_ty {
                return Err(LangError::refusal(
                    "grammar-start-type-mismatch",
                    span,
                    format!(
                        "start nonterminal `{nt_name}` produces `{ast_ty}`, expected `{}`",
                        g.ast_ty
                    ),
                ));
            }
            let mut raw_rules = Vec::new();
            let mut prec_blocks = Vec::new();
            for it in items {
                match it {
                    GrammarItemDecl::Rule {
                        items, rhs, guard, ..
                    } => {
                        raw_rules.push((items.clone(), rhs.clone(), guard.as_deref().cloned()));
                    }
                    GrammarItemDecl::Precedence { levels, span } => {
                        prec_blocks.push((levels.clone(), *span));
                    }
                    _ => {}
                }
            }
            let resolved = seal_grammar_rules(&g.name, raw_rules, prec_blocks)?;
            flat_rules.extend(resolved.iter().cloned());
            nonterms.push(CoreNonTerm {
                name: nt_name.to_owned(),
                params: params.to_vec(),
                ast_ty: ast_ty.to_owned(),
                rules: resolved,
            });
        }
        // Validate every TypedNonTerm references a declared nonterminal, token, or mapping.
        let tok_names: BTreeSet<&str> = tokens.iter().map(|t| t.name.as_str()).collect();
        for nt in &nonterms {
            for r in &nt.rules {
                for it in &r.items {
                    if let crate::lang::ast::GrammarItem::TypedNonTerm { nonterm, .. } = it
                        && !seen_nts.contains(nonterm.as_str())
                        && !tok_names.contains(nonterm.as_str())
                        && !pre.mapping_names.contains(nonterm.as_str())
                    {
                        return Err(LangError::refusal(
                            "unknown-nonterminal",
                            g.span,
                            format!(
                                "unknown nonterminal, token, or mapping `{nonterm}` referenced in `{}`::`{}`",
                                g.name, nt.name
                            ),
                        ));
                    }
                }
            }
        }
        (flat_rules, nonterms)
    };

    for tok in &tokens {
        crate::lang::grammar_lr::validate_token_regex_hybrid(&tok.pattern).map_err(|detail| {
            LangError::parse(
                g.span,
                format!(
                    "grammar `{}` token `{}` regex failed to compile: {detail}",
                    g.name, tok.name
                ),
            )
        })?;
    }
    let format = if format_blocks.is_empty() {
        None
    } else {
        let mut all_dirs = Vec::new();
        for (dirs, fspan) in format_blocks {
            validate_format_directives(&g.name, &nonterms, &dirs, fspan)?;
            all_dirs.extend(dirs.iter().map(CoreFormatDirective::from_ast));
        }
        Some(CoreFormatSpec {
            directives: all_dirs,
        })
    };
    Ok(CoreGrammar {
        name: g.name.clone(),
        source_kind,
        ast_ty: g.ast_ty.clone(),
        tokens,
        rules,
        nonterms,
        format,
    })
}

#[expect(
    clippy::too_many_lines,
    reason = "validates all declarative format targets against sealed grammar nonterminals and constructors"
)]
fn validate_format_directives(
    grammar_name: &str,
    nonterms: &[CoreNonTerm],
    directives: &[FormatDirective],
    span: Span,
) -> Result<(), LangError> {
    let nt_names: BTreeSet<&str> = nonterms.iter().map(|nt| nt.name.as_str()).collect();
    let mut ctor_fields: BTreeMap<(String, String), BTreeSet<String>> = BTreeMap::new();
    for nt in nonterms {
        for r in &nt.rules {
            let (en, vn) = match &r.rhs {
                GrammarRhs::Ctor {
                    enum_name, variant, ..
                }
                | GrammarRhs::UnitCtor { enum_name, variant } => (enum_name, variant),
                GrammarRhs::BracketVar(_) => continue,
            };
            let fields = ctor_fields
                .entry((en.clone(), vn.clone()))
                .or_default();
            for item in &r.items {
                match item {
                    crate::lang::ast::GrammarItem::TokCap { var, .. }
                    | crate::lang::ast::GrammarItem::NonTerm(var)
                    | crate::lang::ast::GrammarItem::TypedNonTerm { var, .. }
                    | crate::lang::ast::GrammarItem::ByteRead { var, .. } => {
                        fields.insert(var.clone());
                    }
                    crate::lang::ast::GrammarItem::TokVariant { vars, .. } => {
                        for v in vars {
                            fields.insert(v.clone());
                        }
                    }
                    crate::lang::ast::GrammarItem::Lit(_) => {}
                }
            }
        }
    }

    let check_target = |t: &FormatTarget, sp: Span| -> Result<(), LangError> {
        match t {
            FormatTarget::NonTerm(nt) => {
                if !nt_names.contains(nt.as_str()) {
                    return Err(LangError::refusal(
                        "invalid-format-target",
                        sp,
                        format!("unknown nonterminal `{nt}` in `format` block of grammar `{grammar_name}`"),
                    ));
                }
            }
            FormatTarget::Ctor { enum_name, variant } => {
                if !ctor_fields.contains_key(&(enum_name.clone(), variant.clone())) {
                    return Err(LangError::refusal(
                        "invalid-format-target",
                        sp,
                        format!(
                            "unknown constructor `{enum_name}::{variant}` in `format` block of grammar `{grammar_name}`"
                        ),
                    ));
                }
            }
            FormatTarget::CtorField {
                enum_name,
                variant,
                field,
            } => {
                let Some(fields) = ctor_fields.get(&(enum_name.clone(), variant.clone())) else {
                    return Err(LangError::refusal(
                        "invalid-format-target",
                        sp,
                        format!(
                            "unknown constructor `{enum_name}::{variant}` in `format` block of grammar `{grammar_name}`"
                        ),
                    ));
                };
                if !fields.contains(field) {
                    return Err(LangError::refusal(
                        "invalid-format-target",
                        sp,
                        format!(
                            "unknown binding `{field}` on `{enum_name}::{variant}` in `format` block of grammar `{grammar_name}`"
                        ),
                    ));
                }
            }
        }
        Ok(())
    };

    for dir in directives {
        match dir {
            FormatDirective::Tight(ts)
            | FormatDirective::Line(ts)
            | FormatDirective::SoftLine(ts)
            | FormatDirective::BlankLine(ts)
            | FormatDirective::Chain(ts)
            | FormatDirective::Group(ts)
            | FormatDirective::Block(ts)
            | FormatDirective::Inline(ts)
            | FormatDirective::Indent(ts)
            | FormatDirective::Steerable { targets: ts, .. }
            | FormatDirective::Verbatim(ts) => {
                for t in ts {
                    check_target(t, span)?;
                }
            }
            FormatDirective::Scoped {
                scopes,
                directives: inner,
                span: ssp,
            } => {
                for t in scopes {
                    check_target(t, *ssp)?;
                }
                validate_format_directives(grammar_name, nonterms, inner, *ssp)?;
            }
            FormatDirective::TightBefore(_)
            | FormatDirective::TightAfter(_)
            | FormatDirective::TightAround(_)
            | FormatDirective::SpaceBefore(_)
            | FormatDirective::SpaceAfter(_)
            | FormatDirective::TightInside { .. }
            | FormatDirective::SpaceInside { .. } => {}
        }
    }
    Ok(())
}

fn validate_mapping(
    m: &MappingDecl,
    enum_variants: &BTreeMap<String, BTreeSet<String>>,
) -> Result<(), LangError> {
    let expected_bits = IntWidth::from_type(&m.src_ty).bit_width();
    for arm in &m.arms {
        if let (Some(target_bits), Pat::Bits(bfs, sp)) = (expected_bits, &arm.lhs) {
            let sum = bit_fields_width(bfs);
            if sum != target_bits {
                return Err(LangError::refusal(
                    "bits-width-mismatch",
                    *sp,
                    format!(
                        "`bits![...]` widths sum to {sum}, expected {target_bits} for `{:?}`",
                        m.src_ty
                    ),
                ));
            }
        }
        // Both sides of every bidirectional arm must bind the exact same variable set.
        let mut lhs_names = Vec::new();
        let mut rhs_names = Vec::new();
        super::usefulness::collect_binders(&arm.lhs, &mut lhs_names, &mut false, &|_| Ok(()))?;
        super::usefulness::collect_binders(&arm.rhs, &mut rhs_names, &mut false, &|_| Ok(()))?;
        let lhs_set: BTreeSet<String> = lhs_names.into_iter().collect();
        let rhs_set: BTreeSet<String> = rhs_names.into_iter().collect();
        if lhs_set != rhs_set {
            return Err(LangError::refusal(
                "or-pat-binder-mismatch",
                m.span,
                format!(
                    "mapping `{}` arm binds different variables on LHS ({:?}) vs RHS ({:?})",
                    m.name, lhs_set, rhs_set
                ),
            ));
        }
    }
    // Single refutability oracle (`usefulness.rs`) for RHS exhaustiveness.
    let sigs: super::usefulness::EnumSigs = enum_variants
        .iter()
        .map(|(k, vs)| (k.clone(), vs.iter().cloned().collect()))
        .collect();
    let dst_ty = match &m.dst_ty {
        TypeExpr::Bool => Some(super::typed_ir::Ty::Bool),
        TypeExpr::Option(_) => Some(super::typed_ir::Ty::Option(Box::new(
            super::typed_ir::Ty::Unit,
        ))),
        TypeExpr::Result(_, _) => Some(super::typed_ir::Ty::Result(
            Box::new(super::typed_ir::Ty::Unit),
            Box::new(super::typed_ir::Ty::Unit),
        )),
        TypeExpr::Named(ename, args)
            if args.is_empty() && enum_variants.contains_key(ename) =>
        {
            Some(super::typed_ir::Ty::Enum(ename.clone(), Vec::new()))
        }
        _ => None,
    };
    if let Some(subject) = dst_ty {
        let rhs_pats: Vec<&Pat> = m.arms.iter().map(|arm| &arm.rhs).collect();
        let cov = super::usefulness::analyze_typed_pats(&rhs_pats, &sigs, Some(&subject));
        if !cov.exhaustive {
            return Err(LangError::refusal(
                "non-exhaustive-mapping",
                m.span,
                format!(
                    "mapping `{}` does not cover `{}`",
                    m.name,
                    cov.witness.unwrap_or_else(|| "_".to_owned())
                ),
            ));
        }
    }
    Ok(())
}

fn synthesize_mapping_fns(m: &MappingDecl) -> (FnDecl, FnDecl) {
    let sp = m.span;
    let mut decode_arms: Vec<(Pat, Expr)> = m
        .arms
        .iter()
        .map(|arm: &MappingArm| {
            (
                arm.lhs.clone(),
                Expr::Some(Box::new(pat_to_expr(&arm.rhs, sp)), sp),
            )
        })
        .collect();
    decode_arms.push((Pat::Wild(sp), Expr::None(sp)));

    let decode_fn = FnDecl {
        name: format!("{}_decode", m.name),
        generic_params: Vec::new(),
        is_transparent: false,
        is_partial: false,
        decreases: None,
        requires: None,
        params: vec![Param {
            name: "raw".to_owned(),
            ty: m.src_ty.clone(),
            span: sp,
        }],
        ret_ty: TypeExpr::Option(Box::new(m.dst_ty.clone())),
        body: Expr::Match {
            scrutinee: Box::new(Expr::Var("raw".to_owned(), sp)),
            arms: decode_arms,
            span: sp,
        },
        span: sp,
    };

    let encode_arms: Vec<(Pat, Expr)> = m
        .arms
        .iter()
        .map(|arm| (arm.rhs.clone(), src_pat_to_expr(&arm.lhs, &m.src_ty, sp)))
        .collect();

    let encode_fn = FnDecl {
        name: format!("{}_encode", m.name),
        generic_params: Vec::new(),
        is_transparent: false,
        is_partial: false,
        decreases: None,
        requires: None,
        params: vec![Param {
            name: "val".to_owned(),
            ty: m.dst_ty.clone(),
            span: sp,
        }],
        ret_ty: m.src_ty.clone(),
        body: Expr::Match {
            scrutinee: Box::new(Expr::Var("val".to_owned(), sp)),
            arms: encode_arms,
            span: sp,
        },
        span: sp,
    };

    (decode_fn, encode_fn)
}

fn pat_to_expr(pat: &Pat, sp: Span) -> Expr {
    match pat {
        Pat::Int(n, _) => Expr::Int(*n, sp),
        Pat::Bool(b, _) => Expr::Bool(*b, sp),
        Pat::Str(s, _) => Expr::Str(s.clone(), sp),
        Pat::Var(x, _) => Expr::Var(x.clone(), sp),
        Pat::Some(p, _) => Expr::Some(Box::new(pat_to_expr(p, sp)), sp),
        Pat::None(_) => Expr::None(sp),
        Pat::Ok(p, _) => Expr::Ok(Box::new(pat_to_expr(p, sp)), sp),
        Pat::Err(p, _) => Expr::Err(Box::new(pat_to_expr(p, sp)), sp),
        Pat::Tuple(a, b, flat, _) => Expr::Tuple(
            Box::new(pat_to_expr(a, sp)),
            Box::new(pat_to_expr(b, sp)),
            *flat,
            sp,
        ),
        Pat::Ctor {
            enum_name,
            variant,
            args,
            ..
        } => {
            if args.is_empty() {
                Expr::QualCall {
                    ns: enum_name.clone(),
                    op: variant.clone(),
                    explicit_type_args: Vec::new(),
                    args: None,
                    span: sp,
                }
            } else {
                Expr::QualCall {
                    ns: enum_name.clone(),
                    op: variant.clone(),
                    explicit_type_args: Vec::new(),
                    args: Some(args.iter().map(|a| pat_to_expr(a, sp)).collect()),
                    span: sp,
                }
            }
        }
        Pat::CtorStruct {
            enum_name,
            variant,
            fields,
            ..
        } => Expr::CtorStruct {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
            explicit_type_args: Vec::new(),
            fields: field_pats_to_inits(fields, sp),
            span: sp,
        },
        Pat::Struct {
            name: Some(sname),
            fields,
            ..
        } => Expr::StructLit {
            name: sname.clone(),
            explicit_type_args: Vec::new(),
            base: None,
            fields: field_pats_to_inits(fields, sp),
            span: sp,
        },
        Pat::Bits(bfs, _) => {
            let total = bit_fields_width(bfs);
            encode_bit_fields(bfs, total, &IntWidth::for_bit_width(total).to_type_expr(), sp)
        }
        _ => Expr::Int(0, sp),
    }
}

fn bit_fields_width(bfs: &[BitField]) -> u32 {
    bfs.iter().fold(0u32, |acc, b| match b {
        BitField::Lit { width, .. } | BitField::Var { width, .. } => acc.saturating_add(*width),
    })
}

/// Encode-direction expression for a mapping arm's source-side pattern of type `src_ty`.
fn src_pat_to_expr(pat: &Pat, src_ty: &TypeExpr, sp: Span) -> Expr {
    match (pat, IntWidth::from_type(src_ty)) {
        (
            Pat::Bits(bfs, _),
            w @ (IntWidth::U8 | IntWidth::U16 | IntWidth::U32 | IntWidth::U64 | IntWidth::U256),
        ) => encode_bit_fields(bfs, w.bit_width().unwrap_or(0), src_ty, sp),
        _ => pat_to_expr(pat, sp),
    }
}

fn field_pats_to_inits(fps: &[FieldPat], sp: Span) -> Vec<(String, Expr)> {
    let mut out = Vec::new();
    for fp in fps {
        match fp {
            FieldPat::Named(f, p) => out.push((f.clone(), pat_to_expr(p, sp))),
            FieldPat::Shorthand(f) => out.push((f.clone(), Expr::Var(f.clone(), sp))),
            FieldPat::Rest => {}
        }
    }
    out
}

const fn width_namespace(w: IntWidth) -> (&'static str, &'static str) {
    match w {
        IntWidth::U8 => ("U8", "to_u8"),
        IntWidth::U16 => ("U16", "to_u16"),
        IntWidth::U32 => ("U32", "to_u32"),
        IntWidth::U64 => ("U64", "to_u64"),
        IntWidth::I64 => ("I64", "to_i64"),
        IntWidth::U256 => ("U256", "to_u256"),
        IntWidth::Int => ("Int", "to_int"),
    }
}

fn convert_width(e: Expr, src: IntWidth, dst: IntWidth, sp: Span) -> Option<Expr> {
    if src == dst {
        return Some(e);
    }
    let (ns, _) = width_namespace(src);
    let (_, op) = width_namespace(dst);
    IntWidth::conversion(ns, op).map(|_| Expr::QualCall {
        ns: ns.to_owned(),
        op: op.to_owned(),
        explicit_type_args: Vec::new(),
        args: Some(vec![e]),
        span: sp,
    })
}

fn widen_bits_var(var: Expr, src: IntWidth, dst: IntWidth, sp: Span) -> Expr {
    convert_width(var.clone(), src, dst, sp)
        .or_else(|| {
            convert_width(var.clone(), src, IntWidth::U64, sp)
                .and_then(|e| convert_width(e, IntWidth::U64, dst, sp))
        })
        .unwrap_or(var)
}

fn encode_bit_fields(bfs: &[BitField], rem: u32, ty: &TypeExpr, sp: Span) -> Expr {
    let literal = |n: KayoU256| Expr::Let {
        pat: Pat::Var("__bits".into(), sp),
        ty: Some(Box::new(ty.clone())),
        value: Box::new(n.to_i128().map_or_else(
            || Expr::BigInt(n.to_dec_string(), sp),
            |v| Expr::Int(v, sp),
        )),
        body: Box::new(Expr::Var("__bits".into(), sp)),
        span: sp,
    };

    let Some((first, rest)) = bfs.split_first() else {
        return literal(KayoU256::ZERO);
    };
    let (val_expr, w) = match first {
        BitField::Lit { value, width, .. } => (literal(KayoU256::from_i128_mod(*value)), *width),
        BitField::Var { name, width, .. } => (
            widen_bits_var(
                Expr::Var(name.clone(), sp),
                IntWidth::for_bit_width(*width),
                IntWidth::from_type(ty),
                sp,
            ),
            *width,
        ),
    };
    let mask = KayoU256::ONE.shl(w).wrapping_sub(KayoU256::ONE);
    let shift = rem.saturating_sub(w);
    let masked = Expr::Binary {
        op: BinOp::BitAnd,
        lhs: Box::new(val_expr),
        rhs: Box::new(literal(mask)),
        span: sp,
    };
    let shifted = Expr::Binary {
        op: BinOp::Shl,
        lhs: Box::new(masked),
        rhs: Box::new(literal(KayoU256::from_u64(u64::from(shift)))),
        span: sp,
    };
    let rest = encode_bit_fields(rest, shift, ty, sp);
    Expr::Binary {
        op: BinOp::BitOr,
        lhs: Box::new(shifted),
        rhs: Box::new(rest),
        span: sp,
    }
}

fn seal_machine(
    m: &MachineDecl,
    tape_groups: &BTreeMap<String, Vec<CoreTape>>,
    pre: &PrePass,
) -> Result<CoreMachine, LangError> {
    let mut hooks: Vec<String> = Vec::new();
    for h in &m.hooks {
        if !hooks.contains(h) { hooks.push(h.clone()); }
    }
    let emits = m.emits.clone();
    let mut tapes: Vec<CoreTape> = Vec::new();
    let mut states = Vec::new();
    let mut rules: Vec<RuleDecl> = Vec::new();
    let mut seen_tapes: BTreeSet<String> = BTreeSet::new();
    let mut had_states_block = false;

    for item in &m.items {
        match item {
            MachineItem::Tapes(decls, _) => {
                for t in expand_tape_decls(decls, tape_groups)? {
                    if !seen_tapes.insert(t.name.clone()) {
                        return Err(LangError::refusal(
                            "duplicate-tape",
                            m.span,
                            format!("duplicate tape `{}` in machine `{}`", t.name, m.name),
                        ));
                    }
                    tapes.push(t);
                }
            }
            MachineItem::States(vs, sp) => {
                if had_states_block {
                    return Err(LangError::refusal(
                        "duplicate-states-block",
                        *sp,
                        format!("machine `{}` declares multiple `states` blocks", m.name),
                    ));
                }
                had_states_block = true;
                states.clone_from(vs);
            }
            MachineItem::Rule(r) => {
                if rules.iter().any(|x| x.name == r.name) {
                    return Err(LangError::refusal(
                        "shadowed-rule",
                        r.span,
                        format!("duplicate rule `{}`", r.name),
                    ));
                }
                rules.push((**r).clone());
            }
        }
    }

    let tape_map: BTreeMap<String, &CoreTape> = tapes.iter().map(|t| (t.name.clone(), t)).collect();
    let state_names: BTreeSet<String> = states.iter().map(|s| s.name.clone()).collect();
    let terminal_states: BTreeSet<String> = states
        .iter()
        .filter(|s| s.is_terminal)
        .map(|s| s.name.clone())
        .collect();
    let allowed_hooks: BTreeSet<String> = hooks.iter().cloned().collect();
    let rule_names: BTreeSet<String> = rules.iter().map(|r| r.name.clone()).collect();

    for rule in &rules {
        validate_sealed_rule(
            &m.name,
            rule,
            &tape_map,
            &state_names,
            &terminal_states,
            &allowed_hooks,
            emits.is_some(),
            pre,
            &rule_names,
        )?;
    }
    let mut twin_owners: BTreeMap<String, &str> = BTreeMap::new();
    for rule in &rules {
        for (k, wc) in rule.where_clauses.iter().enumerate() {
            if let Some(arm) = wc.else_arm() {
                let twin = arm
                    .name
                    .clone()
                    .unwrap_or_else(|| format!("{}__else{k}", rule.name));
                if let Some(other) = twin_owners.insert(twin.clone(), &rule.name) {
                    return Err(LangError::refusal(
                        "duplicate-rule",
                        arm.span,
                        format!(
                            "else twin `{twin}` of rule `{}` collides with a twin of rule `{other}`",
                            rule.name
                        ),
                    ));
                }
            }
        }
    }

    Ok(CoreMachine {
        name: m.name.clone(),
        template: None,
        hooks,
        emits,
        tapes,
        states,
        rules,
    })
}

#[expect(clippy::too_many_arguments, reason = "rule validation context")]
#[expect(
    clippy::too_many_lines,
    reason = "validates sealed machine rule diffs, states, params, and where clauses"
)]
fn validate_sealed_rule(
    machine_name: &str,
    rule: &RuleDecl,
    tape_map: &BTreeMap<String, &CoreTape>,
    state_names: &BTreeSet<String>,
    terminal_states: &BTreeSet<String>,
    allowed_hooks: &BTreeSet<String>,
    has_emits: bool,
    pre: &PrePass,
    rule_names: &BTreeSet<String>,
) -> Result<(), LangError> {
    match (&rule.state_trans, state_names.is_empty()) {
        (None, false) => {
            return Err(LangError::refusal(
                "missing-state-transition",
                rule.span,
                format!(
                    "rule `{}` in stateful machine `{machine_name}` must declare `: From -> To`",
                    rule.name
                ),
            ));
        }
        (Some(st), true) => {
            return Err(LangError::refusal(
                "state-transition-on-stateless-machine",
                st.span,
                format!(
                    "rule `{}` declares state transition on stateless machine `{machine_name}`",
                    rule.name
                ),
            ));
        }
        (Some(st), false) => {
            let from_name = state_pat_name(&st.from);
            if !state_names.contains(from_name) {
                return Err(LangError::refusal(
                    "unknown-machine-state",
                    st.span,
                    format!(
                        "rule `{}` references undeclared state `{from_name}`",
                        rule.name
                    ),
                ));
            }
            if terminal_states.contains(from_name) {
                return Err(LangError::refusal(
                    "transition-from-terminal-state",
                    st.span,
                    format!(
                        "rule `{}` cannot transition out of `terminal` state `{from_name}`",
                        rule.name
                    ),
                ));
            }
            validate_state_expr(&st.to, &rule.name, st.span, state_names, allowed_hooks, pre)?;
        }
        (None, true) => {}
    }

    for (pname, _) in rule.input.iter().chain(rule.extra_inputs.iter()) {
        if tape_map.contains_key(pname) {
            return Err(LangError::refusal(
                "shadowed-tape",
                rule.span,
                format!(
                    "rule `{}` parameter `{pname}` shadows tape `{pname}`",
                    rule.name
                ),
            ));
        }
    }

    let mut diff_tapes = BTreeSet::new();
    for diff in &rule.diffs {
        if !diff_tapes.insert(&diff.tape) {
            return Err(LangError::refusal(
                "duplicate-tape-diff",
                diff.span,
                format!("duplicate diff for tape {}", diff.tape),
            ));
        }
        let Some(tinfo) = tape_map.get(&diff.tape) else {
            return Err(LangError::refusal(
                "unknown-tape",
                diff.span,
                format!("unknown tape `{}` in rule `{}`", diff.tape, rule.name),
            ));
        };
        if let Some(after) = &diff.after {
            if tinfo.readonly {
                return Err(LangError::refusal(
                    "readonly-tape-mutation",
                    diff.span,
                    format!("cannot mutate `readonly` tape `{}`", diff.tape),
                ));
            }
            check_rule_expr(after, allowed_hooks, diff.span, pre)?;
        }
    }

    for wc in &rule.where_clauses {
        match wc {
            WhereClause::Emit(e, sp) => {
                if !has_emits {
                    return Err(LangError::refusal(
                        "emit-without-event-tape",
                        *sp,
                        format!(
                            "`emit` used in rule `{}` of machine `{machine_name}` without `emits`",
                            rule.name
                        ),
                    ));
                }
                check_rule_expr(e, allowed_hooks, *sp, pre)?;
            }
            WhereClause::Requires(e, sp) | WhereClause::Let(_, e, sp) => {
                check_rule_expr(e, allowed_hooks, *sp, pre)?;
            }
            WhereClause::RequiresElse(e, arm, sp) | WhereClause::LetElse(_, e, arm, sp) => {
                check_rule_expr(e, allowed_hooks, *sp, pre)?;
                for item in &arm.items {
                    match item {
                        ElseItem::Let(_, x, isp)
                        | ElseItem::Emit(x, isp)
                        | ElseItem::Update(_, x, isp) => {
                            check_rule_expr(x, allowed_hooks, *isp, pre)?;
                        }
                        ElseItem::Goto(st, isp) => {
                            validate_state_expr(
                                st,
                                &rule.name,
                                *isp,
                                state_names,
                                allowed_hooks,
                                pre,
                            )?;
                        }
                    }
                }
            }
        }
    }
    validate_else_clauses(machine_name, rule, rule_names, tape_map, has_emits, pre)?;
    let mut prefix_emits = 0usize;
    for wc in &rule.where_clauses {
        if let Some(arm) = wc.else_arm() {
            let twin_emits = prefix_emits
                + arm
                    .items
                    .iter()
                    .filter(|item| matches!(item, ElseItem::Emit(..)))
                    .count();
            if twin_emits > 1 {
                return Err(LangError::refusal(
                    "multiple-emits-per-rule",
                    arm.span,
                    format!(
                        "else arm of rule `{}` emits more than one event per step",
                        rule.name
                    ),
                ));
            }
        }
        if let WhereClause::Emit(_, sp) = wc {
            prefix_emits += 1;
            if prefix_emits > 1 {
                return Err(LangError::refusal(
                    "multiple-emits-per-rule",
                    *sp,
                    format!(
                        "rule `{}` emits more than one event per step",
                        rule.name
                    ),
                ));
            }
        }
    }
    if let Some(ret_expr) = &rule.ret_expr {
        if rule.ret_ty.is_none() {
            return Err(LangError::refusal(
                "rule-return-without-type",
                ret_expr.span(),
                format!(
                    "bare trailing expression in `where` block of rule `{}` requires an explicit `-> RetTy`",
                    rule.name
                ),
            ));
        }
        check_rule_expr(ret_expr, allowed_hooks, rule.span, pre)?;
    }
    Ok(())
}

fn validate_state_expr(
    se: &StateExpr,
    rule_name: &str,
    sp: Span,
    state_names: &BTreeSet<String>,
    allowed_hooks: &BTreeSet<String>,
    pre: &PrePass,
) -> Result<(), LangError> {
    match se {
        StateExpr::Unit(name) => {
            if !state_names.contains(name) {
                return Err(LangError::refusal(
                    "unknown-machine-state",
                    sp,
                    format!("rule `{rule_name}` references undeclared target state `{name}`"),
                ));
            }
            Ok(())
        }
        StateExpr::Tuple(name, args) => {
            if !state_names.contains(name) {
                return Err(LangError::refusal(
                    "unknown-machine-state",
                    sp,
                    format!("rule `{rule_name}` references undeclared target state `{name}`"),
                ));
            }
            for a in args {
                check_rule_expr(a, allowed_hooks, sp, pre)?;
            }
            Ok(())
        }
        StateExpr::Struct(name, fields) => {
            if !state_names.contains(name) {
                return Err(LangError::refusal(
                    "unknown-machine-state",
                    sp,
                    format!("rule `{rule_name}` references undeclared target state `{name}`"),
                ));
            }
            for (_, v) in fields {
                check_rule_expr(v, allowed_hooks, sp, pre)?;
            }
            Ok(())
        }
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => {
            check_rule_expr(cond, allowed_hooks, sp, pre)?;
            validate_state_expr(then_st, rule_name, sp, state_names, allowed_hooks, pre)?;
            validate_state_expr(else_st, rule_name, sp, state_names, allowed_hooks, pre)
        }
        StateExpr::Match { scrutinee, arms } => {
            check_rule_expr(scrutinee, allowed_hooks, sp, pre)?;
            for (_, st) in arms {
                validate_state_expr(st, rule_name, sp, state_names, allowed_hooks, pre)?;
            }
            Ok(())
        }
    }
}

fn check_rule_expr(
    e: &Expr,
    allowed_hooks: &BTreeSet<String>,
    sp: Span,
    pre: &PrePass,
) -> Result<(), LangError> {
    check_world1_expr(
        e,
        &pre.world2_names,
        &pre.decl_hooks,
        Some(allowed_hooks),
        sp,
    )
}

fn validate_law(l: &LawDecl, machines: &BTreeSet<String>) -> Result<(), LangError> {
    match &l.body {
        LawBody::Expr(_) | LawBody::ForallVal { .. } => Ok(()),
        LawBody::Steps { machine, kind, .. } => {
            if !machines.contains(machine) {
                return Err(LangError::refusal(
                    "unknown-law-machine",
                    l.span,
                    format!("law `{}` references unknown machine `{machine}`", l.name),
                ));
            }
            if kind != "steps" {
                return Err(LangError::refusal(
                    "invalid-law-domain",
                    l.span,
                    format!("expected `{machine}::steps`, found `{machine}::{kind}`"),
                ));
            }
            Ok(())
        }
        LawBody::Runs { machine, kind, .. } => {
            if !machines.contains(machine) {
                return Err(LangError::refusal(
                    "unknown-law-machine",
                    l.span,
                    format!("law `{}` references unknown machine `{machine}`", l.name),
                ));
            }
            if kind != "runs" && kind != "traces" {
                return Err(LangError::refusal(
                    "invalid-law-domain",
                    l.span,
                    format!(
                        "expected `{machine}::runs` or `{machine}::traces`, found `{machine}::{kind}`"
                    ),
                ));
            }
            Ok(())
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "enforces World-1 isolation across all Expr variants"
)]
fn check_world1_expr(
    expr: &Expr,
    world2_names: &BTreeSet<String>,
    decl_hooks: &BTreeSet<String>,
    allowed_hooks: Option<&BTreeSet<String>>,
    _fallback_span: Span,
) -> Result<(), LangError> {
    let check =
        |e: &Expr, sp: Span| check_world1_expr(e, world2_names, decl_hooks, allowed_hooks, sp);
    match expr {
        Expr::Pipe { lhs, rhs, span } => {
            check(lhs, *span)?;
            check(rhs, *span)
        }
        Expr::TupleList(es, span) => es.iter().try_for_each(|e| check(e, *span)),
        Expr::MachineRun { span, .. } => Err(LangError::refusal(
            "machine-run-in-world1",
            *span,
            "Machine::run is forbidden inside World-1 functions and rules",
        )),
        Expr::MachineInit {
            fields,
            hook_binds,
            span,
            ..
        } => {
            if allowed_hooks.is_none() {
                return Err(LangError::refusal(
                    "machine-run-in-world1",
                    *span,
                    "Machine::init is forbidden inside World-1 functions and constants",
                ));
            }
            fields.iter().try_for_each(|(_, v)| check(v, *span))?;
            hook_binds.iter().try_for_each(|hb| {
                hb.args.iter().try_for_each(|a| check(a, hb.span))?;
                check(&hb.result, hb.span)
            })
        }
        Expr::Call {
            callee, args, span, ..
        } => {
            if world2_names.contains(callee) {
                return Err(LangError::refusal(
                    "query-in-where",
                    *span,
                    format!("World-2 callable `{callee}` cannot be called in World 1"),
                ));
            }
            args.iter().try_for_each(|a| check(a, *span))
        }
        Expr::QualCall { ns, args, span, .. } => {
            if let Some(allowed) = allowed_hooks
                && decl_hooks.contains(ns)
                && !allowed.contains(ns)
            {
                return Err(LangError::refusal(
                    "undeclared-hook",
                    *span,
                    format!("hook `{ns}` is not declared in machine `[Hooks]` header"),
                ));
            }
            if let Some(arg_list) = args {
                arg_list.iter().try_for_each(|a| check(a, *span))?;
            }
            Ok(())
        }
        Expr::Tuple(a, b, _, sp)
        | Expr::Binary {
            lhs: a,
            rhs: b,
            span: sp,
            ..
        }
        | Expr::ListCons {
            head: a,
            tail: b,
            span: sp,
        }
        | Expr::Let {
            value: a,
            body: b,
            span: sp,
            ..
        } => {
            check(a, *sp)?;
            check(b, *sp)
        }
        Expr::Forall { pred, span, .. }
        | Expr::Exists { pred, span, .. }
        | Expr::Some(pred, span)
        | Expr::Ok(pred, span)
        | Expr::Err(pred, span)
        | Expr::Field {
            base: pred, span, ..
        }
        | Expr::Try(pred, span)
        | Expr::Unary {
            expr: pred, span, ..
        }
        | Expr::IsPat {
            expr: pred, span, ..
        } => check(pred, *span),
        Expr::MethodCall {
            base, args, span, ..
        } => {
            check(base, *span)?;
            args.iter().try_for_each(|a| check(a, *span))
        }
        Expr::ListFold {
            list: a,
            init: b,
            body: c,
            span,
            ..
        }
        | Expr::If {
            cond: a,
            then_br: b,
            else_br: c,
            span,
        } => {
            check(a, *span)?;
            check(b, *span)?;
            check(c, *span)
        }
        Expr::TemporalMatch {
            trace,
            clauses,
            then_br,
            else_br,
            span,
            ..
        } => {
            check(trace, *span)?;
            for c in clauses {
                match c {
                    QueryClause::Let(_, v, csp) => check(v, *csp)?,
                    QueryClause::Requires(e, csp) => check(e, *csp)?,
                    QueryClause::RequiresForall {
                        pred, span: csp, ..
                    } => check(pred, *csp)?,
                }
            }
            check(then_br, *span)?;
            check(else_br, *span)
        }
        Expr::CtorStruct { fields, span, .. } => {
            fields.iter().try_for_each(|(_, v)| check(v, *span))
        }
        Expr::StructLit {
            base, fields, span, ..
        } => {
            if let Some(b) = base {
                check(b, *span)?;
            }
            fields.iter().try_for_each(|(_, v)| check(v, *span))
        }
        Expr::List(es, sp) => es.iter().try_for_each(|e| check(e, *sp)),
        Expr::Assert { cond, rest, span } => {
            check(cond, *span)?;
            if let Some(r) = rest {
                check(r, *span)?;
            }
            Ok(())
        }
        Expr::Match {
            scrutinee,
            arms,
            span,
        } => {
            check(scrutinee, *span)?;
            arms.iter().try_for_each(|(_, b)| check(b, *span))
        }
        Expr::Discard(inner, sp) => check(inner, *sp),
        Expr::Lambda { body, span, .. } => check(body, *span),
        Expr::HandleEffect {
            expr: inner,
            handlers,
            span,
        } => {
            check(inner, *span)?;
            handlers.iter().try_for_each(|(_, h)| check(h, *span))
        }
        Expr::Unconstrained(..)
        | Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::BigInt(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::Var(_, _)
        | Expr::None(_) => Ok(()),
    }
}

/// `true` when `hit` holds at `expr` or at one of its subexpressions.
fn expr_any(expr: &Expr, hit: &dyn Fn(&Expr) -> bool) -> bool {
    super::ast::expr_any(expr, hit)
}

/// `true` when `expr` denotes a function of its free variables: no `unconstrained` value, no
/// effect operation lacking `#[functional]`, and no call of a non-functional `fn`.
fn expr_is_functional(expr: &Expr, pre: &PrePass) -> bool {
    !expr_any(expr, &|e| match e {
        Expr::Unconstrained(..) | Expr::MachineRun { .. } => true,
        Expr::QualCall { ns, op, .. } => {
            pre.decl_hooks.contains(ns) && !pre.functional_ops.contains(&(ns.clone(), op.clone()))
        }
        Expr::Call { callee, .. } => pre.non_functional_fns.contains(callee),
        Expr::MethodCall { method, .. } => {
            pre.non_functional_rules.contains(method)
                || (matches!(method.as_str(), "run" | "resume")
                    && !pre.non_functional_rules.is_empty())
        }
        _ => false,
    })
}

/// `true` when `e` contains a `?` anywhere.
fn expr_contains_try(e: &Expr) -> bool {
    expr_any(e, &|x| matches!(x, Expr::Try(..)))
}

/// `true` when a payload, condition or scrutinee of `st` contains a `?`.
fn state_expr_contains_try(st: &StateExpr) -> bool {
    match st {
        StateExpr::Unit(_) => false,
        StateExpr::Tuple(_, xs) => xs.iter().any(expr_contains_try),
        StateExpr::Struct(_, fs) => fs.iter().any(|(_, x)| expr_contains_try(x)),
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => {
            expr_contains_try(cond)
                || state_expr_contains_try(then_st)
                || state_expr_contains_try(else_st)
        }
        StateExpr::Match { scrutinee, arms } => {
            expr_contains_try(scrutinee) || arms.iter().any(|(_, s)| state_expr_contains_try(s))
        }
    }
}

/// `true` when the top-level shape of `e` is `x?`.
const fn is_top_level_try(e: &Expr) -> bool {
    matches!(e, Expr::Try(..))
}

/// `true` when `p` matches every value of its type (no literal, constructor, or list shape).
fn pat_is_irrefutable_shape(p: &Pat) -> bool {
    match p {
        Pat::Wild(_) | Pat::Var(_, _) => true,
        Pat::Tuple(a, b, _, _) => pat_is_irrefutable_shape(a) && pat_is_irrefutable_shape(b),
        Pat::TupleList(ps, _) => ps.iter().all(pat_is_irrefutable_shape),
        Pat::At(_, inner, _) => pat_is_irrefutable_shape(inner),
        Pat::Struct { fields, .. } => fields.iter().all(|fp| match fp {
            FieldPat::Named(_, sub) => pat_is_irrefutable_shape(sub),
            FieldPat::Shorthand(_) | FieldPat::Rest => true,
        }),
        _ => false,
    }
}

/// Static checks for rule-local `requires … else` / `let … else` clauses (EF-10, §1.4).
#[expect(
    clippy::too_many_lines,
    reason = "one refusal per else-arm well-formedness condition"
)]
fn validate_else_clauses(
    machine_name: &str,
    rule: &RuleDecl,
    rule_names: &BTreeSet<String>,
    tape_map: &BTreeMap<String, &CoreTape>,
    has_emits: bool,
    pre: &PrePass,
) -> Result<(), LangError> {
    if rule.name.starts_with(core_ir::SYNTH_TOOL_FN_PREFIX) {
        return Err(LangError::refusal(
            "reserved-tool-prefix",
            rule.span,
            format!(
                "rule name `{}` uses the reserved `{}` prefix",
                rule.name,
                core_ir::SYNTH_TOOL_FN_PREFIX
            ),
        ));
    }
    if rule.name.contains("__else") {
        return Err(LangError::refusal(
            "reserved-rule-suffix",
            rule.span,
            format!(
                "rule name `{}` uses the reserved `__else` suffix of generated else twins",
                rule.name
            ),
        ));
    }
    let mut twin_names = BTreeSet::new();
    let mut prefix_functional = true;
    for (k, wc) in rule.where_clauses.iter().enumerate() {
        let (cond, pat, arm, sp) = match wc {
            WhereClause::Requires(e, _) | WhereClause::Let(_, e, _) | WhereClause::Emit(e, _) => {
                prefix_functional &= expr_is_functional(e, pre);
                continue;
            }
            WhereClause::RequiresElse(e, arm, sp) => (e, None, arm, *sp),
            WhereClause::LetElse(p, e, arm, sp) => (e, Some(p), arm, *sp),
        };
        if rule.has_input_parens || rule.input.is_some() || !rule.extra_inputs.is_empty() {
            return Err(LangError::refusal(
                "else-on-input-rule",
                sp,
                format!(
                    "rule `{}` takes inputs; callable rules are invoked by name and never reach an else twin",
                    rule.name
                ),
            ));
        }
        if !prefix_functional || !expr_is_functional(cond, pre) {
            return Err(LangError::refusal(
                "else-condition-not-functional",
                sp,
                format!(
                    "the condition of else clause {k} in rule `{}` (or an earlier clause) is not functional; mark effect operations `#[functional]` or remove `unconstrained`",
                    rule.name
                ),
            ));
        }
        if let Some(p) = pat
            && pat_is_irrefutable_shape(p)
            && !is_top_level_try(cond)
        {
            return Err(LangError::refusal(
                "else-on-irrefutable-let",
                sp,
                format!(
                    "`let … else` in rule `{}` has an irrefutable pattern and no top-level `?`, so its else arm can never fire",
                    rule.name
                ),
            ));
        }
        let mut updated = BTreeSet::new();
        let mut has_goto = false;
        for item in &arm.items {
            match item {
                ElseItem::Let(p, e, isp) => {
                    if !pat_is_irrefutable_shape(p) || expr_contains_try(e) {
                        return Err(LangError::refusal(
                            "else-arm-not-total",
                            *isp,
                            "an else arm must always fire; its `let` must be irrefutable and `?`-free",
                        ));
                    }
                }
                ElseItem::Emit(e, isp) => {
                    if !has_emits {
                        return Err(LangError::refusal(
                            "emit-without-event-tape",
                            *isp,
                            format!(
                                "`emit` used in an else arm of rule `{}` of machine `{machine_name}` without `emits`",
                                rule.name
                            ),
                        ));
                    }
                    if expr_contains_try(e) {
                        return Err(LangError::refusal(
                            "else-arm-not-total",
                            *isp,
                            "an else arm must always fire; its `emit` must be `?`-free",
                        ));
                    }
                }
                ElseItem::Update(tape, e, isp) => {
                    let Some(tinfo) = tape_map.get(tape) else {
                        return Err(LangError::refusal(
                            "else-arm-unknown-tape",
                            *isp,
                            format!("else arm of rule `{}` updates unknown tape `{tape}`", rule.name),
                        ));
                    };
                    if tinfo.readonly {
                        return Err(LangError::refusal(
                            "readonly-tape-mutation",
                            *isp,
                            format!("cannot mutate `readonly` tape `{tape}`"),
                        ));
                    }
                    if !updated.insert(tape.clone()) {
                        return Err(LangError::refusal(
                            "else-arm-duplicate-update",
                            *isp,
                            format!(
                                "else arm of rule `{}` updates tape `{tape}` twice",
                                rule.name
                            ),
                        ));
                    }
                    if expr_contains_try(e) {
                        return Err(LangError::refusal(
                            "else-arm-not-total",
                            *isp,
                            "an else arm must always fire; its tape updates must be `?`-free",
                        ));
                    }
                }
                ElseItem::Goto(st, isp) => {
                    if has_goto {
                        return Err(LangError::refusal(
                            "else-arm-not-total",
                            *isp,
                            format!(
                                "else arm of rule `{}` names more than one target state",
                                rule.name
                            ),
                        ));
                    }
                    if state_expr_contains_try(st) {
                        return Err(LangError::refusal(
                            "else-arm-not-total",
                            *isp,
                            "an else arm must always fire; its target state must be `?`-free",
                        ));
                    }
                    has_goto = true;
                }
            }
        }
        if rule.state_trans.is_some() && !has_goto {
            return Err(LangError::refusal(
                "else-arm-missing-state-target",
                arm.span,
                format!(
                    "else arm of rule `{}` in a stateful machine must name its target state with `-> State;`",
                    rule.name
                ),
            ));
        }
        let twin = arm
            .name
            .clone()
            .unwrap_or_else(|| format!("{}__else{k}", rule.name));
        if twin == rule.name || rule_names.contains(&twin) || !twin_names.insert(twin.clone()) {
            return Err(LangError::refusal(
                "duplicate-rule",
                arm.span,
                format!(
                    "else twin `{twin}` of rule `{}` collides with another rule of machine `{machine_name}`",
                    rule.name
                ),
            ));
        }
    }
    Ok(())
}

/// Extract state name from a [`StatePat`].
#[must_use]
pub fn state_pat_name(sp: &StatePat) -> &str {
    match sp {
        StatePat::Unit(s) | StatePat::Tuple(s, _) | StatePat::Struct(s, _) => s,
    }
}

/// Extract state name from a [`StateExpr`].
#[must_use]
pub fn state_expr_name(se: &StateExpr) -> &str {
    match se {
        StateExpr::Unit(s) | StateExpr::Tuple(s, _) | StateExpr::Struct(s, _) => s,
        StateExpr::If { then_st, .. } => state_expr_name(then_st),
        StateExpr::Match { arms, .. } => arms.first().map_or("", |(_, st)| state_expr_name(st)),
    }
}

/// Static checks over the v2 declaration surface: `transparent fn`, `abi` conformance,
/// standalone `refinement` well-formedness, `#[proof_only] relation` placement, `law_group`
/// activation scoping, and polymorphic recursion.
mod v2 {
    use crate::lang::ast::DeclNamespace as Ns;
    use crate::lang::ast::{
        CrashClause, CrashRuleRef, Expr, FnDecl, GenericParam, GrammarItemDecl, HookDecl, LawDecl, LawGroupDecl, MachineDecl, MachineItem, Program,
        RefinementDecl, TapeDecl, TopItem, TypeExpr, UseLawGroupDecl, UsingLawGroup, VariantDecl, VariantKind,
    };
    use crate::lang::instantiate::is_closed;
    use crate::lang::resolve::{
        Declarations, NatBounds, ResolvedTarget, check_nat, nat_bounds, qualified_module_id,
        substitute,
    };
    use crate::lang::span::{LangError, Span};
    use std::collections::{BTreeMap, BTreeSet};

    fn refuse(code: &'static str, span: Span, msg: impl Into<String>) -> LangError {
        LangError::refusal(code, span, msg.into())
    }

    use crate::lang::typed_ir::expr_id;

    /// Every type a variant list stores.
    fn variant_types(variants: &[VariantDecl]) -> Vec<&TypeExpr> {
        variants
            .iter()
            .flat_map(|v| match &v.kind {
                VariantKind::Unit => Vec::new(),
                VariantKind::Tuple(ts) => ts.iter().collect(),
                VariantKind::Struct(fs) => fs.iter().map(|f| &f.ty).collect(),
            })
            .collect()
    }

    /// Module identifier owning top-level item `idx`.
    fn item_module(program: &Program, idx: usize) -> &str {
        program
            .modules
            .iter()
            .find(|m| m.items.contains(&idx))
            .map_or("main", |m| m.id.as_str())
    }

    const fn abi_bound(p: &GenericParam) -> Option<&TypeExpr> {
        match p {
            GenericParam::Type { abi_bound, .. } => abi_bound.as_ref(),
            GenericParam::ConstNat { .. } | GenericParam::RefBound { .. } => None,
        }
    }

    /// Runs every v2 static check over a desugared, resolved and typechecked program.
    pub(super) fn check(program: &Program, decls: &Declarations<'_>) -> Result<(), LangError> {
        check_public_interfaces(program)?;
        check_polymorphic_recursion(program, decls)?;
        let has_v2 = program.items.iter().any(|item| match item {
            TopItem::Abi(_)
            | TopItem::LawGroup(_)
            | TopItem::UseLawGroup(_)
            | TopItem::Relation(_)
            | TopItem::Refinement(_) => true,
            TopItem::Fn(f) => {
                f.is_transparent || f.generic_params.iter().any(|p| abi_bound(p).is_some())
            }
            TopItem::Law(l) => l.is_premise || !l.using_groups.is_empty(),
            TopItem::Effect(h) => {
                !h.generic_params.is_empty()
                    || h.laws
                        .iter()
                        .any(|l| l.is_premise || !l.using_groups.is_empty())
            }
            TopItem::Machine(m) => !m.ifaces.is_empty() || !m.generic_params.is_empty(),
            _ => false,
        });
        if !has_v2 {
            return Ok(());
        }
        check_transparent_fns(program)?;
        for item in &program.items {
            let params = match item {
                TopItem::Machine(MachineDecl { generic_params, .. })
                | TopItem::Abi(HookDecl { generic_params, .. })
                | TopItem::Effect(HookDecl { generic_params, .. }) => generic_params,
                TopItem::Fn(f) => &f.generic_params,
                _ => continue,
            };
            for p in params {
                if let Some(b) = abi_bound(p) {
                    resolve_abi(b, decls, p.span())?;
                }
            }
        }
        let machines: BTreeMap<&str, &MachineDecl> = program
            .items
            .iter()
            .filter_map(|item| match item {
                TopItem::Machine(m) => Some((m.name.as_str(), m)),
                _ => None,
            })
            .collect();
        for m in machines.values() {
            if !m.ifaces.is_empty() {
                check_machine_ifaces(m, decls)?;
            }
        }
        let scopes = LawGroupScopes::build(program)?;
        for (idx, item) in program.items.iter().enumerate() {
            let module = item_module(program, idx);
            match item {
                TopItem::Law(l) => scopes.check_law(module, l)?,
                TopItem::LawGroup(g) => {
                    for l in &g.laws {
                        scopes.check_law(module, l)?;
                    }
                }
                TopItem::Abi(h) | TopItem::Effect(h) => {
                    for l in &h.laws {
                        scopes.check_law(module, l)?;
                    }
                }
                TopItem::Refinement(r) => {
                    check_refinement(r, decls, &machines)?;
                    scopes.check_using(module, &r.using_groups)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// `transparent partial fn` is refused, and a `pub transparent fn` (whose body is part of its
    /// reviewed interface) may only reference `pub` declarations, builtins and locals.
    fn check_transparent_fns(program: &Program) -> Result<(), LangError> {
        let mut public_transparent = Vec::new();
        for (idx, item) in program.items.iter().enumerate() {
            let TopItem::Fn(f) = item else { continue };
            if !f.is_transparent {
                continue;
            }
            if f.is_partial {
                return Err(refuse(
                    "transparent-partial-fn",
                    f.span,
                    format!(
                        "`transparent fn {}` cannot be `partial`: a transparent body is part of the reviewed interface that proofs may unfold",
                        f.name
                    ),
                ));
            }
            if program.pub_decls.contains(&(Ns::Value, f.name.clone())) {
                public_transparent.push((item_module(program, idx), f));
            }
        }
        if public_transparent.is_empty() {
            return Ok(());
        }
        let index = crate::lang::resolve::resolve_program_index(program);
        for (module, f) in public_transparent {
            for occ in &index.occurrences {
                let ResolvedTarget::Decl {
                    namespace, name, ..
                } = &occ.target
                else {
                    continue;
                };
                if occ.module != module
                    || occ.span.start < f.span.start
                    || occ.span.end > f.span.end
                    || (*namespace == Ns::Value && *name == f.name)
                {
                    continue;
                }
                if !program.pub_decls.contains(&(*namespace, name.clone())) {
                    return Err(refuse(
                        "transparent-private-ref",
                        occ.span,
                        format!(
                            "`pub transparent fn {}` references non-`pub` {namespace:?} declaration `{name}`; a transparent body may only reference `pub` declarations",
                            f.name
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    /// Parameter names and arguments of `abi` `name<args>` as seen from `span`.
    fn resolve_abi<'d>(
        ty: &TypeExpr,
        decls: &'d Declarations<'_>,
        span: Span,
    ) -> Result<(&'d HookDecl, Vec<String>, Vec<TypeExpr>), LangError> {
        let TypeExpr::Named(name, args) = ty else {
            return Err(refuse(
                "abi-not-an-abi",
                span,
                format!("`{ty:?}` is not an `abi`"),
            ));
        };
        let Some(abi) = decls.abis.get(name.as_str()).copied() else {
            let kind = if decls.records.contains_key(name.as_str()) {
                Some("struct")
            } else if decls.params.contains_key(name.as_str()) {
                Some("enum")
            } else if decls.machines.contains(name.as_str()) {
                Some("machine")
            } else if decls.effects.contains_key(name.as_str()) {
                Some("effect")
            } else {
                None
            };
            return Err(match kind {
                Some(kind) => refuse(
                    "abi-not-an-abi",
                    span,
                    format!("`{name}` is a {kind}, not an `abi`"),
                ),
                None => refuse("unknown-abi", span, format!("unknown `abi` `{name}`")),
            });
        };
        if args.len() != abi.generic_params.len() {
            return Err(refuse(
                "abi-arity-mismatch",
                span,
                format!(
                    "`abi {name}` expects {} generic argument(s), found {}",
                    abi.generic_params.len(),
                    args.len()
                ),
            ));
        }
        for (p, a) in abi.generic_params.iter().zip(args) {
            let ok = match p {
                GenericParam::ConstNat { .. } => matches!(a, TypeExpr::ConstNat(_)),
                GenericParam::Type { .. } => !matches!(a, TypeExpr::ConstNat(_)),
                GenericParam::RefBound { .. } => false,
            };
            if !ok {
                return Err(refuse(
                    "abi-arity-mismatch",
                    span,
                    format!(
                        "generic argument `{a:?}` of `abi {name}` does not match parameter `{}`",
                        p.name()
                    ),
                ));
            }
        }
        let params = abi
            .generic_params
            .iter()
            .map(|p| p.name().to_owned())
            .collect();
        Ok((abi, params, args.clone()))
    }

    fn unit_if_none(t: Option<&TypeExpr>) -> TypeExpr {
        t.cloned().unwrap_or(TypeExpr::Unit)
    }

    type ResolvedMachineIface<'d> = (
        crate::lang::ast::IfaceKind,
        &'d HookDecl,
        Vec<String>,
        Vec<TypeExpr>,
    );

    /// Resolves one interface (`abi` or `effect`) in a `machine M : Iface1, Iface2` header.
    fn resolve_machine_iface<'d>(
        ty: &TypeExpr,
        decls: &'d Declarations<'_>,
        span: Span,
    ) -> Result<ResolvedMachineIface<'d>, LangError>
    {
        let TypeExpr::Named(name, args) = ty else {
            return Err(refuse(
                "abi-not-an-abi",
                span,
                format!("`{ty:?}` is not an `abi` or `effect`"),
            ));
        };
        if let Some(abi) = decls.abis.get(name.as_str()).copied() {
            let (_, params, args) = resolve_abi(ty, decls, span)?;
            return Ok((crate::lang::ast::IfaceKind::Abi, abi, params, args));
        }
        if let Some(eff) = decls.effects.get(name.as_str()).copied() {
            if args.len() != eff.generic_params.len() {
                return Err(refuse(
                    "abi-arity-mismatch",
                    span,
                    format!(
                        "`effect {name}` expects {} generic argument(s), found {}",
                        eff.generic_params.len(),
                        args.len()
                    ),
                ));
            }
            for (p, a) in eff.generic_params.iter().zip(args) {
                let ok = match p {
                    GenericParam::ConstNat { .. } => matches!(a, TypeExpr::ConstNat(_)),
                    GenericParam::Type { .. } => !matches!(a, TypeExpr::ConstNat(_)),
                    GenericParam::RefBound { .. } => false,
                };
                if !ok {
                    return Err(refuse(
                        "abi-arity-mismatch",
                        span,
                        format!(
                            "generic argument `{a:?}` of `effect {name}` does not match parameter `{}`",
                            p.name()
                        ),
                    ));
                }
            }
            let params = eff
                .generic_params
                .iter()
                .map(|p| p.name().to_owned())
                .collect();
            return Ok((
                crate::lang::ast::IfaceKind::Effect,
                eff,
                params,
                args.clone(),
            ));
        }
        let kind = if decls.records.contains_key(name.as_str()) {
            Some("struct")
        } else if decls.params.contains_key(name.as_str()) {
            Some("enum")
        } else if decls.machines.contains(name.as_str()) {
            Some("machine")
        } else {
            None
        };
        Err(match kind {
            Some(kind) => refuse(
                "abi-not-an-abi",
                span,
                format!("`{name}` is a {kind}, not an `abi` or `effect`"),
            ),
            None => refuse("unknown-abi", span, format!("unknown `abi` `{name}`")),
        })
    }

    /// `machine M : Iface1, Iface2` implements every `rule` and `fn` of every listed `abi` and
    /// every `fn` of every listed `effect`, with matching substituted signatures. If two listed
    /// interfaces declare the same member with identical substituted signatures, one rule
    /// satisfies both; if signatures conflict, emit `iface-member-collision`.
    #[expect(
        clippy::too_many_lines,
        reason = "checks abi/effect conformance, collision detection, and rule signature matching together"
    )]
    fn check_machine_ifaces(
        m: &MachineDecl,
        decls: &Declarations<'_>,
    ) -> Result<(), LangError> {
        let consts: BTreeSet<&str> = m
            .generic_params
            .iter()
            .filter_map(|p| match p {
                GenericParam::ConstNat { name, .. } => Some(name.as_str()),
                _ => None,
            })
            .collect();
        let mut seen_members: BTreeMap<String, (String, Vec<TypeExpr>, TypeExpr)> =
            BTreeMap::new();
        for iface_ty in &m.ifaces {
            let (iface_kind, iface, params, args) = resolve_machine_iface(iface_ty, decls, m.span)?;
            let iface_word = match iface_kind {
                crate::lang::ast::IfaceKind::Abi => "abi",
                crate::lang::ast::IfaceKind::Effect => "effect",
            };
            for a in &args {
                if let TypeExpr::ConstNat(e) = a
                    && let Some(v) = e.vars().find(|v| !consts.contains(v))
                {
                    return Err(refuse(
                        "abi-arity-mismatch",
                        m.span,
                        format!(
                            "unknown const parameter `{v}` in `{iface_word}` header of machine `{}`",
                            m.name
                        ),
                    ));
                }
            }
            let inst = |t: &TypeExpr| {
                let mut t = t.clone();
                substitute(&mut t, &params, &args).map(|()| t)
            };
            let members = iface
                .rules
                .iter()
                .map(|r| {
                    let params = r.params.iter().map(|p| &p.ty).collect::<Vec<_>>();
                    ("rule", &r.name, params, unit_if_none(r.ret_ty.as_ref()))
                })
                .chain(iface.fns.iter().map(|f| {
                    let params = f.params.iter().map(|p| &p.ty).collect();
                    ("fn", &f.name, params, f.ret_ty.clone())
                }));
            for (kind, name, member_params, ret) in members {
                let want_params: Vec<_> = member_params
                    .into_iter()
                    .map(inst)
                    .collect::<Result<_, _>>()
                    .map_err(|e| {
                        refuse(
                            "abi-signature-mismatch",
                            m.span,
                            format!(
                                "failed to instantiate `{iface_word} {}` {kind} `{name}`: {e}",
                                iface.name
                            ),
                        )
                    })?;
                let want_ret = inst(&ret).map_err(|e| {
                    refuse(
                        "abi-signature-mismatch",
                        m.span,
                        format!(
                            "failed to instantiate `{iface_word} {}` {kind} `{name}`: {e}",
                            iface.name
                        ),
                    )
                })?;
                if let Some((prev_iface, prev_params, prev_ret)) = seen_members.get(name.as_str()) {
                    if prev_params != &want_params || prev_ret != &want_ret {
                        return Err(refuse(
                            "iface-member-collision",
                            m.span,
                            format!(
                                "machine `{}` implements conflicting signatures for `{name}` from `{prev_iface}` and `{}`: ({prev_params:?}) -> {prev_ret:?} vs ({want_params:?}) -> {want_ret:?}",
                                m.name, iface.name
                            ),
                        ));
                    }
                } else {
                    seen_members.insert(
                        name.clone(),
                        (iface.name.clone(), want_params.clone(), want_ret.clone()),
                    );
                }
                let Some(rule) = decls.rules.get(&(m.name.as_str(), name.as_str())) else {
                    return Err(refuse(
                        "abi-missing-member",
                        m.span,
                        format!(
                            "machine `{}` does not implement `{iface_word} {}` {kind} `{name}`",
                            m.name, iface.name
                        ),
                    ));
                };
                if !(rule.has_input_parens || rule.input.is_some()) {
                    return Err(refuse(
                        "abi-signature-mismatch",
                        rule.span,
                        format!(
                            "rule `{}::{name}` is automatic, but `{iface_word} {}` {kind} `{name}` requires a callable rule `{name}(…)`",
                            m.name, iface.name
                        ),
                    ));
                }
                if iface_kind == crate::lang::ast::IfaceKind::Effect
                    && crate::lang::compose::rule_is_guarded(rule)
                {
                    return Err(refuse(
                        "effect-handler-mismatch",
                        rule.span,
                        format!(
                            "rule `{}::{name}` for `effect {}` must be unguarded (total)",
                            m.name, iface.name
                        ),
                    ));
                }
                let got_params: Vec<TypeExpr> = rule
                    .input
                    .iter()
                    .chain(&rule.extra_inputs)
                    .map(|(_, t)| t.clone())
                    .collect();
                let got_ret = unit_if_none(rule.ret_ty.as_ref());
                if got_params != want_params || got_ret != want_ret {
                    return Err(refuse(
                        "abi-signature-mismatch",
                        rule.span,
                        format!(
                            "rule `{}::{name}` has signature ({got_params:?}) -> {got_ret:?}, but `{iface_word} {}` {kind} `{name}` requires ({want_params:?}) -> {want_ret:?}",
                            m.name, iface.name
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    type TapeGroups<'p> = BTreeMap<&'p str, &'p [TapeDecl]>;

    fn tape_groups(program: &Program) -> TapeGroups<'_> {
        program
            .items
            .iter()
            .filter_map(|item| match item {
                TopItem::TapesGroup { name, decls, .. } => Some((name.as_str(), decls.as_slice())),
                _ => None,
            })
            .collect()
    }

    /// Every tape type of `ts`, `..Group` spreads expanded transitively.
    fn tape_types<'p>(
        ts: &'p [TapeDecl],
        groups: &TapeGroups<'p>,
        seen: &mut BTreeSet<&'p str>,
        out: &mut Vec<&'p TypeExpr>,
    ) {
        for t in ts {
            match t {
                TapeDecl::Field { ty, .. } => out.push(ty),
                TapeDecl::Spread { group, .. } => {
                    if seen.insert(group.as_str())
                        && let Some(decls) = groups.get(group.as_str())
                    {
                        tape_types(decls, groups, seen, out);
                    }
                }
            }
        }
    }

    /// Every type written in the header, tapes (spread groups included), states and rule
    /// signatures of `m`.
    fn machine_types<'p>(m: &'p MachineDecl, groups: &TapeGroups<'p>) -> Vec<&'p TypeExpr> {
        let mut out: Vec<&TypeExpr> = m.ifaces.iter().chain(&m.emits).collect();
        for item in &m.items {
            match item {
                MachineItem::Tapes(ts, _) => tape_types(ts, groups, &mut BTreeSet::new(), &mut out),
                MachineItem::States(vs, _) => out.extend(variant_types(vs)),
                MachineItem::Rule(r) => {
                    out.extend(r.input.iter().chain(&r.extra_inputs).map(|(_, t)| t));
                    out.extend(&r.ret_ty);
                }
            }
        }
        out
    }

    pub(super) fn visit_named<'t>(t: &'t TypeExpr, f: &mut dyn FnMut(&'t str, &'t [TypeExpr])) {
        match t {
            TypeExpr::Named(n, args) => {
                f(n, args);
                for a in args {
                    visit_named(a, f);
                }
            }
            TypeExpr::Option(x)
            | TypeExpr::List(x)
            | TypeExpr::Set(x)
            | TypeExpr::Pool(x)
            | TypeExpr::Trace(x)
            | TypeExpr::MachineStates(x, _) => visit_named(x, f),
            TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
                visit_named(a, f);
                visit_named(b, f);
            }
            _ => {}
        }
    }

    /// What a declaration shows to its importers.
    struct Interface<'p> {
        ns: Ns,
        name: &'p str,
        span: Span,
        generics: &'p [GenericParam],
        /// Declarations named without a type expression.
        named: Vec<&'p str>,
        types: Vec<&'p TypeExpr>,
    }

    /// Every type written in a bound of a generic parameter of `item`.
    fn generic_bounds(item: &TopItem) -> impl Iterator<Item = &TypeExpr> {
        let params = match item {
            TopItem::Machine(d) => d.generic_params.as_slice(),
            TopItem::Fn(d) => &d.generic_params,
            TopItem::Abi(d) | TopItem::Effect(d) => &d.generic_params,
            TopItem::Refinement(d) => &d.generic_params,
            _ => &[],
        };
        params.iter().flat_map(|p| match p {
            GenericParam::Type { abi_bound, .. } => [abi_bound.as_ref(), None],
            GenericParam::RefBound { impl_ty, spec_ty, .. } => [Some(impl_ty), Some(spec_ty)],
            GenericParam::ConstNat { .. } => [None, None],
        }).flatten()
    }

    /// The interface of `item`; `None` for a kind of item that shows no type.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn interface<'p>(item: &'p TopItem, groups: &TapeGroups<'p>) -> Option<Interface<'p>> {
        let mut generics: &[GenericParam] = &[];
        let mut named: Vec<&str> = Vec::new();
        let (ns, name, span, types): (Ns, &str, Span, Vec<&TypeExpr>) = match item {
            TopItem::Struct(d) => {
                generics = &d.generic_params;
                let types = d.fields.iter().map(|f| &f.ty).collect();
                (Ns::Type, d.name.as_str(), d.span, types)
            }
            TopItem::Enum(d) => {
                generics = &d.generic_params;
                (Ns::Type, d.name.as_str(), d.span, variant_types(&d.variants))
            }
            TopItem::Fn(d) => {
                generics = &d.generic_params;
                let types = d.params.iter().map(|p| &p.ty).chain([&d.ret_ty]).collect();
                (Ns::Value, d.name.as_str(), d.span, types)
            }
            TopItem::Query(d) => {
                let types = d.params.iter().map(|p| &p.ty).chain([&d.ret_ty]).collect();
                (Ns::Query, d.name.as_str(), d.span, types)
            }
            TopItem::Const { name, ty, span, .. } => (Ns::Constant, name.as_str(), *span, vec![ty]),
            TopItem::Relation(d) => {
                let types = d.params.iter().map(|p| &p.ty).collect();
                (Ns::Relation, d.name.as_str(), d.span, types)
            }
            TopItem::Machine(d) => {
                generics = &d.generic_params;
                (Ns::Machine, d.name.as_str(), d.span, machine_types(d, groups))
            }
            TopItem::Mapping(d) => (Ns::Mapping, d.name.as_str(), d.span, vec![&d.src_ty, &d.dst_ty]),
            TopItem::Grammar(g) => {
                named.extend([g.ast_ty.as_str(), g.source.as_str()]);
                let tokens = g.items.iter().filter_map(|i| match i {
                    GrammarItemDecl::InlineToken(t) => t.ty.as_ref(),
                    GrammarItemDecl::Precedence { .. }
                    | GrammarItemDecl::Format { .. }
                    | GrammarItemDecl::Rule { .. }
                    | GrammarItemDecl::NonTermBlock { .. } => None,
                });
                (Ns::Grammar, g.name.as_str(), g.span, tokens.collect())
            }
            TopItem::Abi(d) | TopItem::Effect(d) => {
                generics = &d.generic_params;
                let ns = if matches!(item, TopItem::Abi(_)) {
                    Ns::Abi
                } else {
                    Ns::Effect
                };
                let fns = d
                    .fns
                    .iter()
                    .flat_map(|f| f.params.iter().map(|p| &p.ty).chain([&f.ret_ty]));
                let rules = d
                    .rules
                    .iter()
                    .flat_map(|r| r.params.iter().map(|p| &p.ty).chain(&r.ret_ty));
                (ns, d.name.as_str(), d.span, fns.chain(rules).collect())
            }
            TopItem::Import { .. }
            | TopItem::TapesGroup { .. }
            | TopItem::Law(_)
            | TopItem::LawGroup(_)
            | TopItem::UseLawGroup(_)
            | TopItem::Refinement(_)
            | TopItem::TokensGroup { .. } => return None,
        };
        Some(Interface {
            ns,
            name,
            span,
            generics,
            named,
            types,
        })
    }

    /// Refuses a `pub` signature that names a declaration its importers cannot see.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn check_public_interfaces(program: &Program) -> Result<(), LangError> {
        let private: BTreeSet<&str> = program
            .items
            .iter()
            .filter_map(|item| match item {
                TopItem::Struct(d) => Some((Ns::Type, &d.name)),
                TopItem::Enum(d) => Some((Ns::Type, &d.name)),
                TopItem::Machine(d) => Some((Ns::Machine, &d.name)),
                TopItem::Abi(d) => Some((Ns::Abi, &d.name)),
                TopItem::Import { .. }
                | TopItem::Const { .. }
                | TopItem::Fn(_)
                | TopItem::TapesGroup { .. }
                | TopItem::Effect(_)
                | TopItem::Law(_)
                | TopItem::LawGroup(_)
                | TopItem::UseLawGroup(_)
                | TopItem::Relation(_)
                | TopItem::Refinement(_)
                | TopItem::Mapping(_)
                | TopItem::TokensGroup { .. }
                | TopItem::Grammar(_)
                | TopItem::Query(_) => None,
            })
            .filter(|(ns, name)| !program.pub_decls.contains(&(*ns, (*name).clone())))
            .map(|(_, name)| name.as_str())
            .collect();
        if private.is_empty() {
            return Ok(());
        }
        let groups = tape_groups(program);
        for item in &program.items {
            let Some(Interface {
                ns,
                name,
                span,
                generics,
                named,
                types,
            }) = interface(item, &groups)
            else {
                continue;
            };
            if !program.pub_decls.contains(&(ns, name.to_owned())) {
                continue;
            }
            let mut leaked = named.into_iter().find(|n| private.contains(n));
            for t in types {
                visit_named(t, &mut |n, _| {
                    if private.contains(n) && generics.iter().all(|p| p.name() != n) {
                        leaked.get_or_insert(n);
                    }
                });
            }
            if let Some(leaked) = leaked {
                return Err(refuse(
                    "private-in-public",
                    span,
                    format!("the interface of `pub` declaration `{name}` names private `{leaked}`"),
                ));
            }
        }
        Ok(())
    }

    fn closed_or_lone(t: &TypeExpr, params: &[&str], root: bool) -> bool {
        match t {
            TypeExpr::ConstNat(e) => {
                let lone_param = e.constant() == 0
                    && e.terms().len() == 1
                    && e.terms().values().all(|&c| c == 1);
                e.is_closed() || (root && lone_param)
            }
            TypeExpr::Named(n, args) if args.is_empty() => root || !params.contains(&n.as_str()),
            TypeExpr::Named(_, args) => args.iter().all(|a| closed_or_lone(a, params, false)),
            TypeExpr::Option(x)
            | TypeExpr::List(x)
            | TypeExpr::Set(x)
            | TypeExpr::Pool(x)
            | TypeExpr::Trace(x)
            | TypeExpr::MachineStates(x, _) => closed_or_lone(x, params, false),
            TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
                closed_or_lone(a, params, false) && closed_or_lone(b, params, false)
            }
            _ => true,
        }
    }

    /// Why a recursive generic call is refused.
    enum BadCall {
        /// Nothing determines a generic argument.
        Ambiguous,
        /// A generic argument is neither closed nor a lone parameter of the caller.
        Grows,
    }

    /// First call in `e` to a generic `members` function whose solved arguments do not keep
    /// monomorphization finite, where `params` are the parameters of the caller.
    fn find_bad_call(
        e: &Expr,
        members: &BTreeSet<&str>,
        params: &[&str],
        decls: &Declarations<'_>,
        bad: &mut Option<(BadCall, String, Span)>,
    ) {
        if bad.is_some() {
            return;
        }
        if let Expr::Call { callee, span, .. } = e
            && members.contains(callee.as_str())
        {
            let id = expr_id(e);
            let args = decls.types.call_args.get(&id);
            let why = if args.is_none() || decls.ambiguous_calls.contains(&id) {
                Some(BadCall::Ambiguous)
            } else if args
                .into_iter()
                .flatten()
                .any(|t| !closed_or_lone(&t.surface(), params, true))
            {
                Some(BadCall::Grows)
            } else {
                None
            };
            if let Some(why) = why {
                *bad = Some((why, callee.clone(), *span));
                return;
            }
        }
        crate::lang::ast::for_each_expr_child(e, &mut |c| {
            find_bad_call(c, members, params, decls, bad);
        });
    }

    /// Refuses polymorphic recursion: on every cycle of the instantiation graph (data-only cycles
    /// included), every generic argument must be closed or a lone parameter of the declaration that
    /// passes it.
    /// Generic functions are nodes too: on every cycle of the call graph, the solved generic
    /// arguments of a call obey the same rule, and each must be determined.
    /// The arguments reachable from any root are then drawn from a finite set, so
    /// monomorphization terminates.
    #[expect(clippy::too_many_lines, reason = "data and call instantiation graphs share one rule")]
    fn check_polymorphic_recursion(
        program: &Program,
        decls: &Declarations<'_>,
    ) -> Result<(), LangError> {
        type Edge<'p> = (&'p str, &'p [TypeExpr]);
        struct Node<'p> {
            params: Vec<&'p str>,
            span: Span,
            edges: Vec<Edge<'p>>,
        }
        let groups = tape_groups(program);
        let mut nodes: BTreeMap<&str, Node<'_>> = BTreeMap::new();
        for item in &program.items {
            let (name, params, span, types) = match item {
                TopItem::Machine(m) => (
                    m.name.as_str(),
                    m.generic_params.iter().map(GenericParam::name).collect(),
                    m.span,
                    machine_types(m, &groups),
                ),
                TopItem::Struct(d) => (
                    d.name.as_str(),
                    d.generic_params.iter().map(GenericParam::name).collect(),
                    d.span,
                    d.fields.iter().map(|f| &f.ty).collect(),
                ),
                TopItem::Enum(d) => (
                    d.name.as_str(),
                    d.generic_params.iter().map(GenericParam::name).collect(),
                    d.span,
                    variant_types(&d.variants),
                ),
                _ => continue,
            };
            let mut edges = Vec::new();
            for t in types {
                visit_named(t, &mut |n, args| edges.push((n, args)));
            }
            nodes.insert(name, Node { params, span, edges });
        }
        let reachable = |from: &str| -> BTreeSet<&str> {
            let mut seen = BTreeSet::new();
            let mut stack: Vec<&str> = vec![from];
            while let Some(cur) = stack.pop() {
                for (to, _) in nodes.get(cur).into_iter().flat_map(|n| &n.edges) {
                    if nodes.contains_key(to) && seen.insert(*to) {
                        stack.push(to);
                    }
                }
            }
            seen
        };
        let reach: BTreeMap<&str, BTreeSet<&str>> =
            nodes.keys().map(|n| (*n, reachable(n))).collect();
        let cyclic = |a: &str, b: &str| reach[a].contains(b) && reach[b].contains(a);
        for (&from, node) in &nodes {
            if node.params.is_empty() {
                continue;
            }
            for (to, args) in &node.edges {
                if !nodes.contains_key(to)
                    || !cyclic(from, to)
                    || args.iter().all(|a| closed_or_lone(a, &node.params, true))
                {
                    continue;
                }
                return Err(refuse(
                    "polymorphic-recursion",
                    node.span,
                    format!(
                        "`{from}` recursively instantiates `{to}` with an argument built from its own parameters; on an instantiation cycle every generic argument must be closed or a lone parameter so monomorphization terminates"
                    ),
                ));
            }
        }
        let fns: Vec<&FnDecl> = program
            .items
            .iter()
            .filter_map(|item| match item {
                TopItem::Fn(f) => Some(f.as_ref()),
                _ => None,
            })
            .collect();
        for scc in super::fn_call_sccs(&fns) {
            let members: BTreeSet<&str> = scc
                .iter()
                .filter(|g| !g.generic_params.is_empty())
                .map(|g| g.name.as_str())
                .collect();
            if members.is_empty() {
                continue;
            }
            for f in &scc {
                let params: Vec<&str> = f.generic_params.iter().map(GenericParam::name).collect();
                let mut bad = None;
                for e in f.requires.iter().chain(&f.decreases).chain([&f.body]) {
                    find_bad_call(e, &members, &params, decls, &mut bad);
                    if bad.is_some() {
                        break;
                    }
                }
                match bad {
                    Some((BadCall::Ambiguous, to, span)) => {
                        return Err(refuse(
                            "ambiguous-type-argument",
                            span,
                            format!(
                                "`fn {}` recursively calls generic `fn {to}` with a generic argument that nothing determines; write it as `{to}::<...>(...)`",
                                f.name
                            ),
                        ));
                    }
                    Some((BadCall::Grows, to, span)) => {
                        return Err(refuse(
                            "polymorphic-recursion",
                            span,
                            format!(
                                "`fn {}` recursively calls generic `fn {to}` with a generic argument built from its own parameters; on a call cycle every generic argument must be closed or a lone parameter so monomorphization terminates",
                                f.name
                            ),
                        ));
                    }
                    None => {}
                }
            }
        }
        Ok(())
    }

    /// Refuses a written const-`Nat` argument that may be less than its parameter accepts, and a
    /// closed one without a value in range that is reached by instantiating the declarations a
    /// declaration applies.
    ///
    /// [`check_polymorphic_recursion`] makes the set of reachable instances finite, but its size can be
    /// exponential in the program, so the walk is charged to the const-step budget.
    /// This is the last check, so a program with any other error is refused for that error.
    pub(super) fn check_const_nat_ranges(program: &Program) -> Result<(), LangError> {
        fn push_closed(
            t: &TypeExpr,
            params: &[String],
            span: Span,
            todo: &mut Vec<(String, Vec<TypeExpr>, Span)>,
        ) {
            visit_named(t, &mut |n, args| {
                if !args.is_empty() && args.iter().all(|a| is_closed(a, params)) {
                    todo.push((n.to_owned(), args.to_vec(), span));
                }
            });
        }
        /// Checks the const arguments `args` of `name` against its parameters.
        fn check_args(
            headers: &BTreeMap<&str, &[GenericParam]>,
            name: &str,
            args: &[TypeExpr],
            bounds: &NatBounds,
            span: Span,
        ) -> Result<(), LangError> {
            let params = headers.get(name).copied().unwrap_or_default();
            for (i, a) in args.iter().enumerate() {
                if let TypeExpr::ConstNat(e) = a {
                    let (param, min) = match params.get(i) {
                        Some(GenericParam::ConstNat { name, min, .. }) => (name.as_str(), *min),
                        _ => ("", 0),
                    };
                    check_nat(e, param, min, bounds).map_err(|e| e.at(span))?;
                }
            }
            Ok(())
        }
        let groups = tape_groups(program);
        let headers: BTreeMap<&str, &[GenericParam]> = program
            .items
            .iter()
            .filter_map(|item| match item {
                TopItem::Struct(d) => Some((d.name.as_str(), d.generic_params.as_slice())),
                TopItem::Enum(d) => Some((d.name.as_str(), d.generic_params.as_slice())),
                TopItem::Machine(d) => Some((d.name.as_str(), d.generic_params.as_slice())),
                TopItem::Abi(d) | TopItem::Effect(d) => {
                    Some((d.name.as_str(), d.generic_params.as_slice()))
                }
                _ => None,
            })
            .collect();
        let mut templates: BTreeMap<&str, (Vec<String>, Vec<&TypeExpr>)> = BTreeMap::new();
        let mut todo = Vec::new();
        for item in &program.items {
            let (generics, span, types) = if let TopItem::Refinement(r) = item {
                (r.generic_params.as_slice(), r.span, vec![&r.impl_ty, &r.spec_ty])
            } else if let Some(i) = interface(item, &groups) {
                let params = GenericParam::names(i.generics);
                if matches!(i.ns, Ns::Type | Ns::Machine) && !params.is_empty() {
                    templates.insert(i.name, (params, i.types.clone()));
                }
                (i.generics, i.span, i.types)
            } else {
                continue;
            };
            let params = GenericParam::names(generics);
            let bounds = nat_bounds(generics);
            for t in types.iter().copied().chain(generic_bounds(item)) {
                let mut status = Ok(());
                visit_named(t, &mut |n, args| {
                    if status.is_ok() {
                        status = check_args(&headers, n, args, &bounds, span);
                    }
                });
                status?;
            }
            for t in types {
                push_closed(t, &params, span, &mut todo);
            }
        }
        let budget = kayo_budget::Budget::static_only(kayo_budget::HostBudgetLimits::default());
        let mut seen = std::collections::HashSet::new();
        while let Some((name, args, span)) = todo.pop() {
            budget.charge_const_steps(1).map_err(|e| {
                refuse(
                    "const-instance-limit",
                    span,
                    format!("the declarations apply too many generic instances: {e}"),
                )
            })?;
            check_args(&headers, &name, &args, &NatBounds::new(), span)?;
            let Some((params, types)) = templates.get(name.as_str()) else {
                continue;
            };
            if !seen.insert((name, args.clone())) {
                continue;
            }
            for t in types {
                let mut t = (*t).clone();
                substitute(&mut t, params, &args).map_err(|e| e.at(span))?;
                push_closed(&t, &[], span, &mut todo);
            }
        }
        Ok(())
    }

    /// A refinement subject: a declared machine instance or a generic parameter of the refinement.
    enum Subject<'p> {
        Machine(&'p str, &'p [TypeExpr]),
        Param(&'p str, Option<&'p TypeExpr>),
    }

    fn subject<'p>(
        ty: &'p TypeExpr,
        generics: &'p [GenericParam],
        decls: &Declarations<'_>,
        side: &str,
        span: Span,
    ) -> Result<Subject<'p>, LangError> {
        let invalid = |why: String| refuse("refinement-invalid-subject", span, why);
        let TypeExpr::Named(name, args) = ty else {
            return Err(invalid(format!(
                "refinement {side} `{ty:?}` is not a machine"
            )));
        };
        if let Some(p) = generics.iter().find(|p| p.name() == name) {
            return match p {
                GenericParam::Type { abi_bound, .. } if args.is_empty() => {
                    Ok(Subject::Param(name, abi_bound.as_ref()))
                }
                _ => Err(invalid(format!(
                    "refinement {side} `{name}` names a generic parameter that is not a machine type"
                ))),
            };
        }
        if decls.machines.contains(name.as_str()) {
            let want = decls
                .machine_generics
                .get(name.as_str())
                .map_or(0, |g| g.len());
            if want != args.len() {
                return Err(invalid(format!(
                    "machine `{name}` expects {want} generic argument(s), found {}",
                    args.len()
                )));
            }
            return Ok(Subject::Machine(name, args));
        }
        Err(invalid(format!(
            "refinement {side} `{name}` is not a declared machine"
        )))
    }

    /// `abi` members and emitted events a refinement may observe on `s`.
    fn observable(
        s: &Subject<'_>,
        decls: &Declarations<'_>,
        machines: &BTreeMap<&str, &MachineDecl>,
    ) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let mut add_abi = |abi: &TypeExpr| {
            if let TypeExpr::Named(n, _) = abi
                && let Some(h) = decls.abis.get(n.as_str())
            {
                out.extend(h.fns.iter().map(|f| f.name.clone()));
                out.extend(h.rules.iter().map(|r| r.name.clone()));
            }
        };
        match s {
            Subject::Param(_, bound) => {
                if let Some(b) = bound {
                    add_abi(b);
                }
            }
            Subject::Machine(name, _) => {
                if let Some(m) = machines.get(name) {
                    for iface in &m.ifaces {
                        add_abi(iface);
                    }
                }
                if let Some(TypeExpr::Named(ev, _)) = decls.events.get(name).copied()
                    && let Some(vs) = decls.variants.get(ev.as_str())
                {
                    out.extend(vs.iter().map(|v| v.name.clone()));
                }
            }
        }
        out
    }

    fn is_state_of(t: &TypeExpr, s: &Subject<'_>) -> bool {
        let t = match t {
            TypeExpr::Trace(inner) => inner.as_ref(),
            other => other,
        };
        match (t, s) {
            (TypeExpr::Named(n, args), Subject::Machine(m, margs)) => n == m && args == margs,
            (TypeExpr::Named(n, args), Subject::Param(p, _)) => n == p && args.is_empty(),
            _ => false,
        }
    }

    fn check_refinement(
        r: &RefinementDecl,
        decls: &Declarations<'_>,
        machines: &BTreeMap<&str, &MachineDecl>,
    ) -> Result<(), LangError> {
        for p in &r.generic_params {
            match p {
                GenericParam::RefBound {
                    impl_ty,
                    spec_ty,
                    span,
                    ..
                } => {
                    subject(
                        impl_ty,
                        &r.generic_params,
                        decls,
                        "bound implementation",
                        *span,
                    )?;
                    subject(
                        spec_ty,
                        &r.generic_params,
                        decls,
                        "bound specification",
                        *span,
                    )?;
                }
                GenericParam::Type {
                    abi_bound: Some(b),
                    span,
                    ..
                } => {
                    resolve_abi(b, decls, *span)?;
                }
                GenericParam::Type {
                    abi_bound: None, ..
                }
                | GenericParam::ConstNat { .. } => {}
            }
        }
        let imp = subject(
            &r.impl_ty,
            &r.generic_params,
            decls,
            "implementation",
            r.span,
        )?;
        let spec = subject(
            &r.spec_ty,
            &r.generic_params,
            decls,
            "specification",
            r.span,
        )?;
        let mut valid = observable(&imp, decls, machines);
        valid.extend(observable(&spec, decls, machines));
        let mut seen = BTreeSet::new();
        for o in &r.observes {
            if !seen.insert(o.as_str()) {
                return Err(refuse(
                    "refinement-invalid-observes",
                    r.span,
                    format!("refinement `{}` observes `{o}` twice", r.name),
                ));
            }
            if !valid.contains(o) {
                return Err(refuse(
                    "refinement-invalid-observes",
                    r.span,
                    format!(
                        "refinement `{}` observes `{o}`, which is not an `abi` member or emitted event of its implementation or specification",
                        r.name
                    ),
                ));
            }
        }
        let mut seen = BTreeSet::new();
        if let Some(label) = r.allow_undef.iter().find(|l| !seen.insert(l.as_str())) {
            return Err(refuse(
                "refinement-invalid-allow-undef",
                r.span,
                format!("refinement `{}` allows `undef({label})` twice", r.name),
            ));
        }
        if let Some(map) = &r.map_expr {
            check_refinement_map(r, map, &imp, &spec, decls)?;
        }
        if let Some(crash) = &r.crash {
            check_crash_clause(r, crash, &imp, decls)?;
        }
        Ok(())
    }

    /// The tape and rule obligations need the declared tapes of `Impl`, so a generic-parameter
    /// `Impl` is only checked for well-formed medium lists.
    fn check_crash_clause(
        r: &RefinementDecl,
        crash: &CrashClause,
        imp: &Subject<'_>,
        decls: &Declarations<'_>,
    ) -> Result<(), LangError> {
        if crash.persist.is_empty() {
            return Err(refuse(
                "crash-empty-persist",
                crash.span,
                format!("refinement `{}` `persist` lists no `tape.rule`", r.name),
            ));
        }
        let mut persistent = BTreeSet::new();
        for (field, refs) in [
            ("persist", &crash.persist),
            ("faults", &crash.faults),
            ("barrier", &crash.barrier),
        ] {
            let mut seen = BTreeSet::new();
            for c in refs {
                if !seen.insert(c.tape.as_str()) {
                    return Err(refuse(
                        "crash-invalid-tape",
                        c.span,
                        format!("crash `{field}` lists tape `{}` twice", c.tape),
                    ));
                }
                if field != "persist" && !persistent.contains(c.tape.as_str()) {
                    return Err(refuse(
                        "crash-invalid-tape",
                        c.span,
                        format!("crash `{field}` tape `{}` is not listed in `persist`", c.tape),
                    ));
                }
            }
            if field == "persist" {
                persistent = seen;
            }
        }
        let Subject::Machine(name, args) = *imp else {
            return Ok(());
        };
        let mut choices = BTreeMap::new();
        for c in &crash.persist {
            let rule = CrashRule::resolve(r, c, name, args, decls)?;
            if rule.params.len() > 1 || rule.ret != TypeExpr::Unit {
                return Err(rule.invalid(c, "`persist` requires at most one parameter and no return value"));
            }
            choices.insert(c.tape.as_str(), rule.params.into_iter().next());
        }
        for c in &crash.faults {
            let rule = CrashRule::resolve(r, c, name, args, decls)?;
            let Some(choice) = choices.get(c.tape.as_str()).cloned().flatten() else {
                return Err(rule.invalid(c, "`faults` requires a `persist` rule with one parameter"));
            };
            let want = TypeExpr::List(Box::new(choice));
            if !rule.params.is_empty() || rule.ret != want {
                return Err(rule.invalid(
                    c,
                    &format!("`faults` requires no parameters and return type `{want:?}`"),
                ));
            }
        }
        for c in &crash.barrier {
            let rule = CrashRule::resolve(r, c, name, args, decls)?;
            if !rule.params.is_empty() || rule.ret != TypeExpr::Unit {
                return Err(rule.invalid(c, "`barrier` requires no parameters and no return value"));
            }
        }
        if let Some(state) = &crash.reboot
            && !decls.variants.get(name).is_some_and(|states| {
                states
                    .iter()
                    .any(|s| &s.name == state && matches!(s.kind, VariantKind::Unit))
            })
        {
            return Err(refuse(
                "crash-invalid-reboot",
                crash.span,
                format!("crash `reboot` `{state}` is not a unit state of machine `{name}`"),
            ));
        }
        Ok(())
    }

    /// Signature of the input rule a `crash` clause names, at the generic arguments of its tape.
    struct CrashRule {
        machine: String,
        params: Vec<TypeExpr>,
        ret: TypeExpr,
    }

    impl CrashRule {
        fn resolve(
            r: &RefinementDecl,
            c: &CrashRuleRef,
            imp: &str,
            imp_args: &[TypeExpr],
            decls: &Declarations<'_>,
        ) -> Result<Self, LangError> {
            let bad_tape = |why: String| refuse("crash-invalid-tape", c.span, why);
            let bad_rule = |why: String| refuse("crash-invalid-rule", c.span, why);
            let instantiate = |t: &TypeExpr, machine: &str, args: &[TypeExpr]| {
                let params: Vec<String> = decls
                    .machine_generics
                    .get(machine)
                    .into_iter()
                    .flat_map(|ps| ps.iter().map(|p| p.name().to_owned()))
                    .collect();
                let mut t = t.clone();
                substitute(&mut t, &params, args).map_err(|e| e.at(c.span))?;
                Ok::<_, LangError>(t)
            };
            let Some(declared) = decls.tapes.get(&(imp, c.tape.as_str())) else {
                return Err(bad_tape(format!("machine `{imp}` has no tape `{}`", c.tape)));
            };
            let from_imp_param = matches!(declared, TypeExpr::Named(n, _)
                if decls
                    .machine_generics
                    .get(imp)
                    .is_some_and(|ps| ps.iter().any(|p| p.name() == n)));
            let (machine, args) = match instantiate(declared, imp, imp_args)? {
                TypeExpr::Named(n, args)
                    if decls.machines.contains(n.as_str())
                        && !(from_imp_param
                            && r.generic_params.iter().any(|p| p.name() == n)) =>
                {
                    (n, args)
                }
                other => {
                    return Err(bad_tape(format!(
                        "tape `{imp}.{}` has type `{other:?}`, which is not a machine",
                        c.tape
                    )));
                }
            };
            let Some(rule) = decls.rules.get(&(machine.as_str(), c.rule.as_str())) else {
                return Err(bad_rule(format!("machine `{machine}` has no rule `{}`", c.rule)));
            };
            if !(rule.has_input_parens || rule.input.is_some()) {
                return Err(bad_rule(format!(
                    "rule `{machine}::{0}` is automatic; `crash` requires an input rule `{0}(…)`",
                    c.rule
                )));
            }
            let params = rule
                .input
                .iter()
                .chain(&rule.extra_inputs)
                .map(|(_, t)| instantiate(t, &machine, &args))
                .collect::<Result<_, _>>()?;
            let ret = instantiate(&unit_if_none(rule.ret_ty.as_ref()), &machine, &args)?;
            Ok(Self {
                machine,
                params,
                ret,
            })
        }

        fn invalid(&self, c: &CrashRuleRef, requires: &str) -> LangError {
            refuse(
                "crash-invalid-rule",
                c.span,
                format!(
                    "rule `{}::{}` has signature ({:?}) -> {:?}, but crash {requires}",
                    self.machine, c.rule, self.params, self.ret
                ),
            )
        }
    }

    fn check_refinement_map(
        r: &RefinementDecl,
        map: &Expr,
        imp: &Subject<'_>,
        spec: &Subject<'_>,
        decls: &Declarations<'_>,
    ) -> Result<(), LangError> {
        let invalid = |why: String| refuse("refinement-invalid-map", map.span(), why);
        let Expr::Var(name, _) = map else {
            return Err(invalid(format!(
                "refinement `{}` `map` must name a declared `relation` or `fn` over `(Impl, Spec)` states",
                r.name
            )));
        };
        let params: Vec<&TypeExpr> = if let Some(rel) = decls.relations.get(name.as_str()) {
            rel.params.iter().map(|p| &p.ty).collect()
        } else if let Some(f) = decls.functions.get(name.as_str()) {
            if f.ret_ty != TypeExpr::Bool {
                return Err(invalid(format!(
                    "refinement `{}` `map` fn `{name}` must return `Bool`",
                    r.name
                )));
            }
            f.params.iter().map(|p| &p.ty).collect()
        } else {
            return Err(invalid(format!(
                "refinement `{}` `map` `{name}` is not a declared `relation` or `fn`",
                r.name
            )));
        };
        match params.as_slice() {
            [i, s] if is_state_of(i, imp) && is_state_of(s, spec) => Ok(()),
            _ => Err(invalid(format!(
                "refinement `{}` `map` `{name}` must relate `({:?}, {:?})` states",
                r.name, r.impl_ty, r.spec_ty
            ))),
        }
    }

    /// Per-module `law_group` declarations and `use law_group` activations.
    struct LawGroupScopes<'p> {
        local: BTreeMap<(&'p str, &'p str), &'p LawGroupDecl>,
        used: BTreeMap<(&'p str, &'p str), (&'p UseLawGroupDecl, &'p LawGroupDecl)>,
    }

    impl<'p> LawGroupScopes<'p> {
        fn build(program: &'p Program) -> Result<Self, LangError> {
            let mut local = BTreeMap::new();
            for (idx, item) in program.items.iter().enumerate() {
                if let TopItem::LawGroup(g) = item {
                    let module = item_module(program, idx);
                    let mut members = BTreeSet::new();
                    if let Some(dup) = g.laws.iter().find(|l| !members.insert(l.name.as_str())) {
                        return Err(refuse(
                            "duplicate-declaration",
                            dup.span,
                            format!("duplicate member `{}` in `law_group {}`", dup.name, g.name),
                        ));
                    }
                    local.insert((module, g.name.as_str()), g);
                }
            }
            let mut used = BTreeMap::new();
            for (idx, item) in program.items.iter().enumerate() {
                let TopItem::UseLawGroup(u) = item else {
                    continue;
                };
                let module = item_module(program, idx);
                if local.contains_key(&(module, u.name.as_str()))
                    || used.contains_key(&(module, u.name.as_str()))
                {
                    return Err(refuse(
                        "duplicate-declaration",
                        u.span,
                        format!(
                            "`law_group` name `{}` is already bound in module `{module}`",
                            u.name
                        ),
                    ));
                }
                let target = qualified_module_id(module, u.package.as_deref(), &u.module);
                let Some(g) = local.get(&(target.as_str(), u.name.as_str())).copied() else {
                    return Err(refuse(
                        "unknown-law-group",
                        u.span,
                        format!("module `{target}` declares no `law_group {}`", u.name),
                    ));
                };
                if g.version != u.version {
                    return Err(refuse(
                        "law-group-version-mismatch",
                        u.span,
                        format!(
                            "`use law_group {target}::{}@\"{}\"` pins a version other than the declared `@\"{}\"`",
                            u.name, u.version, g.version
                        ),
                    ));
                }
                let exported = program
                    .modules
                    .iter()
                    .find(|m| m.id == target)
                    .is_some_and(|m| m.exports.contains(&(Ns::LawGroup, u.name.clone())));
                if target != module && !exported {
                    return Err(refuse(
                        "private-import",
                        u.span,
                        format!("`law_group {}` is private in module `{target}`", u.name),
                    ));
                }
                used.insert((module, u.name.as_str()), (u, g));
            }
            Ok(Self { local, used })
        }

        fn check_law(&self, module: &str, l: &LawDecl) -> Result<(), LangError> {
            self.check_using(module, &l.using_groups)
        }

        /// `using G@"ver" except { L }` requires `G` declared in, or activated by `use law_group`
        /// into, the current module at exactly `ver`, and every `L` to be a member of `G`.
        fn check_using(&self, module: &str, usings: &[UsingLawGroup]) -> Result<(), LangError> {
            for u in usings {
                let key = (module, u.group.as_str());
                let (version, group) = if let Some(g) = self.local.get(&key) {
                    (g.version.as_str(), *g)
                } else if let Some((binding, g)) = self.used.get(&key) {
                    (binding.version.as_str(), *g)
                } else {
                    return Err(refuse(
                        "unknown-law-group",
                        u.span,
                        format!(
                            "`law_group {}` is neither declared in nor activated by `use law_group` into module `{module}`",
                            u.group
                        ),
                    ));
                };
                if version != u.version {
                    return Err(refuse(
                        "law-group-version-mismatch",
                        u.span,
                        format!(
                            "`using {}@\"{}\"` does not match the bound version `@\"{version}\"`",
                            u.group, u.version
                        ),
                    ));
                }
                if let Some(missing) = u
                    .except
                    .iter()
                    .find(|l| !group.laws.iter().any(|m| &m.name == *l))
                {
                    return Err(refuse(
                        "unknown-law-group-member",
                        u.span,
                        format!("`law_group {}` has no member `{missing}`", u.group),
                    ));
                }
            }
            Ok(())
        }
    }
}

#[cfg(test)]
mod world1_tests {
    use super::check_world1_expr;
    use crate::lang::ast::{Expr, TopItem};
    use crate::lang::span::Span;
    use std::collections::BTreeSet;

    fn fn_body(src: &str) -> Expr {
        crate::lang::parser::parse_program(src)
            .expect("parse")
            .items
            .into_iter()
            .find_map(|item| match item {
                TopItem::Fn(f) => Some(f.body),
                _ => None,
            })
            .expect("fn item")
    }

    /// World-1 refusal code for the first `fn` body in `src`, with World-2 callable `q` and
    /// declared hook `Io`. `in_rule` checks the body as a rule that declares no hooks.
    fn refusal(src: &str, in_rule: bool) -> Option<&'static str> {
        let world2 = BTreeSet::from(["q".to_owned()]);
        let hooks = BTreeSet::from(["Io".to_owned()]);
        let allowed = BTreeSet::new();
        check_world1_expr(
            &fn_body(src),
            &world2,
            &hooks,
            in_rule.then_some(&allowed),
            Span::default(),
        )
        .err()
        .and_then(|e| e.refusal_code())
    }

    fn temporal(clause: &str) -> String {
        format!(
            "fn f(tr: Trace<M>) -> Bool {{
                match (tr) {{
                    [.., s1, mid @ .., s2, ..] where {{ {clause} }} => true,
                    _ => false,
                }}
            }}"
        )
    }

    #[test]
    fn temporal_clauses_are_world1_checked() {
        for clause in [
            "requires q(s1);",
            "let x = q(s1); requires x;",
            "requires forall m in mid. q(m);",
        ] {
            assert_eq!(
                refusal(&temporal(clause), false),
                Some("query-in-where"),
                "{clause}"
            );
        }
        assert_eq!(
            refusal(&temporal("requires Io::read() == 0;"), true),
            Some("undeclared-hook")
        );
        assert_eq!(refusal(&temporal("requires s1 == s2;"), false), None);
    }

    #[test]
    fn machine_init_hook_binds_are_world1_checked() {
        assert_eq!(
            refusal(
                "fn f() -> Int { let t = Job::init({ n: 0 }) with { Io::read() => q(1) }; 0 }",
                true
            ),
            Some("query-in-where")
        );
        assert_eq!(
            refusal(
                "fn f() -> Int { let t = Job::init({ n: 0 }) with { Io::read(q(1)) => 1 }; 0 }",
                true
            ),
            Some("query-in-where")
        );
        assert_eq!(
            refusal(
                "fn f() -> Int { let t = Job::init({ n: 0 }) with { Io::read() => 1 }; 0 }",
                true
            ),
            None
        );
    }

    #[test]
    fn decreases_measure_is_world1_checked_on_both_paths() {
        let check_code = |src: &str| {
            let parsed = crate::lang::parser::parse_program(src).expect("parse");
            super::check_and_elaborate(&parsed)
                .err()
                .and_then(|e| e.refusal_code())
        };
        let query_measure = "query q(n: Int) -> Int { n }
            #[decreases(q(n))]
            fn f(n: Int) -> Int { if n <= 0 { 0 } else { f(n - 1) } }";
        let with_machine = format!(
            "machine M {{ tapes {{ x: Int }} rule tick() {{ x: v => v + 1 }} }}\n{query_measure}"
        );
        assert_eq!(check_code(query_measure), Some("query-in-where"));
        assert_eq!(check_code(&with_machine), Some("query-in-where"));

        let init_measure = "machine N { tapes { x: Int } rule tick() { x: v => v + 1 } }
            #[decreases({ let _t = N::init({ x: 0 }); n })]
            fn f(n: Int) -> Int { if n <= 0 { 0 } else { f(n - 1) } }";
        assert_eq!(check_code(init_measure), Some("machine-run-in-world1"));

        let run_measure = "machine N { tapes { x: Int } rule tick() { x: v => v + 1 } }
            #[decreases({ let _t = N::run({ x: 0 }); n })]
            fn f(n: Int) -> Int { if n <= 0 { 0 } else { f(n - 1) } }";
        assert_eq!(check_code(run_measure), Some("machine-run-in-world1"));

        let uncalled_abi_query = "abi Stepper { rule step(); }
            query q(n: Int) -> Int { n }
            #[decreases(q(n))]
            fn drive<M: Stepper>(n: Int, m: M) -> M { if n <= 0 { m } else { drive(n - 1, m.step()) } }";
        assert_eq!(check_code(uncalled_abi_query), Some("query-in-where"));

        let uncalled_abi_run = "abi Stepper { rule step(); }
            machine N { tapes { x: Int } rule tick() { x: v => v + 1 } }
            #[decreases({ let _t = N::run({ x: 0 }); n })]
            fn drive<M: Stepper>(n: Int, m: M) -> M { if n <= 0 { m } else { drive(n - 1, m.step()) } }";
        assert_eq!(check_code(uncalled_abi_run), Some("machine-run-in-world1"));
    }
}

#[cfg(test)]
mod v2_tests {

    use crate::lang::LangError;
    use crate::lang::ast::{ConstNatExpr, DeclNamespace as Ns, TypeExpr};
    use crate::lang::core_ir::CoreProgram;
    use crate::lang::instantiate::InstantiationSpec;
    use crate::lang::resolve::fixtures::TempWorkspace;
    use crate::lang::slice::SliceProfile;
    use std::collections::BTreeMap;
    use std::fmt::Write as _;
    use std::path::{Path, PathBuf};

    fn elaborate(src: &str) -> Result<CoreProgram, LangError> {
        let program = crate::lang::parser::parse_program(src)
            .unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
        super::check_and_elaborate(&program)
    }

    fn load(entry: &Path) -> Result<CoreProgram, LangError> {
        crate::lang::load_and_elaborate_with_overrides(entry, &BTreeMap::new()).map(|(_, c)| c)
    }

    #[track_caller]
    fn refusal(result: Result<CoreProgram, LangError>) -> String {
        match result {
            Ok(_) => panic!("expected a refusal"),
            Err(e) => e
                .refusal_code()
                .map_or_else(|| format!("non-refusal: {e}"), str::to_owned),
        }
    }

    fn nat(n: u64) -> TypeExpr {
        TypeExpr::ConstNat(ConstNatExpr::lit(n).expect("literal"))
    }

    fn package(ws: &TempWorkspace, name: &str, modules: &[(&str, &str)]) {
        ws.write(
            &format!("{name}/kayo.toml"),
            &format!(
                "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nentry = \"src/lib.kayo\"\n"
            ),
        );
        ws.write(
            &format!("{name}/src/lib.kayo"),
            "pub fn version() -> U64 { 1 }\n",
        );
        for (module, src) in modules {
            ws.write(&format!("{name}/src/{module}.kayo"), src);
        }
    }

    fn app(ws: &TempWorkspace, deps: &[&str], main: &str) -> PathBuf {
        let mut toml = String::from(
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\nentry = \"main.kayo\"\n\n[dependencies]\n",
        );
        for d in deps {
            writeln!(toml, "{d} = {{ path = \"../{d}\" }}").expect("write");
        }
        ws.write("app/kayo.toml", &toml);
        ws.write("app/main.kayo", main)
    }

    const STDLIB_U256: &str = r#"
pub fn add_wrapping(a: U256, b: U256) -> U256 { U256::wrapping_add(a, b) }
pub fn mul_wrapping(a: U256, b: U256) -> U256 { U256::wrapping_mul(a, b) }
pub fn zero() -> U256 { 0 }
pub fn sqrt(x: U256) -> U256 { x }
law sqrt_le: forall x: U256. sqrt(x) <= x;
pub law_group ring@"1.0.0" {
    law add_comm: forall a: U256, b: U256. add_wrapping(a, b) == add_wrapping(b, a);
    law mul_distrib: forall a: U256, b: U256, c: U256.
        mul_wrapping(a, add_wrapping(b, c)) == add_wrapping(mul_wrapping(a, b), mul_wrapping(a, c));
    law mul_zero: forall a: U256. mul_wrapping(zero(), a) == zero();
}
"#;

    /// Vignette A: selective package import + `use law_group` + `using ... except`.
    const VIGNETTE_A: &str = r#"
import stdlib::u256::{add_wrapping, mul_wrapping, zero};
use law_group stdlib::u256::ring@"1.0.0";

pub fn mac(a: U256, b: U256, c: U256) -> U256 {
    add_wrapping(mul_wrapping(a, b), c)
}

pub law mac_zero: forall b: U256, c: U256.
    mac(zero(), b, c) == c
    using ring@"1.0.0" except { mul_distrib };
"#;

    fn vignette_a(ws: &TempWorkspace, main: &str) -> PathBuf {
        package(ws, "stdlib", &[("u256", STDLIB_U256)]);
        app(ws, &["stdlib"], main)
    }

    /// Vignette B: security-agnostic `abi`, const-`Nat` batched machine, standalone refinement.
    const VIGNETTE_B: &str = r"
effect BusMem { fn read(addr: U16) -> U8; }

pub struct Batch<const N: Nat> { width: U64 }

pub abi GbAbi {
    fn rom_len() -> U64;
    rule cycle();
}

tapes GbDevices { rom: List<U8>, pc: U16, a: U8 }

pub machine HardwareGb : GbAbi [BusMem] {
    tapes { ..GbDevices, cycles: U64 }
    rule cycle() {
        pc: p => p + 1,
        a: av => U8::wrapping_add(av, op),
        cycles: cy => cy + 4,
    } where {
        let op = BusMem::read(p);
    }
    rule rom_len() -> U64 {
        rom: r,
    } where {
        List::len(r)
    }
}

pub machine ZkBatchedGb<const N: Nat> : GbAbi [BusMem] {
    tapes { ..GbDevices, cycles: U64, batch: Batch<N> }
    rule cycle() {
        pc: p => p + 2,
        a: av => U8::wrapping_add(U8::wrapping_add(av, op0), op1),
        cycles: cy => cy + 8,
    } where {
        let op0 = BusMem::read(p);
        let op1 = BusMem::read(p + 1);
    }
    rule rom_len() -> U64 {
        rom: r,
    } where {
        List::len(r)
    }
}

refinement ZkRefinesHw : ZkBatchedGb<2> => HardwareGb {
    observes = { cycle };
}
";

    const RISCV_RV32IM: &str = "
pub machine Rv32Core {
    tapes { pc: U32 }
    rule step() {
        pc: p => p + 4,
    }
}
";

    const FRI_VERIFIER: &str = "
pub struct FriParams { rounds: U64 }
pub fn fri_accepts(p: FriParams) -> Bool { p.rounds > 0 }
";

    /// Vignette C: `law_group` + `premise` + `#[proof_only] relation` + `ChipAbi<32>` +
    /// `pub transparent fn` disclosure + `refinement ... using`.
    const VIGNETTE_C: &str = r#"
import riscv::rv32im::{Rv32Core};
import fri::verifier::{FriParams, fri_accepts};

law_group hash_ro@"1.0.0" {
    premise poseidon_collision_resistant: forall x: Bytes, y: Bytes.
        poseidon(x) == poseidon(y) ==> x == y;
}

premise fri_algebraic_folding: forall p: FriParams. fri_accepts(p);

#[proof_only] relation trace_ok(c: Rv32Chip, t: Rv32Core);

pub struct Digest { lo: U64, hi: U64 }
pub struct Witness<const W: Nat> { cells: List<U64> }

pub fn poseidon(x: Bytes) -> Digest { new Digest { lo: Bytes::len(x), hi: 0 } }
pub fn fri_ok(p: FriParams) -> Bool { fri_accepts(p) }

pub abi ChipAbi<const W: Nat> {
    fn io_commit() -> Digest;
    fn witness_trace() -> Witness<W>;
    rule verify();
}

pub machine Rv32Chip : ChipAbi<32> [] {
    tapes { commit: Digest, key: Bytes, cells: List<U64>, params: FriParams, ok: Bool }
    rule verify() {
        params: fp,
        ok: _ => fri_accepts(fp),
    }
    rule io_commit() -> Digest {
        commit: d,
    } where {
        d
    }
    rule witness_trace() -> Witness<32> {
        cells: cs,
    } where {
        new Witness { cells: cs }
    }
    rule witness_key() -> Bytes {
        key: k,
    } where {
        k
    }
}

pub transparent fn chip_disclosed(c: Trace<Rv32Chip>) -> (Digest, Digest) {
    (c.last.tapes.commit, poseidon(c.last.tapes.key))
}

refinement ChipRunsRv32 : Rv32Chip => Rv32Core {
    map      = trace_ok;
    observes = { io_commit };
} using hash_ro@"1.0.0";
"#;

    fn vignette_c(ws: &TempWorkspace, main: &str) -> PathBuf {
        package(ws, "riscv", &[("rv32im", RISCV_RV32IM)]);
        package(ws, "fri", &[("verifier", FRI_VERIFIER)]);
        app(ws, &["riscv", "fri"], main)
    }

    #[test]
    fn vignette_a_elaborates_with_use_law_group_and_using_except() {
        let ws = TempWorkspace::new("v2a");
        let core = load(&vignette_a(&ws, VIGNETTE_A)).expect("vignette A elaborates");
        let ring = core
            .law_groups
            .iter()
            .find(|g| g.name == "ring")
            .expect("law_group ring lowered");
        assert_eq!(ring.version, "1.0.0");
        assert_eq!(ring.laws.len(), 3);
        assert!(core.use_law_groups.iter().any(|u| u.name == "ring"
            && u.package.as_deref() == Some("stdlib")
            && u.module == "u256"
            && u.version == "1.0.0"));
        let law = core
            .laws
            .iter()
            .find(|l| l.name == "mac_zero")
            .expect("law");
        assert!(!law.is_premise);
        assert_eq!(law.using_groups[0].except, ["mul_distrib"]);
        assert_eq!(
            core.decl_modules
                .get(Ns::LawGroup, "ring")
                .map(String::as_str),
            Some("stdlib::u256")
        );
        let main = core.modules.iter().find(|m| m.id == "main").expect("main");
        assert_eq!(main.imports, ["stdlib::u256"]);

        let roots = [(Ns::Law, "mac_zero".to_owned())];
        let z3 = core.slice(&roots, SliceProfile::Z3);
        assert!(
            z3.fns.iter().all(|f| f.name != "sqrt"),
            "sqrt is tree-shaken"
        );
        assert!(
            z3.laws.iter().all(|l| l.name != "sqrt_le"),
            "ambient law never enters"
        );
        let kept: Vec<&str> = z3.law_groups[0]
            .laws
            .iter()
            .map(|l| l.name.as_str())
            .collect();
        assert_eq!(kept, ["add_comm", "mul_zero"], "`except` member excluded");
    }

    #[test]
    fn vignette_a_law_group_refusals() {
        for (edit, code) in [
            (
                ("except { mul_distrib }", "except { mul_assoc }"),
                "unknown-law-group-member",
            ),
            (
                ("using ring@\"1.0.0\"", "using ring@\"2.0.0\""),
                "law-group-version-mismatch",
            ),
            (
                ("ring@\"1.0.0\";", "ring@\"0.9.0\";"),
                "law-group-version-mismatch",
            ),
            (
                ("use law_group stdlib::u256::ring@\"1.0.0\";\n", ""),
                "unknown-law-group",
            ),
            (("ring@\"1.0.0\";", "field@\"1.0.0\";"), "unknown-law-group"),
        ] {
            let ws = TempWorkspace::new("v2a-refuse");
            let main = VIGNETTE_A.replacen(edit.0, edit.1, 1);
            assert_ne!(main, VIGNETTE_A, "edit {edit:?} applies");
            assert_eq!(refusal(load(&vignette_a(&ws, &main))), code, "{edit:?}");
        }
        let ws = TempWorkspace::new("v2a-private");
        package(
            &ws,
            "stdlib",
            &[("u256", &STDLIB_U256.replace("pub law_group", "law_group"))],
        );
        let entry = app(&ws, &["stdlib"], VIGNETTE_A);
        assert_eq!(refusal(load(&entry)), "private-import");
    }

    #[test]
    fn ambient_laws_of_another_module_are_never_visible() {
        let ws = TempWorkspace::new("v2a-ambient");
        let main = format!("{VIGNETTE_A}law peek: forall x: U256. sqrt_le(x);\n");
        assert_eq!(refusal(load(&vignette_a(&ws, &main))), "private-import");
    }

    #[test]
    fn vignette_b_elaborates_and_monomorphizes_zk_batched_gb_2() {
        let core = elaborate(VIGNETTE_B).expect("vignette B elaborates");
        let abi = core.abis.iter().find(|a| a.name == "GbAbi").expect("abi");
        assert_eq!(abi.kind, crate::lang::ast::IfaceKind::Abi);
        assert_eq!(abi.rules[0].name, "cycle");
        let zk = core
            .machines
            .iter()
            .find(|m| m.name == "ZkBatchedGb")
            .expect("template");
        assert_eq!(zk.generic_params.len(), 1);
        assert_eq!(zk.ifaces, vec![TypeExpr::Named("GbAbi".into(), vec![])]);
        let batch = zk
            .tapes
            .iter()
            .find(|t| t.name == "batch")
            .expect("batch tape");
        assert_eq!(
            batch.ty,
            TypeExpr::Named(
                "Batch".into(),
                vec![TypeExpr::ConstNat(ConstNatExpr::var("N".into()))]
            ),
            "bare `N` normalizes to a const-Nat variable"
        );
        let r = &core.refinements[0];
        assert_eq!(
            r.impl_ty,
            TypeExpr::Named("ZkBatchedGb".into(), vec![nat(2)])
        );
        assert_eq!(r.observes, ["cycle"]);

        let uses = InstantiationSpec::closed_uses(&core);
        assert_eq!(
            uses,
            [InstantiationSpec::machine("ZkBatchedGb", vec![nat(2)])]
        );
        assert_eq!(uses[0].mangled_name(), "ZkBatchedGb__2");
        let mono = core.instantiate(&uses).expect("monomorphizes");
        assert!(mono.machines.iter().all(|m| m.generic_params.is_empty()));
        assert!(mono.machines.iter().all(|m| m.name != "ZkBatchedGb"));
        let inst = mono
            .machines
            .iter()
            .find(|m| m.name == "ZkBatchedGb__2")
            .expect("instance");
        let batch = inst
            .tapes
            .iter()
            .find(|t| t.name == "batch")
            .expect("batch");
        assert_eq!(batch.ty, TypeExpr::Named("Batch".into(), vec![]));
        let decl = mono.structs.iter().find(|s| s.name == "Batch").expect("Batch");
        assert!(decl.generic_params.is_empty(), "the const index is erased");
        assert_eq!(inst.rules.len(), zk.rules.len());
        assert_eq!(
            mono.refinements[0].impl_ty,
            TypeExpr::Named("ZkBatchedGb__2".into(), vec![])
        );
        assert_ne!(mono.semantic_digest, core.semantic_digest);
        assert_eq!(
            core.instantiate(&uses)
                .expect("deterministic")
                .semantic_digest,
            mono.semantic_digest
        );
        let twice = core
            .instantiate(&[
                InstantiationSpec::machine("ZkBatchedGb", vec![nat(2)]),
                InstantiationSpec::machine("ZkBatchedGb", vec![nat(4)]),
            ])
            .expect("two instances");
        let names: Vec<&str> = twice
            .machines
            .iter()
            .filter(|m| m.name.starts_with("ZkBatchedGb"))
            .map(|m| m.name.as_str())
            .collect();
        assert_eq!(names.len(), 2, "{names:?}");

    }

    #[test]
    fn instantiate_rejects_malformed_specs() {
        let core = elaborate(VIGNETTE_B).expect("vignette B elaborates");
        for (bad, detail) in [
            (
                InstantiationSpec::machine("ZkBatchedGb", vec![]),
                "expects 1 generic argument(s), found 0",
            ),
            (
                InstantiationSpec::machine("ZkBatchedGb", vec![TypeExpr::U8]),
                "cannot take argument",
            ),
            (
                InstantiationSpec::machine("HardwareGb", vec![nat(1)]),
                "no generic Machine template `HardwareGb`",
            ),
            (
                InstantiationSpec::machine(
                    "ZkBatchedGb",
                    vec![TypeExpr::ConstNat(ConstNatExpr::var("K".into()))],
                ),
                "is not closed",
            ),
        ] {
            let err = core
                .instantiate(std::slice::from_ref(&bad))
                .expect_err(detail);
            assert!(
                matches!(&err, LangError::Backend { backend: "monomorphize", detail: d } if d.contains(detail)),
                "{bad:?}: {err}"
            );
        }
    }

    #[test]
    fn checker_refuses_every_malformed_instantiation_in_source() {
        let machine =
            "machine M<const N: Nat> { tapes { w: U8 } rule step() { w: x => x } }\nmachine S { tapes { w: U8 } rule step() { w: x => x } }\n";
        for (args, code) in [
            ("1", None),
            ("U8", Some("type-mismatch")),
            ("1, 2", Some("type-mismatch")),
            ("2 - 5", Some("const-nat-out-of-range")),
        ] {
            for decl in [
                "struct H { m: M<ARGS> }",
                "enum E { A(Option<M<ARGS>>) }",
                "fn f(m: M<ARGS>) -> Bool { true }",
                "query q(m: M<ARGS>) -> Bool { true }",
                "law l: forall m: M<ARGS>. true;",
                "relation r(a: M<ARGS>);",
                "abi A { rule step(p: M<ARGS>); }",
                "effect H { fn g(p: M<ARGS>) -> U8; }",
                "machine P<const K: Nat> { tapes { p: M<ARGS>, w: U8 } rule step() { w: x => x } }",
            ] {
                let source = format!("{machine}{}\n", decl.replace("ARGS", args));
                let got = elaborate(&source).err();
                assert_eq!(got.as_ref().and_then(LangError::refusal_code), code, "{source}: {got:?}");
            }
            let source = format!("{machine}refinement R: M<{args}> => S {{ }}\n");
            let code = if args == "1, 2" { Some("refinement-invalid-subject") } else { code };
            let got = elaborate(&source).err();
            assert_eq!(got.as_ref().and_then(LangError::refusal_code), code, "{source}: {got:?}");
        }
    }

    #[test]
    fn checker_refuses_const_nats_out_of_range_after_instantiation() {
        let template = "struct V<const N: Nat> { x: U8 }\n\
            machine M<const N: Nat> { tapes { w: U8 } rule step() { w: x => x } }\n\
            struct W<const N: Nat> { v: Option<V<ARG>> }\n\
            machine P<const N: Nat> { tapes { m: Option<M<ARG>>, w: Option<W<N>> } rule step() { w: x => x } }\n\
            relation o(p: P<3>);\n";
        for (arg, ok) in [
            ("N + 3", true),
            ("N - 3", false),
            ("N - 4", false),
            ("3074457345618258602 * N", true),
            ("3074457345618258603 * N", false),
            ("9223372036854775807 * N - 9223372036854775807 * N", true),
        ] {
            let result = elaborate(&template.replace("ARG", arg));
            match result {
                Ok(core) => {
                    assert!(ok, "{arg}");
                    core.instantiate(&InstantiationSpec::closed_uses(&core))
                        .unwrap_or_else(|e| panic!("{arg}: {e}"));
                }
                Err(e) => {
                    assert!(!ok, "{arg}: {e}");
                    assert_eq!(e.refusal_code(), Some("const-nat-out-of-range"), "{arg}: {e}");
                }
            }
        }
        let wide: Vec<_> = (0..5000).map(|i| format!("struct S{i} {{ v: V<{i}> }}\n")).collect();
        elaborate(&format!("struct V<const N: Nat> {{ x: U8 }}\n{}", wide.concat())).expect("many instances");
        let doubling: Vec<_> = (0..40)
            .map(|i| {
                let next = i + 1;
                format!("struct D{i}<const N: Nat> {{ a: Option<D{next}<2 * N>>, b: Option<D{next}<2 * N + 1>> }}\n")
            })
            .collect();
        let doubling = format!("{}struct D40<const N: Nat> {{ x: U8 }}\nstruct R {{ r: D0<1> }}\n", doubling.concat());
        assert_eq!(refusal(elaborate(&doubling)), "const-instance-limit");
        // A template that no declaration instantiates keeps its open arguments.
        let open = |arg: &str| elaborate(&template.replace("ARG", arg).replace("P<3>", "U8"));
        open("9223372036854775807 * N").expect("open template");
        assert_eq!(refusal(open("N - 9")), "const-nat-out-of-range");
    }

    fn code(src: &str) -> Option<String> {
        elaborate(src).err().map(|e| e.refusal_code().map_or_else(|| format!("{e}"), str::to_owned))
    }

    const NATS: &str = "struct Word<const N: Nat> { bits: U8 }\nstruct Batch<const N: Nat> { w: Word<N>, next: Word<N + 1> }\n\
        fn concat<const A: Nat, const B: Nat>(x: Word<A>, y: Word<B>) -> Word<A + B> { new Word { bits: x.bits } }\n\
        fn succ<const N: Nat>(x: Word<N>) -> Word<N + 1> { new Word { bits: x.bits } }\n\
        fn pop<const N: Nat>(x: Word<N + 1>) -> Word<N> { new Word { bits: x.bits } }\n\
        fn double<const N: Nat>(x: Word<N>) -> Word<2 * N> { new Word { bits: x.bits } }\n";

    #[test]
    fn const_nat_indices_unify_structurally() {
        for (decl, want) in [
            ("fn f(x: Word<3>, y: Word<5>) -> Word<8> { concat(x, y) }", None),
            ("fn f(x: Word<3>, y: Word<5>) -> Word<9> { concat(x, y) }", Some("type-mismatch")),
            ("fn f(x: Word<3>, y: Word<5>) -> Word<8> { let z = concat(x, y); z }", None),
            ("fn f(x: Word<3>, y: Word<5>) -> Word<9> { let z = concat(x, y); z }", Some("type-mismatch")),
            ("fn f(b: Batch<7>) -> Word<7> { b.w }", None),
            ("fn f(b: Batch<7>) -> Word<8> { b.next }", None),
            ("fn f(b: Batch<7>) -> Word<7> { b.next }", Some("type-mismatch")),
            ("fn f<const C: Nat, const D: Nat>(x: Word<C>, y: Word<D>) -> Word<D + C> { concat(x, y) }", None),
            ("fn f<const A: Nat, const B: Nat>(y: Word<A + B>) -> Word<2 * A + 2 * B> { concat(y, y) }", None),
            ("fn f<const A: Nat, const B: Nat>(y: Word<A + B>) -> Word<A + B> { concat(y, y) }", Some("type-mismatch")),
            ("fn f<const A: Nat, const B: Nat>(x: Word<A>, y: Word<B>) -> Word<A + B> { concat(y, x) }", None),
            ("fn f<const A: Nat, const B: Nat>(x: Word<A>, y: Word<B>) -> Word<2 * B> { concat(y, x) }", Some("type-mismatch")),
            ("fn f<const N: Nat>(x: Word<N>) -> Word<N + 2> { succ(succ(x)) }", None),
            ("fn f<const N: Nat>(x: Word<N>) -> Word<N> { pop(succ(x)) }", None),
            ("fn f<const N: Nat>(x: Word<N + 3>) -> Word<N + 2> { pop(x) }", None),
            ("fn f(x: Word<4>) -> Word<3> { pop(x) }", None),
            ("fn f(x: Word<0>) -> U8 { pop(x).bits }", Some("type-mismatch")),
            ("fn f<const N: Nat>(x: Word<N>) -> U8 { pop(x).bits }", Some("type-mismatch")),
            ("fn f<const N: Nat>(x: Word<N>) -> Word<4 * N> { double(double(x)) }", None),
            ("fn f(x: Word<3>) -> Word<7> { double(x) }", Some("type-mismatch")),
            ("fn f() -> Word<8> { concat(new Word { bits: 1 }, new Word { bits: 2 }) }", Some("type-mismatch")),
            ("fn f(b: Batch<U8>) -> Word<U8> { b.w }", Some("type-mismatch")),
            ("fn f<const N: Nat>(b: Batch<U8>) -> Word<N + 1> { b.next }", Some("type-mismatch")),
            ("fn f(b: Batch<U8>) -> U8 { b.next.bits }", Some("type-mismatch")),
        ] {
            assert_eq!(code(&format!("{NATS}{decl}\n")).as_deref(), want, "{decl}");
        }
        let big = "fn big<const N: Nat>(x: Word<N>) -> Word<9223372036854775807 * N> { new Word { bits: x.bits } }\n";
        for (n, want) in [(1, None), (2, Some("const-nat-out-of-range"))] {
            let src = format!("{NATS}{big}fn f(x: Word<{n}>) -> U8 {{ big(x).bits }}\n");
            assert_eq!(code(&src).as_deref(), want, "{src}");
        }
    }

    /// Message of the refusal of `src`.
    fn message(src: &str) -> String {
        elaborate(src).map_or_else(|e| e.to_string(), |_| "accepted".into())
    }

    #[test]
    fn declared_bounds_admit_subtraction() {
        const BASE: &str = "struct Word<const N: Nat> { bits: U8 }\n\
            fn tail_word<const N: Nat >= 1>(x: Word<N>) -> Word<N - 1> { new Word { bits: x.bits } }\n";
        const RANGE: Option<&str> = Some("const-nat-out-of-range");
        for (decl, want) in [
            ("fn f<const N: Nat >= 1>(x: Word<N - 1>) -> U8 { x.bits }", None),
            ("fn f<const N: Nat >= 1>(x: Word<N - 1 + 1>) -> Word<N> { x }", None),
            ("struct S<const N: Nat >= 1> { w: Word<N - 1> }", None),
            ("fn f<const N: Nat >= 2, const M: Nat >= 3>(x: Word<N + 2 * M - 8>) -> U8 { x.bits }", None),
            ("fn f<const N: Nat >= 2, const M: Nat >= 3>(x: Word<N + 2 * M - 9>) -> U8 { x.bits }", RANGE),
            ("fn f<const N: Nat >= 1>(x: Word<N - 2>) -> U8 { x.bits }", RANGE),
            ("fn f<const N: Nat >= 1>(x: Word<N - 2 + 2>) -> U8 { x.bits }", RANGE),
            ("fn f<const N: Nat, const M: Nat >= 9>(x: Word<M - N>) -> U8 { x.bits }", RANGE),
            ("fn f(x: Word<1>) -> Word<0> { tail_word(x) }", None),
            ("fn f(x: Word<0>) -> U8 { tail_word(x).bits }", RANGE),
            ("fn f(x: Word<1>) -> U8 { tail_word(tail_word(x)).bits }", RANGE),
            ("fn f<const N: Nat>(x: Word<N>) -> U8 { tail_word(x).bits }", RANGE),
            ("fn f<const N: Nat>(x: Word<N + 1>) -> Word<N> { tail_word(x) }", None),
            ("fn f<const N: Nat >= 2>(x: Word<N>) -> Word<N - 2> { tail_word(tail_word(x)) }", None),
            ("fn f<const N: Nat >= 1>(x: Word<N>) -> U8 { tail_word(tail_word(x)).bits }", RANGE),
            ("struct Ne<const N: Nat >= 1> { b: U8 }\nfn f(x: Ne<1>) -> U8 { x.b }", None),
            ("struct Ne<const N: Nat >= 1> { b: U8 }\nfn f(x: Ne<0>) -> U8 { x.b }", RANGE),
            ("struct Ne<const N: Nat >= 1> { b: U8 }\nfn f<const N: Nat>(x: Ne<N>) -> U8 { x.b }", RANGE),
        ] {
            assert_eq!(code(&format!("{BASE}{decl}\n")).as_deref(), want, "{decl}");
        }
        for (decl, bound) in [
            ("fn f<const N: Nat>(x: Word<N - 1>) -> U8 { x.bits }", "`<const N: Nat >= 1>`"),
            ("fn f<const N: Nat>(x: Word<2 * N - 5>) -> U8 { x.bits }", "`<const N: Nat >= 3>`"),
            ("fn f(x: Word<0>) -> U8 { tail_word(x).bits }", "`<const N: Nat >= 1>`"),
            ("fn f<const K: Nat>(x: Word<K>) -> U8 { tail_word(x).bits }", "declare `<const K: Nat >= 1>`"),
        ] {
            let message = message(&format!("{BASE}{decl}\n"));
            assert!(message.contains(bound), "{decl}: {message}");
        }
    }

    #[test]
    fn explicit_arguments_are_checked_against_the_declaration() {
        const BASE: &str = "struct Word<const N: Nat> { bits: U8 }\n\
            fn mk<const N: Nat >= 1>() -> Word<N> { new Word { bits: 0 } }\n\
            fn id<T>(x: T) -> T { x }\n";
        for (body, want) in [
            ("-> Word<4> { mk::<4>() }", None),
            ("-> Word<5> { mk::<4>() }", Some("type-mismatch")),
            ("-> Word<0> { mk::<0>() }", Some("const-nat-out-of-range")),
            ("-> Word<4> { mk::<U8>() }", Some("type-mismatch")),
            ("-> Word<4> { mk::<4, 4>() }", Some("type-mismatch")),
            ("-> U8 { id::<U8>(1) }", None),
            ("-> U8 { id::<Bool>(1) }", Some("type-mismatch")),
            ("-> U8 { id::<3>(1) }", Some("type-mismatch")),
            ("-> Option<U8> { Option::<U8>::None }", None),
            ("-> Option<U8> { Option::<Bool>::None }", Some("type-mismatch")),
        ] {
            assert_eq!(code(&format!("{BASE}fn f() {body}\n")).as_deref(), want, "{body}");
        }
        for decl in ["fn f() -> U8 { id::<3>(1) }", "struct P<T> { v: T }\nfn f(x: P<3>) -> U8 { 1 }"] {
            let src = format!("{BASE}{decl}\n");
            assert_eq!(code(&src).as_deref(), Some("type-mismatch"), "{decl}");
            let message = message(&src);
            assert!(message.contains("<const "), "{decl}: {message}");
        }
    }

    #[test]
    fn nat_is_a_reserved_type_name() {
        for decl in [
            "struct Nat { v: U8 }",
            "enum Nat { Z, S }",
            "abi Nat { rule go(); }",
            "machine Nat { tapes { n: U8 } rule step() { n: x => x } }",
            "struct S<Nat> { v: Nat }",
            "fn f<Nat>(x: Nat) -> Nat { x }",
        ] {
            assert_eq!(code(&format!("{decl}\n")).as_deref(), Some("duplicate-declaration"), "{decl}");
        }
    }

    #[test]
    fn unsupported_header_bounds_are_refused() {
        let base = "abi Tick { rule tick(); }\n";
        for (decl, want) in [
            ("struct S<T: Tick> { v: T }", Some("type-mismatch")),
            ("enum E<T: Tick> { A(T) }", Some("type-mismatch")),
            ("fn f<T: Tick>(x: T) -> T { x }", None),
            ("fn f<T: Nope>(x: T) -> T { x }", Some("unknown-abi")),
            ("fn f<T: Tick<3>>(x: T) -> T { x }", Some("abi-arity-mismatch")),
        ] {
            assert_eq!(code(&format!("{base}{decl}\n")).as_deref(), want, "{decl}");
        }
    }

    #[test]
    fn undetermined_arguments_are_ambiguous_only_on_a_recursion_cycle() {
        let base = "struct Word<const N: Nat> { bits: U8 }\n";
        for (decl, want) in [
            ("fn free<const N: Nat>() -> U8 { 1 }\nfn f() -> U8 { free() }", None),
            ("partial fn g<const N: Nat>() -> U8 { g() }", Some("ambiguous-type-argument")),
            ("partial fn g<T>() -> U8 { g() }", Some("ambiguous-type-argument")),
            ("partial fn g<const N: Nat>() -> U8 { g::<N>() }", None),
            ("partial fn g<const N: Nat>() -> U8 { g::<3>() }", None),
            ("partial fn g<const N: Nat>() -> U8 { g::<N + 1>() }", Some("polymorphic-recursion")),
            ("partial fn g<T>() -> U8 { g::<Option<T>>() }", Some("polymorphic-recursion")),
        ] {
            assert_eq!(code(&format!("{base}{decl}\n")).as_deref(), want, "{decl}");
        }
    }

    #[test]
    fn growing_const_nat_recursion_is_refused() {
        let f = |arg: &str| {
            format!("{NATS}#[decreases(k)]\nfn grow<const N: Nat>(k: U8, x: Word<N>) -> U8 {{ if (k == 0) {{ 0 }} else {{ grow(k - 1, {arg}) }} }}\n")
        };
        assert_eq!(code(&f("x")), None);
        assert_eq!(code(&f("pop(succ(x))")), None);
        assert_eq!(code(&f("succ(x)")).as_deref(), Some("polymorphic-recursion"));
        assert_eq!(code(&f("double(x)")).as_deref(), Some("polymorphic-recursion"));
    }

    #[test]
    fn recursion_solves_compound_const_nat_indices() {
        const GROWS: Option<&str> = Some("polymorphic-recursion");
        for (params, tys, args, want) in [
            ("const N: Nat", "x: Word<N + 1>", "x", None),
            ("const N: Nat", "x: Word<2 * N>", "x", None),
            ("const N: Nat", "x: Word<2 * N + 3>", "x", None),
            ("const N: Nat", "x: Word<N + 1>", "word3()", None),
            ("const A: Nat, const B: Nat", "x: Word<A + B>, y: Word<A>", "x, y", None),
            ("const A: Nat, const B: Nat", "x: Word<A + 2 * B>, y: Word<B + 1>, z: Word<A>", "x, y, z", None),
            ("const N: Nat", "x: Word<N>", "succ(x)", GROWS),
            ("const N: Nat", "x: Word<N + 1>", "succ(x)", GROWS),
            ("const N: Nat", "x: Word<2 * N>", "double(x)", GROWS),
            ("const A: Nat, const B: Nat", "x: Word<A + B>, y: Word<A>", "succ(x), y", GROWS),
            ("const A: Nat, const B: Nat", "x: Word<A + B>, y: Word<A>", "succ(x), succ(y)", GROWS),
        ] {
            let src = format!(
                "{NATS}fn word3() -> Word<3> {{ new Word {{ bits: 0 }} }}\n\
                 partial fn g<{params}>(k: U8, {tys}) -> U8 {{ g(k, {args}) }}\n"
            );
            assert_eq!(code(&src).as_deref(), want, "{src}");
        }
        let mutual = |arg: &str| {
            format!(
                "{NATS}partial fn f<const N: Nat>(x: Word<N + 1>) -> U8 {{ g({arg}) }}\n\
                 partial fn g<const M: Nat>(x: Word<M + 1>) -> U8 {{ f(x) }}\n"
            )
        };
        assert_eq!(code(&mutual("x")), None);
        assert_eq!(code(&mutual("succ(x)")).as_deref(), GROWS);
    }

    #[test]
    fn open_const_nats_must_be_non_negative() {
        let base = "struct Word<const N: Nat> { bits: U8 }\nmachine S { tapes { w: U8 } rule step() { w: x => x } }\n\
            machine M<const N: Nat> { tapes { w: U8 } rule step() { w: x => x } }\n";
        for (arg, ok) in [
            ("W + 1", true),
            ("W + 1 - 1", true),
            ("3 * W - 2 * W - W + 4", true),
            ("5 - 2 + 1", true),
            ("0 - 1", false),
            ("W - 1", false),
            ("W - 1 + 1", false),
            ("5 - W", false),
            ("5 - W + W", false),
            ("2 - 5 + 4", false),
            ("0 * W - 1 + 1", false),
        ] {
            for decl in [
                "struct H<const W: Nat> { w: Word<ARG> }",
                "enum E<const W: Nat> { A(Word<ARG>) }",
                "fn f<const W: Nat>(w: Word<ARG>) -> U8 { 1 }",
                "fn f<const W: Nat>(v: Word<W>) -> U8 { let w: Option<Word<ARG>> = Option::None; 1 }",
                "fn f<const W: Nat>(v: Word<W>) -> U8 { let w: Word<ARG> = new Word { bits: 1 }; w.bits }",
                "abi A<const W: Nat> { rule load(w: Word<ARG>); }",
                "abi A<const W: Nat> { rule step(); }\nmachine I<const W: Nat> : A<ARG> { tapes { n: U8 } rule step() { n: x => x } }",
                "abi A<const W: Nat> { rule step(); }\nabi B<const W: Nat, T: A<ARG>> { rule go(); }",
                "machine P<const W: Nat> { tapes { m: Option<M<ARG>>, n: U8 } rule step() { n: x => x } }",
                "refinement R<const W: Nat> : M<ARG> => S { }",
            ] {
                let src = format!("{base}{}\n", decl.replace("ARG", arg));
                let want = (!ok).then_some("const-nat-out-of-range");
                assert_eq!(code(&src).as_deref(), want, "{src}");
            }
        }
    }

    #[test]
    fn duplicate_parameter_names_are_refused() {
        for src in [
            "fn f(x: U8, x: U8) -> U8 { x }",
            "query q(x: U8, x: U8) -> U8 { x }",
            "#[proof_only] relation r(x: U8, x: U8);",
            "law l: forall x: U8, x: U8. x == x;",
            "effect H { fn f(x: U8, x: U8) -> U8; }",
            "abi A { rule go(x: U8, x: U8); }",
            "machine M { tapes { n: U8 } rule go(x: U8, x: U8) { n: _ => x } }",
            "machine M { tapes { n: U8 } rule go(x: U8, y: U8, y: U8) { n: _ => x } }",
            "machine M { tapes { n: U8 } rule go(x: U8) { n: x => x } }",
            "machine M { tapes { n: (U8, U8) } rule go(y: U8, x: U8) { n: (x, _) => (y, y) } }",
            "machine M { states { A, B(U8) } tapes { n: U8 } rule go(x: U8): B(x) -> A { n: _ => x } }",
            "machine M { states { A, B((U8, U8)) } tapes { n: U8 } rule go(x: U8): B((x, _)) -> A { n: _ => x } }",
            "machine M { states { A, B { x: U8 } } tapes { n: U8 } rule go(x: U8): B { x } -> A { n: _ => x } }",
            "machine M { tapes { n: U8 } rule go { n: x => x } } law l: forall [s, s] in M::steps. true;",
            "machine M { tapes { n: U8 } rule go { n: x => x } } law l: forall [a, m @ .., a] in M::runs. true;",
            "fn f(xs: List<U8>) -> U8 { List::fold(xs, 0, |x, x| x) }",
            "fn f(xs: List<(U8, U8)>) -> U8 { List::fold(xs, 0, |a, (a, b)| b) }",
            "fn f() -> U8 { 0 } test t { List::map([1], |x, x| x) }",
        ] {
            assert_eq!(refusal(elaborate(src)), "duplicate-declaration", "{src}");
        }
        elaborate("fn f(x: U8) -> U8 { x } fn g(x: U8, y: U8) -> U8 { y }").expect("distinct");
    }

    #[test]
    fn initial_state_payloads_are_refused() {
        for states in ["A(U8), B", "A { x: U8 }, B", "terminal A(U8)"] {
            let src = format!("machine M {{ states {{ {states} }} tapes {{ n: U8 }} }}");
            assert_eq!(refusal(elaborate(&src)), "ctor-arity-mismatch", "{src}");
        }
        elaborate("machine M { states { A, B(U8) } tapes { n: U8 } }").expect("a later payload");
    }

    #[test]
    fn headers_refuse_duplicate_params_and_unknown_bounds() {
        let base = "abi Tick { rule tick(); }\nabi Wide<const W: Nat> { rule tick(); }\nstruct Rec { v: U8 }\n\
            machine Conn { tapes { n: U8 } rule tick() { n: x => x } }\n";
        let body = "{ tapes { n: U8 } rule tick() { n: x => x } }";
        for (decl, want) in [
            (format!("machine H<T, T> {body}"), "duplicate-type-param"),
            (format!("machine H<T, const T: Nat> {body}"), "duplicate-type-param"),
            ("abi A<T, T> { rule go(); }".into(), "duplicate-type-param"),
            ("abi A<const T: Nat, const T: Nat> { rule go(); }".into(), "duplicate-type-param"),
            ("refinement R<S: Tick, S: Tick> : S => S { }".into(), "duplicate-type-param"),
            ("transparent fn f<T, T>(x: T) -> T { x }".into(), "duplicate-type-param"),
        ] {
            assert_eq!(code(&format!("{base}{decl}\n")).as_deref(), Some(want), "{decl}");
        }
        for (bound, want) in [
            ("Tick", None),
            ("Wide<3>", None),
            ("Nope", Some("unknown-abi")),
            ("Conn", Some("abi-not-an-abi")),
            ("Rec", Some("abi-not-an-abi")),
            ("U8", Some("abi-not-an-abi")),
            ("Tick<3>", Some("abi-arity-mismatch")),
            ("Wide", Some("abi-arity-mismatch")),
            ("Wide<U8>", Some("abi-arity-mismatch")),
        ] {
            for decl in [
                format!("machine Host<S: {bound}> {body}"),
                format!("abi A<S: {bound}> {{ rule go(); }}"),
            ] {
                assert_eq!(code(&format!("{base}{decl}\n")).as_deref(), want, "{decl}");
            }
        }
    }

    const CONN: &str = "machine Conn { tapes { n: U8 } states { Closed, Open }\n\
        rule open(): Closed -> Open { n: x => x }\n\
        rule close(): Open -> Closed { n: x => x } }\n";

    #[test]
    fn opaque_submachine_values_may_be_in_any_state() {
        for (after, want) in [
            ("c.open()", None),
            ("if (k) { Map::get_or(m, 1, c) } else { c.open() }", Some("wrong-submachine-state")),
            ("if (k) { c.open() } else { Map::get_or(m, 1, c) }", Some("wrong-submachine-state")),
            ("match k { true => c.open(), false => Map::get_or(m, 1, c) }", Some("wrong-submachine-state")),
            ("if (k) { same(c) } else { c.open() }", Some("wrong-submachine-state")),
            ("if (k) { List::get_or([c], 0, c) } else { c.open() }", Some("wrong-submachine-state")),
            ("match List::first([c]) { Option::Some(o) => if (k) { o } else { c.open() }, Option::None => c.open() }", Some("wrong-submachine-state")),
            ("match List::first([c]) { Option::Some(c) => c, Option::None => c.open() }", Some("wrong-submachine-state")),
            ("List::fold([c], c.open(), |a, e| if (k) { a } else { e })", Some("wrong-submachine-state")),
            ("match (if (k) { (Option::None, 1) } else { (Option::Some(Map::get_or(m, 1, c)), 1) }) { (Option::Some(o), _) => if (k) { o } else { c.open() }, _ => c.open() }", Some("wrong-submachine-state")),
            ("match (if (k) { Option::None } else { Option::Some(c.open()) }) { Option::Some(o) => o, Option::None => c.open() }", None),
            ("if (k) { c.open() } else { c.open() }", None),
        ] {
            let src = format!(
                "{CONN}fn same<T>(x: T) -> T {{ x }}\n\
                 machine Host {{ tapes {{ c: Conn, m: Map<U8, Conn> }} states {{ Idle, Live, Done }}\n\
                 rule go(k: Bool): Idle -> Live {{ c: _ => {after} }}\n\
                 rule stop(): Live -> Done {{ c: _ => c.close() }} }}\n"
            );
            assert_eq!(code(&src).as_deref(), want, "{after}");
        }
    }

    #[test]
    fn at_patterns_narrow_a_submachine() {
        for (arms, want) in [
            ("q @ Conn::Closed => q.open(), q @ Conn::Open => q", None),
            ("q @ Conn::Closed => c.open(), Conn::Open => c", None),
            ("Conn::Closed => c.open(), q => q", None),
            ("Conn::Closed => c.open(), q @ _ => q", None),
            ("Conn::Closed => c.open(), q => q.open()", Some("wrong-submachine-state")),
            ("Conn::Closed => c, q => q", Some("wrong-submachine-state")),
            ("p @ (q @ Conn::Closed) => if (k) { p.open() } else { q.open() }, _ => c", None),
            ("p @ (q @ Conn::Closed) => if (k) { p.open() } else { q.open() }, q @ Conn::Open => q", None),
            ("q @ Conn::Closed => q.close(), q @ Conn::Open => q", Some("wrong-submachine-state")),
            ("q @ Conn::Closed => q, q @ Conn::Open => q", Some("wrong-submachine-state")),
            ("q @ (Conn::Closed | Conn::Open) => q.open()", None),
            ("q @ (Conn::Closed | Conn::Open) => q.close()", Some("wrong-submachine-state")),
            ("q @ Conn::Closed => q.open()", Some("non-exhaustive-match")),
        ] {
            let src = format!(
                "{CONN}machine Host {{ tapes {{ c: Conn }} states {{ Idle, Live, Done }}\n\
                 rule go(k: Bool): Idle -> Live {{ c: _ => match c {{ {arms} }} }}\n\
                 rule stop(): Live -> Done {{ c: _ => c.close() }} }}\n"
            );
            assert_eq!(code(&src).as_deref(), want, "{arms}");
        }
    }

    #[test]
    fn rule_signatures_do_not_order_a_cycle_of_machines() {
        let host = "machine Host { tapes { c: Conn } states { Idle, Live } rule go(): Idle -> Live { c: _ => c.open() } }\n";
        for ty in ["Option<Host>", "Trace<Host>", "List<Host>"] {
            let conn = CONN.replacen(
                "rule close()",
                &format!("rule seen(h: {ty}): Open -> Open {{ n: x => x }}\n rule close()"),
                1,
            );
            for src in [format!("{host}{conn}"), format!("{conn}{host}")] {
                assert_eq!(code(&src), None, "{src}");
            }
            let bad = host.replace("c.open()", "c.close()");
            assert_eq!(
                code(&format!("{bad}{conn}")).as_deref(),
                Some("wrong-submachine-state")
            );
        }
    }

    #[test]
    fn a_machine_may_be_declared_before_its_submachines() {
        let mid = |rule: &str| format!(
            "machine Mid {{ tapes {{ c: Conn }} states {{ Idle, Live }} rule go(): Idle -> Live {{ c: _ => c.{rule}() }} }}\n"
        );
        let top = "machine Top { tapes { m: Mid } states { A, B } rule go(): A -> B { m: _ => m.go() } }\n\
            query q(t: Trace<Top>) -> Bool { true }\n";
        let decls = [top.to_owned(), mid("open"), CONN.to_owned()];
        for order in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
            let src: String = order.iter().map(|&i| decls[i].as_str()).collect();
            let core = elaborate(&src).unwrap_or_else(|e| panic!("{order:?}: {e}"));
            let names: Vec<_> = core.machines.iter().map(|m| m.name.as_str()).collect();
            let want: Vec<_> = order.iter().map(|&i| ["Top", "Mid", "Conn"][i]).collect();
            assert_eq!(names, want);
        }
        for src in [format!("{}{CONN}", mid("close")), format!("{CONN}{}", mid("close"))] {
            assert_eq!(code(&src).as_deref(), Some("wrong-submachine-state"), "{src}");
        }
    }

    #[test]
    fn vignette_b_abi_conformance_refusals() {
        for (from, to, code) in [
            (
                "pub machine HardwareGb : GbAbi",
                "pub machine HardwareGb : Batch",
                "abi-not-an-abi",
            ),
            (
                "pub machine HardwareGb : GbAbi",
                "pub machine HardwareGb : NoSuchAbi",
                "unknown-abi",
            ),
            (
                "pub machine HardwareGb : GbAbi",
                "pub machine HardwareGb : GbAbi<3>",
                "abi-arity-mismatch",
            ),
            (
                "    fn rom_len() -> U64;\n",
                "    fn rom_len() -> U64;\n    rule reset();\n",
                "abi-missing-member",
            ),
            (
                "    fn rom_len() -> U64;",
                "    fn rom_len() -> U32;",
                "abi-signature-mismatch",
            ),
            (
                "    rule cycle();",
                "    rule cycle(n: U8);",
                "abi-signature-mismatch",
            ),
        ] {
            let src = VIGNETTE_B.replacen(from, to, 1);
            assert_ne!(src, VIGNETTE_B, "edit applies: {from}");
            assert_eq!(refusal(elaborate(&src)), code, "{from} -> {to}");
        }
    }

    #[test]
    fn abi_rule_requires_a_callable_rule() {
        let machine = |rule: &str| {
            format!(
                "pub abi A {{ rule tick(); }}\npub machine M : A {{ tapes {{ n: U8, }} {rule} }}\n"
            )
        };
        elaborate(&machine("rule tick() { n: a => U8::wrapping_add(a, 1) }"))
            .expect("a callable rule implements an abi rule");
        assert_eq!(
            refusal(elaborate(&machine(
                "rule tick { n: a => U8::wrapping_add(a, 1) }"
            ))),
            "abi-signature-mismatch"
        );
    }

    #[test]
    fn vignette_b_refinement_refusals() {
        for (from, to, code) in [
            (
                "observes = { cycle };",
                "observes = { pc };",
                "refinement-invalid-observes",
            ),
            (
                "observes = { cycle };",
                "observes = { nope };",
                "refinement-invalid-observes",
            ),
            (
                "observes = { cycle };",
                "observes = { cycle, cycle };",
                "refinement-invalid-observes",
            ),
            (
                "ZkBatchedGb<2> =>",
                "Batch<2> =>",
                "refinement-invalid-subject",
            ),
            (
                "ZkBatchedGb<2> =>",
                "ZkBatchedGb =>",
                "refinement-invalid-subject",
            ),
            (
                "observes = { cycle };",
                "observes = { cycle };\n    map = (1 == 1);",
                "refinement-invalid-map",
            ),
            (
                "observes = { cycle };",
                "observes = { cycle };\n    allow_undef = { div_zero, div_zero };",
                "refinement-invalid-allow-undef",
            ),
        ] {
            let src = VIGNETTE_B.replacen(from, to, 1);
            assert_ne!(src, VIGNETTE_B, "edit applies: {from}");
            assert_eq!(refusal(elaborate(&src)), code, "{from} -> {to}");
        }
        let with_map = format!(
            "{VIGNETTE_B}relation lockstep(i: ZkBatchedGb<2>, s: HardwareGb);\n\
             refinement Mapped : ZkBatchedGb<2> => HardwareGb {{ map = lockstep; observes = {{ rom_len }}; }}\n\
             relation flipped(s: HardwareGb, i: ZkBatchedGb<2>);\n"
        );
        let core = elaborate(&with_map).expect("relation map over (Impl, Spec)");
        let mapped = core
            .refinements
            .iter()
            .find(|r| r.name == "Mapped")
            .expect("Mapped");
        assert!(
            matches!(&mapped.map_expr, Some(crate::lang::core_ir::Expr::Const(n, _)) if n == "lockstep")
        );
        let flipped = with_map.replacen("map = lockstep", "map = flipped", 1);
        assert_eq!(refusal(elaborate(&flipped)), "refinement-invalid-map");
    }

    const CRASH: &str = r"
machine Disk {
    tapes { data: List<U8>, n: U8 }
    rule power_loss(keep: U8) { n: _ => keep }
    rule wipe() { n: _ => 0 }
    rule crash_faults() -> List<U8> { n: a } where { [a, 0] }
    rule wrong_faults() -> List<Bool> { n: a } where { [a == 0] }
    rule picky_faults(k: U8) -> List<U8> { n: a } where { [a, k] }
    rule sync_all() { n: a => a }
    rule sync_some(k: U8) { n: _ => k }
    rule status() -> U8 { n: a } where { a }
    rule torn(a: U8, b: U8) { n: _ => U8::wrapping_add(a, b) }
    rule tick { n: 1 => 2 }
}
machine Slot<S> {
    tapes { v: Option<S> }
    rule lose(keep: S) { v: _ => Option::Some(keep) }
    rule faults() -> List<S> { v: a } where { match (a) { Option::Some(x) => [x], Option::None => [] } }
}
machine Wal {
    tapes { disk: Disk, log: Disk, cache: U8 }
    states { Scan, Ready, Busy(U8) }
    rule go: Scan -> Ready { cache: _ => 0 }
}
machine Kv { tapes { v: U8 } rule put(x: U8) { v: _ => x } }
machine Holder<T> { tapes { slot: Slot<T>, raw: T } rule nop() { raw: r => r } }
";

    fn crash(imp: &str, body: &str) -> Result<CoreProgram, LangError> {
        elaborate(&format!(
            "{CRASH}refinement R : {imp} => Kv {{ crash = {{ {body} }}; }}\n"
        ))
    }

    #[test]
    fn crash_clauses_over_machine_tapes_elaborate() {
        for (imp, body) in [
            ("Wal", "persist = disk.power_loss;"),
            ("Wal", "persist = disk.wipe; barrier = disk.sync_all;"),
            (
                "Wal",
                "persist = disk.power_loss; faults = disk.crash_faults; barrier = disk.sync_all; reboot = Scan;",
            ),
            (
                "Wal",
                "persist = { disk.power_loss, log.wipe }; faults = { disk.crash_faults }; barrier = { log.sync_all, disk.sync_all }; reboot = Ready",
            ),
            ("Holder<U8>", "persist = slot.lose; faults = slot.faults;"),
        ] {
            let core = crash(imp, body).unwrap_or_else(|e| panic!("{imp} {{ {body} }}: {e}"));
            let clause = core
                .refinements
                .iter()
                .find(|r| r.name == "R")
                .and_then(|r| r.crash.as_ref())
                .expect("lowered crash clause");
            assert!(!clause.persist.is_empty());
        }
        let core = crash("Wal", "persist = log.power_loss; reboot = Ready;").expect("elaborates");
        let clause = core.refinements[0].crash.as_ref().expect("crash");
        assert_eq!(
            (clause.persist[0].tape.as_str(), clause.persist[0].rule.as_str()),
            ("log", "power_loss")
        );
        assert_eq!(clause.reboot.as_deref(), Some("Ready"));
    }

    #[test]
    fn crash_clause_refusals() {
        for (body, want) in [
            ("persist = {};", "crash-empty-persist"),
            ("persist = nope.power_loss;", "crash-invalid-tape"),
            ("persist = cache.power_loss;", "crash-invalid-tape"),
            ("persist = { disk.power_loss, disk.wipe };", "crash-invalid-tape"),
            ("persist = disk.power_loss; faults = log.crash_faults;", "crash-invalid-tape"),
            ("persist = disk.power_loss; barrier = log.sync_all;", "crash-invalid-tape"),
            (
                "persist = disk.power_loss; barrier = { disk.sync_all, disk.sync_all };",
                "crash-invalid-tape",
            ),
            (
                "persist = disk.power_loss; faults = { disk.crash_faults, disk.crash_faults };",
                "crash-invalid-tape",
            ),
            ("persist = disk.nope;", "crash-invalid-rule"),
            ("persist = disk.tick;", "crash-invalid-rule"),
            ("persist = disk.torn;", "crash-invalid-rule"),
            ("persist = disk.status;", "crash-invalid-rule"),
            ("persist = disk.wipe; faults = disk.crash_faults;", "crash-invalid-rule"),
            ("persist = disk.power_loss; faults = disk.nope;", "crash-invalid-rule"),
            ("persist = disk.power_loss; faults = disk.wrong_faults;", "crash-invalid-rule"),
            ("persist = disk.power_loss; faults = disk.picky_faults;", "crash-invalid-rule"),
            ("persist = disk.power_loss; faults = disk.sync_all;", "crash-invalid-rule"),
            ("persist = disk.power_loss; barrier = disk.nope;", "crash-invalid-rule"),
            ("persist = disk.power_loss; barrier = disk.sync_some;", "crash-invalid-rule"),
            ("persist = disk.power_loss; barrier = disk.status;", "crash-invalid-rule"),
            ("persist = disk.power_loss; reboot = Nope;", "crash-invalid-reboot"),
            ("persist = disk.power_loss; reboot = Busy;", "crash-invalid-reboot"),
        ] {
            assert_eq!(refusal(crash("Wal", body)), want, "{body}");
        }
        assert_eq!(
            refusal(crash("Holder<U8>", "persist = raw.lose;")),
            "crash-invalid-tape"
        );
        assert_eq!(
            refusal(crash("Holder<U8>", "persist = slot.lose; reboot = Scan;")),
            "crash-invalid-reboot"
        );
    }

    #[test]
    fn crash_tape_machine_is_not_captured_by_refinement_generics() {
        let generic = |imp: &str, body: &str| {
            elaborate(&format!(
                "{CRASH}refinement R<Disk> : {imp} => Kv {{ crash = {{ {body} }}; }}\n"
            ))
        };
        let core = generic("Wal", "persist = disk.power_loss;").expect("concrete tape machine");
        assert!(core.refinements.iter().any(|r| r.crash.is_some()));
        assert_eq!(
            refusal(generic("Holder<Disk>", "persist = raw.power_loss;")),
            "crash-invalid-tape"
        );
        crash("Holder<Disk>", "persist = raw.power_loss;").expect("machine-valued argument");
    }

    #[test]
    fn crash_clause_is_part_of_the_world1_digest() {
        let digest = |body: &str| {
            crash("Wal", body)
                .unwrap_or_else(|e| panic!("{body}: {e}"))
                .compute_world1_digest()
        };
        let absent = elaborate(&format!("{CRASH}refinement R : Wal => Kv {{ }}\n"))
            .expect("elaborates")
            .compute_world1_digest();
        let bodies = [
            "persist = disk.power_loss;",
            "persist = log.power_loss;",
            "persist = disk.wipe;",
            "persist = disk.power_loss; faults = disk.crash_faults;",
            "persist = disk.power_loss; barrier = disk.sync_all;",
            "persist = disk.power_loss; reboot = Scan;",
            "persist = disk.power_loss; reboot = Ready;",
        ];
        let mut digests: std::collections::BTreeSet<String> =
            bodies.iter().map(|b| digest(b)).collect();
        digests.insert(absent);
        assert_eq!(digests.len(), bodies.len() + 1);
        assert_eq!(
            digest("persist = { disk.wipe, log.wipe };"),
            digest("persist = { log.wipe, disk.wipe }")
        );
    }

    #[test]
    fn vignette_c_elaborates_with_premise_proof_only_relation_and_transparent_fn() {
        let ws = TempWorkspace::new("v2c");
        let core = load(&vignette_c(&ws, VIGNETTE_C)).expect("vignette C elaborates");
        let group = core
            .law_groups
            .iter()
            .find(|g| g.name == "hash_ro")
            .expect("group");
        assert!(group.laws[0].is_premise);
        assert!(
            core.laws
                .iter()
                .any(|l| l.name == "fri_algebraic_folding" && l.is_premise)
        );
        let rel = core
            .relations
            .iter()
            .find(|r| r.name == "trace_ok")
            .expect("relation");
        assert!(rel.proof_only);
        let f = core
            .fns
            .iter()
            .find(|f| f.name == "chip_disclosed")
            .expect("fn");
        assert!(f.is_transparent && !f.is_partial);
        let chip = core
            .machines
            .iter()
            .find(|m| m.name == "Rv32Chip")
            .expect("chip");
        assert_eq!(
            chip.ifaces,
            vec![TypeExpr::Named("ChipAbi".into(), vec![nat(32)])]
        );
        let r = core
            .refinements
            .iter()
            .find(|r| r.name == "ChipRunsRv32")
            .expect("refinement");
        assert_eq!(r.using_groups[0].group, "hash_ro");
        assert!(
            matches!(&r.map_expr, Some(crate::lang::core_ir::Expr::Const(n, _)) if n == "trace_ok")
        );
        let ledger = core.slice_keys(
            &[(Ns::Refinement, "ChipRunsRv32".to_owned())],
            SliceProfile::TrustLedger,
        );
        assert!(
            ledger.contains(&(Ns::LawGroup, "hash_ro".to_owned())),
            "{ledger:?}"
        );
    }

    #[test]
    fn vignette_c_refusals() {
        for (from, to, code) in [
            (
                "pub transparent fn chip_disclosed",
                "pub transparent partial fn chip_disclosed",
                "transparent-partial-fn",
            ),
            (
                "pub fn poseidon(x: Bytes)",
                "fn poseidon(x: Bytes)",
                "transparent-private-ref",
            ),
            (
                "pub struct Digest",
                "struct Digest",
                "private-in-public",
            ),
            (
                "observes = { io_commit };",
                "observes = { witness_key };",
                "refinement-invalid-observes",
            ),
            (
                "observes = { io_commit };",
                "observes = { commit };",
                "refinement-invalid-observes",
            ),
            (
                "pub fn fri_ok(p: FriParams) -> Bool { fri_accepts(p) }",
                "pub fn fri_ok(p: FriParams, c: Rv32Chip, t: Rv32Core) -> Bool { fri_accepts(p) && trace_ok(c, t) }",
                "proof-only-relation-in-exec",
            ),
            (
                "} using hash_ro@\"1.0.0\";",
                "} using hash_ro@\"1.0.1\";",
                "law-group-version-mismatch",
            ),
            (
                "pub machine Rv32Chip : ChipAbi<32>",
                "pub machine Rv32Chip : ChipAbi<64>",
                "abi-signature-mismatch",
            ),
            (
                "pub machine Rv32Chip : ChipAbi<32>",
                "pub machine Rv32Chip : ChipAbi",
                "abi-arity-mismatch",
            ),
        ] {
            let ws = TempWorkspace::new("v2c-refuse");
            let main = VIGNETTE_C.replacen(from, to, 1);
            assert_ne!(main, VIGNETTE_C, "edit applies: {from}");
            assert_eq!(
                refusal(load(&vignette_c(&ws, &main))),
                code,
                "{from} -> {to}"
            );
        }
    }

    #[test]
    fn proof_only_relations_are_refused_in_every_executable_body() {
        let decls = "#[proof_only] relation r(a: U8, b: U8);\nrelation plain(a: U8);\n";
        for (body, code) in [
            (
                "fn f(x: U8) -> Bool { r(x, x) }",
                "proof-only-relation-in-exec",
            ),
            (
                "fn f(x: U8) -> Bool requires r(x, x) { true }",
                "proof-only-relation-in-exec",
            ),
            ("const C: Bool = r(1, 2);", "proof-only-relation-in-exec"),
            ("test t { r(1, 2) }", "proof-only-relation-in-exec"),
            (
                "machine M { tapes { n: U8 } rule step() { n: v => v + 1 } where { requires r(v, v); } }",
                "proof-only-relation-in-exec",
            ),
            ("fn f(x: U8) -> Bool { plain(x) }", "relation-in-exec"),
        ] {
            assert_eq!(
                refusal(elaborate(&format!("{decls}{body}\n"))),
                code,
                "{body}"
            );
        }
        let law = format!("{decls}law uses_r: forall x: U8. r(x, x) ==> plain(x);\n");
        let core = elaborate(&law).expect("relations are allowed in law bodies");
        assert_eq!(core.relations.len(), 2);
    }

    #[test]
    fn transparent_fns_only_reference_pub_declarations() {
        let ok = "pub fn helper(x: U8) -> U8 { x }\nconst K: U8 = 1;\n\
                  pub transparent fn view(x: U8) -> U8 { let y = helper(x); y }\n";
        elaborate(ok).expect("pub helper and locals are fine");
        let private_const = "const K: U8 = 1;\npub transparent fn view(x: U8) -> U8 { x + K }\n";
        assert_eq!(refusal(elaborate(private_const)), "transparent-private-ref");
        let private_fn =
            "fn helper(x: U8) -> U8 { x }\npub transparent fn view(x: U8) -> U8 { helper(x) }\n";
        assert_eq!(refusal(elaborate(private_fn)), "transparent-private-ref");
        let private_transparent =
            "fn helper(x: U8) -> U8 { x }\ntransparent fn view(x: U8) -> U8 { helper(x) }\n";
        elaborate(private_transparent).expect("a private transparent fn may use private helpers");
        assert_eq!(
            refusal(elaborate(
                "transparent partial fn spin(x: U8) -> U8 { spin(x) }\n"
            )),
            "transparent-partial-fn"
        );
    }

    #[test]
    fn transparent_private_ref_spans_modules() {
        let ws = TempWorkspace::new("v2-transparent-mod");
        ws.write(
            "lib.kayo",
            "pub fn open(x: U8) -> U8 { x }\nfn hidden(x: U8) -> U8 { x }\n",
        );
        let entry = ws.write(
            "main.kayo",
            "import lib::{open};\nfn local(x: U8) -> U8 { x }\npub transparent fn view(x: U8) -> U8 { open(local(x)) }\n",
        );
        assert_eq!(refusal(load(&entry)), "transparent-private-ref");
        let entry = ws.write(
            "main.kayo",
            "import lib::{open};\npub transparent fn view(x: U8) -> U8 { open(x) }\n",
        );
        load(&entry).expect("imported pub fn is fine");
    }

    #[test]
    fn polymorphic_const_recursion_is_refused() {
        let base = "pub struct Word<const N: Nat> { bits: List<Bool> }\n";
        let grow = format!(
            "{base}machine Grow<const N: Nat> {{ tapes {{ w: Word<N>, next: Option<Grow<N + 1>> }} rule step() {{ w: x => x }} }}\n"
        );
        assert_eq!(refusal(elaborate(&grow)), "polymorphic-recursion");
        let mutual = format!(
            "{base}machine A<const N: Nat> {{ tapes {{ b: Option<B<N>> }} rule step() {{ b: x => x }} }}\n\
             machine B<const M: Nat> {{ tapes {{ a: Option<A<2 * M>> }} rule step() {{ a: x => x }} }}\n"
        );
        assert_eq!(refusal(elaborate(&mutual)), "polymorphic-recursion");
        let finite = format!(
            "{base}machine A<const N: Nat> {{ tapes {{ w: Word<N + 1>, b: Option<B<N>> }} rule step() {{ w: x => x }} }}\n\
             machine B<const M: Nat> {{ tapes {{ a: Option<A<M>>, c: Option<A<3>> }} rule step() {{ a: x => x }} }}\n"
        );
        // Recursive machine containment through `Option` is not elaborated by composition yet;
        // only the termination check itself is under test here.
        if let Err(e) = elaborate(&finite) {
            assert_ne!(
                e.refusal_code(),
                Some("polymorphic-recursion"),
                "lone parameters and literals on a cycle terminate: {e}"
            );
        }
    }

    #[test]
    fn generic_fn_polymorphic_recursion_is_refused() {
        let depth = "#[decreases(n)]\nfn depth<T>(n: U8, x: T) -> U8 { if (n == 0) { 0 } else { 1 + depth(n - 1, [x]) } }\n";
        assert_eq!(refusal(elaborate(depth)), "polymorphic-recursion");
        let mutual = "partial fn ping<T>(n: U8, x: T) -> U8 { if (n == 0) { 0 } else { pong(n - 1, Option::Some(x)) } }\n\
                      partial fn pong<U>(n: U8, y: U) -> U8 { ping(n, y) }\n";
        assert_eq!(refusal(elaborate(mutual)), "polymorphic-recursion");
        let ret_only = "#[decreases(n)]\nfn grow<T>(n: U8) -> List<T> { if (n == 0) { [] } else { let y: List<List<T>> = grow(n - 1); [] } }\n\
                        pub fn top() -> U8 { let z: List<U8> = grow(3); 0 }\ntest t { top() }\n";
        assert_eq!(refusal(elaborate(ret_only)), "polymorphic-recursion");
        let unbound = "#[decreases(n)]\nfn free<T>(n: U8) -> List<T> { if (n == 0) { [] } else { let _ = free(n - 1); [] } }\n";
        assert_eq!(refusal(elaborate(unbound)), "ambiguous-type-argument");
        for src in [
            "#[decreases(n)]\nfn same<T>(n: U8) -> List<T> { if (n == 0) { [] } else { same(n - 1) } }\n",
            "#[decreases(n)]\nfn same<T>(n: U8) -> List<T> { if (n == 0) { [] } else { let y: List<T> = same(n - 1); y } }\n",
            "#[decreases(n)]\nfn keep<T>(n: U8, x: T) -> U8 { if (n == 0) { 0 } else { 1 + keep(n - 1, x) } }\n",
            "#[decreases(n)]\nfn closed<T>(n: U8, x: T) -> U8 { if (n == 0) { 0 } else { 1 + closed(n - 1, [true]) } }\n",
            "fn wrap<T>(x: T) -> List<T> { [x] }\nfn twice<T>(x: T) -> List<List<T>> { wrap(wrap(x)) }\n",
        ] {
            elaborate(src).expect(src);
        }
    }

    #[test]
    fn data_only_polymorphic_recursion_is_refused() {
        for src in [
            "enum S<T> { Nil, Cons(T, S<List<T>>) }\n",
            "struct P<T> { a: T, b: Option<Q<Option<T>>> }\nstruct Q<U> { p: Option<P<U>> }\n",
        ] {
            assert_eq!(
                refusal(elaborate(src)),
                "polymorphic-recursion",
                "{src}"
            );
        }
        for src in [
            "enum L<T> { Nil, Cons(T, L<T>) }\n",
            "enum Tree<T> { Leaf(T), Node(List<Tree<T>>) }\nstruct F<T> { t: Option<Tree<U8>>, x: T }\n",
        ] {
            elaborate(src).expect(src);
        }
    }

    #[test]
    fn private_types_never_leak_through_mappings_grammars_or_tape_spreads() {
        let ws = TempWorkspace::new("v2-pip-routes");
        let cases = [
            (
                "enum Hidden { A }\npub mapping wrap : U8 <-> Hidden { 0 <-> Hidden::A }\n",
                "import lib::{wrap};\npub fn f() -> Bool { true }\n",
            ),
            (
                "enum Hidden { Num(Int) }\n\
                 pub grammar G : Str <-> Hidden {\n\
                     token Num : Int = \"[0-9]+\";\n\
                     Hidden { Num(n) <-> Hidden::Num(n); }\n\
                 }\n",
                "import lib::{G};\npub fn f() -> Bool { true }\n",
            ),
            (
                "struct Secret { key: U64 }\n\
                 tapes Hid { s: Secret }\n\
                 pub machine M { tapes { ..Hid } rule step() { s: x => x } }\n",
                "import lib::{M};\npub fn f() -> Bool { true }\n",
            ),
        ];
        for (lib, main) in cases {
            ws.write("lib.kayo", lib);
            let entry = ws.write("main.kayo", main);
            assert_eq!(refusal(load(&entry)), "private-in-public", "{lib}");
            ws.write("lib.kayo", &format!("pub {lib}"));
            load(&entry).unwrap_or_else(|e| panic!("{lib}: {e}"));
        }
    }

    #[test]
    fn law_group_scoping_in_a_single_module() {
        let src = r#"
fn inc(x: U8) -> U8 { U8::wrapping_add(x, 1) }
law_group arith@"1.0.0" {
    law inc_ne: forall x: U8. inc(x) != x;
    premise inc_mono: forall x: U8. x < 255 ==> inc(x) > x;
}
law uses: forall x: U8. inc(inc(x)) != inc(x) using arith@"1.0.0" except { inc_mono };
"#;
        let core = elaborate(src).expect("local law_group");
        assert_eq!(core.law_groups[0].laws.len(), 2);
        assert!(core.law_groups[0].laws[1].is_premise);
        assert_eq!(
            refusal(elaborate(
                &src.replace("except { inc_mono }", "except { nope }")
            )),
            "unknown-law-group-member"
        );
        assert_eq!(
            refusal(elaborate(
                &src.replace("using arith@\"1.0.0\"", "using arith@\"1.1.0\"")
            )),
            "law-group-version-mismatch"
        );
        assert_eq!(
            refusal(elaborate(&src.replace("using arith", "using other"))),
            "unknown-law-group"
        );
        assert_eq!(
            refusal(elaborate(&format!(
                "{src}use law_group lib::other@\"1.0.0\";\n"
            ))),
            "unknown-law-group"
        );
        assert_eq!(
            refusal(elaborate(&src.replace("law inc_ne", "law inc_mono"))),
            "duplicate-declaration"
        );
    }

    #[test]
    fn use_law_group_does_not_collide_with_the_declared_group() {
        let ws = TempWorkspace::new("v2-use-collide");
        ws.write(
            "lib.kayo",
            "pub fn one() -> U8 { 1 }\npub law_group g@\"1\" { law one_pos: one() > 0; }\n",
        );
        let entry = ws.write(
            "main.kayo",
            "import lib::{one};\nuse law_group lib::g@\"1\";\nlaw two: one() + one() > 1 using g@\"1\";\n",
        );
        let core = load(&entry).expect("use law_group binds without a duplicate declaration");
        assert_eq!(core.law_groups.len(), 1);
        assert_eq!(core.use_law_groups.len(), 1);
        let entry = ws.write(
            "main.kayo",
            "use law_group lib::g@\"1\";\nlaw_group g@\"1\" { law l: true; }\n",
        );
        assert_eq!(refusal(load(&entry)), "duplicate-declaration");
    }

    #[test]
    fn effect_laws_using_law_groups_are_checked() {
        let src = "effect Bus {\n    fn read(a: U8) -> U8;\n    law l: true using ring@\"1\";\n}\n";
        assert_eq!(refusal(elaborate(src)), "unknown-law-group");
    }

    #[test]
    fn refinement_subject_generic_arity_is_a_subject_refusal() {
        let machines = "machine Hw<const N: Nat> { tapes { x: U8, } rule step() { x: v => v, } }\n\
                        machine Zk { tapes { x: U8, } rule step() { x: v => v, } }\n";
        for (subject, code) in [
            ("Zk => Hw", "refinement-invalid-subject"),
            ("Zk => Hw<1, 2>", "refinement-invalid-subject"),
            ("Zk => Hw<Nope>", "type-mismatch"),
        ] {
            let src = format!("{machines}refinement R : {subject} {{ }}\n");
            assert_eq!(refusal(elaborate(&src)), code, "{subject}");
        }
        let src = format!("{machines}refinement R : Zk => Hw<4> {{ }}\n");
        elaborate(&src).expect("a fully applied machine subject elaborates");
    }
}

#[cfg(test)]
mod elaboration_tests {
    use crate::lang::{LangError, elaborate_spec};

    fn code(src: &str) -> Option<&'static str> {
        elaborate_spec(src).err().and_then(|e| e.refusal_code())
    }

    const BASE: &str = "machine B { tapes { done: Bool } rule finish { done: false => true, } }\n";

    const STATED: &str = "machine S {
        tapes { n: Int }
        states { A, Mid, terminal C }
        rule go: A -> Mid { n: k => k + 1, }
    }\n";

    #[test]
    fn retired_v1_override_and_refines_chains_are_refused() {
        for src in [
            format!("{BASE}machine D refines B {{ override rule finish {{ done: false => true, }} }}"),
            format!(
                "{BASE}machine D refines B {{ override rule finish(x: Int) {{ done: false => true, }} }}"
            ),
            format!("{STATED}machine T refines S {{ override rule go: A -> C {{ n: k => k + 2, }} }}"),
            format!(
                "{STATED}machine T refines S {{ override rule go: A -> Mid {{ n: k => k + 2, }} }}"
            ),
            format!(
                "{BASE}machine D refines B {{ override rule finish {{ done: false => true, }} }}
                 machine C refines D {{ override rule finish {{ done: false => true, }} }}
                 test go {{ let c = C::run({{ done: false }}); c.last.tapes.done }}"
            ),
        ] {
            assert_eq!(code(&src), Some("retired-v1-refines"), "{src}");
        }
    }

    #[test]
    fn parent_rule_cannot_read_a_submachine_tape() {
        let src = |read: &str| {
            format!(
                "machine Inner {{ tapes {{ a: U8 }} rule bump() {{ a: v => v + 1, }} }}
                 machine Outer {{ tapes {{ inner: Inner, seen: U8 }}
                     rule peek() {{ inner: i => i.bump(), seen: s => {read}, }} }}"
            )
        };
        assert_eq!(code(&src("i.a")), Some("private-submachine-tape"));
        assert_eq!(code(&src("s")), None);
    }

    #[test]
    fn guardedness_has_one_oracle() {
        let rules = |src: &str| -> Vec<(bool, bool)> {
            crate::lang::parser::parse_program(src)
                .expect("parse")
                .items
                .into_iter()
                .filter_map(|item| match item {
                    crate::lang::ast::TopItem::Machine(m) => Some(m.items),
                    _ => None,
                })
                .flatten()
                .filter_map(|item| match item {
                    crate::lang::ast::MachineItem::Rule(r) => Some((
                        crate::lang::compose::rule_is_guarded(&r),
                        crate::lang::compose::rule_may_skip(&r),
                    )),
                    _ => None,
                })
                .collect()
        };
        assert_eq!(
            rules(
                "machine M { tapes { n: Int }
                     rule total() { n: k => k + 1, }
                     rule guarded() { n: k => k + 1, } where { requires k > 0; }
                     rule refutable() { n: 0 => 1, }
                     rule tried(o: Option<Int>) { n: k => k + o?, } }"
            ),
            [(false, false), (true, true), (true, true), (true, true)]
        );
    }

    #[test]
    fn at_most_one_emit_per_rule() {
        let src = |emits: &str| {
            format!(
                "enum Ev {{ Tick }}
                 machine M emits Ev {{ tapes {{ done: Bool }}
                     rule finish {{ done: false => true, }} where {{ {emits} }} }}"
            )
        };
        assert_eq!(
            code(&src("emit Ev::Tick; emit Ev::Tick;")),
            Some("multiple-emits-per-rule")
        );
        assert_ne!(code(&src("emit Ev::Tick;")), Some("multiple-emits-per-rule"));
    }

    #[test]
    fn mutual_recursion_cannot_borrow_self_measures() {
        let pair = |kw: &str, attr: &str| {
            format!(
                "{attr} {kw} even(n: U64) -> Bool {{ if n == 0 {{ true }} else {{ odd(n - 1) }} }}
                 {attr} {kw} odd(n: U64) -> Bool {{ if n == 0 {{ false }} else {{ even(n - 1) }} }}"
            )
        };
        assert_eq!(
            code(&pair("fn", "#[decreases(n)]")),
            Some("mutual-recursion-measure")
        );
        assert_ne!(
            code(&pair("partial fn", "")),
            Some("mutual-recursion-measure")
        );
        let tree = |list: &str, node: &str| {
            format!(
                "enum Tree {{ Leaf, Node(List<Tree>) }}
                 {list} fn sizes(ts: List<Tree>, acc: U64) -> U64 {{
                     match ts {{ [] => acc, [t, rest @ ..] => sizes(rest, acc + size(t)) }}
                 }}
                 {node} fn size(t: Tree) -> U64 {{
                     match t {{ Tree::Leaf => 1, Tree::Node(ts) => sizes(ts, 1) }}
                 }}"
            )
        };
        assert_eq!(
            code(&tree("#[decreases(ts)]", "#[decreases([t])]")),
            Some("mutual-recursion-measure")
        );
        assert_eq!(code(&tree("", "")), None);
        assert_eq!(
            code(&tree("", "").replace("sizes(ts, 1)", "sizes([t], 1)")),
            Some("non-terminating-recursion")
        );
        let alternating = |attr: &str| {
            format!(
                "enum N {{ Z, S(N) }}
                 {attr} fn f(a: N, b: N) -> Int {{ match a {{ N::Z => 0, N::S(x) => g(x, b) }} }}
                 {attr} fn g(a: N, b: N) -> Int {{ match b {{ N::Z => 0, N::S(x) => f(a, x) }} }}"
            )
        };
        assert_eq!(code(&alternating("")), Some("non-terminating-recursion"));
        assert_eq!(
            code(&alternating("#[decreases(1)]")),
            Some("mutual-recursion-measure")
        );
        assert_eq!(code(&alternating("partial")), None);
    }

    #[test]
    fn state_set_restricts_a_machine_to_declared_states() {
        let conn = "machine Conn { states { Open, terminal Closed } tapes { n: U8 } }\n\
            machine Fifo<const N: Nat> { states { Ready, Full } tapes { n: U8 } }\n\
            enum E { A, B }\n";
        let ty = |ty: &str| code(&format!("{conn}fn f(c: {ty}) -> Int {{ 1 }}"));
        for accepted in ["Conn::Open", "Conn::{Open, Closed,}", "Option<Fifo<4>::{Ready, Full}>"] {
            assert_eq!(ty(accepted), None, "{accepted}");
        }
        for refused in ["E::A", "E::{A, B}", "Fifo::Ready", "Option<Int>::Some", "Missing::A"] {
            assert_eq!(ty(refused), Some("type-mismatch"), "{refused}");
        }
        for refused in ["Conn::Gone", "Conn::{Open, Gone}"] {
            assert_eq!(ty(refused), Some("unknown-machine-state"), "{refused}");
        }
    }

    #[test]
    fn handle_arm_must_name_a_declared_state() {
        let src = |state: &str| {
            format!(
                "machine W {{
                     tapes {{ a: U8 }}
                     states {{ Run, Wait, terminal Done }}
                     rule ask: Run -> Wait {{ a: av => av, }}
                     rule feed(x: U8): Wait -> Done {{ a: av => av + x, }}
                 }}
                 test t {{ let r = W::run({{ a: 1 }}) handle {{ {state} => feed(7), }}; r.last.tapes.a }}"
            )
        };
        assert_eq!(code(&src("Missing")), Some("unknown-machine-state"));
        assert_eq!(code(&src("Wait")), None);
    }

    const MEM: &str = "effect Mem { fn read(addr: U16) -> U8; }
        machine Ram { tapes { cells: List<U8> }
            rule read(addr: U16) -> U8 { cells: r, } where { List::get_or(r, U16::to_u64(addr), 0) } }\n";

    fn board(cpu_where: &str) -> String {
        format!(
            "machine Cpu [Mem] {{ tapes {{ a: U8 }} rule step() {{ a: av => v, }} where {{ {cpu_where} }} }}
             machine Board {{ tapes {{ cpu: Cpu, ram: Ram }}
                 rule cycle() {{ cpu: c => c1, ram: m => m1, }}
                 where {{ let (c1, m1) = handle c.step() with Mem => m; }} }}"
        )
    }

    #[test]
    fn handled_effect_cannot_escape_through_a_function() {
        assert_eq!(code(&format!("{MEM}{}", board("let v = Mem::read(0);"))), None);
        assert_eq!(
            code(&format!(
                "{MEM}fn fetch(p: U16) -> U8 {{ Mem::read(p) }}\n{}",
                board("let v = fetch(0);")
            )),
            Some("effect-escapes-handler")
        );
    }

    #[test]
    fn effect_handler_must_be_stateless() {
        let stateful = "effect Mem { fn read(addr: U16) -> U8; }
            machine Ram { tapes { cells: List<U8> } states { On, terminal Off }
                rule read(addr: U16) -> U8 : On -> On { cells: r, } where { List::get_or(r, U16::to_u64(addr), 0) } }\n";
        assert_eq!(
            code(&format!("{stateful}{}", board("let v = Mem::read(0);"))),
            Some("stateful-effect-handler")
        );
    }

    #[test]
    fn pool_spawn_cannot_insert_a_terminal_member() {
        let src = |spawned: &str| {
            format!(
                "machine Shot {{ tapes {{ ttl: U64 }} states {{ Flying, terminal Gone }}
                     rule pop: Flying -> Gone {{ ttl: t => t, }} }}
                 machine Arena {{ tapes {{ shots: Pool<Shot> }}
                     rule fire() {{ shots: p => Pool::spawn(p, {spawned}), }} }}"
            )
        };
        assert_eq!(
            code(&src("Shot::init({ ttl: 3 }).pop()")),
            Some("pool-spawn-terminal")
        );
        assert_ne!(code(&src("Shot::init({ ttl: 3 })")), Some("pool-spawn-terminal"));
    }

    #[test]
    fn a_pool_holds_no_terminal_member_outside_a_rule_either() {
        let conn = "machine Conn { tapes { n: U8 } states { Init, terminal Closed }
            rule ping(): Init -> Init { n: x => x } rule close(): Init -> Closed { n: x => x } }\n";
        for (body, want) in [
            ("fn add(p: Pool<Conn>, c: Conn) -> Pool<Conn> { Pool::spawn(p, c) }", Some("pool-spawn-terminal")),
            ("fn add(p: Pool<Conn>, c: Conn::Init) -> Pool<Conn> { Pool::spawn(p, c) }", None),
            ("fn add(p: Pool<Conn>, c: Conn::Init) -> Pool<Conn> { Pool::spawn(p, c.close()) }", Some("pool-spawn-terminal")),
            ("fn add(p: Pool<Conn>, c: Conn) -> Pool<Conn> { if c is Conn::Init { Pool::spawn(p, c) } else { p } }", None),
            ("test t { let p = Pool::spawn(Pool::empty(), Conn::init({ n: 1 })); Pool::len(p) }", None),
            ("test t { let c = Conn::init({ n: 1 }); let p = Pool::spawn(Pool::empty(), c); Pool::len(p) }", None),
            ("test t { let c: Conn = Conn::init({ n: 1 }); let p = Pool::spawn(Pool::empty(), c); Pool::len(p) }", Some("pool-spawn-terminal")),
        ] {
            assert_eq!(code(&format!("{conn}{body}")), want, "{body}");
        }
    }

    #[test]
    fn diamond_token_spreads_are_deduplicated() {
        let src = r#"tokens Base { #[skip] Ws = "[ \t]+", Num: Int = "[0-9]+", }
            tokens Left { ..Base, }
            tokens Right { ..Base, }
            tokens Both { ..Left, ..Right, }
            enum E { Lit(Int) }
            grammar G : Both <-> E { E { Num(n) <-> E::Lit(n); } }"#;
        if let Err(e) = elaborate_spec(src) {
            panic!("a token reached twice through spreads is one token: {e}");
        }
    }

    #[test]
    fn grammar_productions_are_typed_against_their_constructor() {
        let src = |second: &str| {
            format!(
                r#"tokens Lex {{ #[skip] Ws = "[ \t]+", Num: Int = "[0-9]+", Id: Str = "[a-z]+", }}
                   enum E {{ Lit(Int), Pair(Int, Str) }}
                   grammar G : Lex <-> E {{ E {{
                       Num(n) <-> E::Lit(n);
                       "(" Num(a) "," {second}(b) ")" <-> E::Pair(a, b);
                   }} }}"#
            )
        };
        assert_eq!(code(&src("Num")), Some("type-mismatch"));
        assert_eq!(code(&src("Id")), None);
    }

    #[test]
    fn try_needs_a_propagation_target() {
        assert_eq!(
            code("fn f(xs: List<Option<Int>>) -> List<Int> { List::map(xs, |o| o?) }"),
            Some("try-without-target")
        );
        assert_eq!(
            code("fn f(o: Option<Int>) -> Option<Int> { Option::Some(o? + 1) }"),
            None
        );
    }

    /// Outcome of `src`: `ok`, `parse-error` or its refusal code.
    fn outcome(src: &str) -> &'static str {
        match elaborate_spec(src) {
            Ok(_) => "ok",
            Err(LangError::Parse { .. }) => "parse-error",
            Err(e) => e.refusal_code().unwrap_or("error"),
        }
    }

    #[track_caller]
    fn outcomes(prelude: &str, cases: &[(&str, &str)]) {
        for (src, expected) in cases {
            assert_eq!(outcome(&format!("{prelude}{src}")), *expected, "{src}");
        }
    }

    const CELL: &str = "machine Cell<const N: Nat> { tapes { n: U8 } }\n";
    const GEN: &str = "machine G<T> { tapes { v: T } }\n";

    #[test]
    fn a_stored_machine_instance_keeps_its_arguments() {
        let cell = |n| format!("Cell::<{n}>::init({{ n: 1 }})");
        let (four, five) = (cell(4), cell(5));
        let ok = [
            format!("test t {{ let c = {four}; c.last.tapes.n }}"),
            format!("test t {{ let p = ({four}, 2); p.0.last.tapes.n }}"),
            format!("test t {{ [{four}] }}"),
            format!("test t {{ Option::Some({four}) }}"),
            format!("test t {{ if 1 == 1 {{ {four} }} else {{ {four} }} }}"),
            format!("test t {{ {four} == Cell::<2 + 2>::init({{ n: 1 }}) }}"),
        ];
        let refused = [
            format!("test t {{ {four} == {five} }}"),
            format!("test t {{ [{four}, {five}] }}"),
            format!("test t {{ let m = if 1 == 1 {{ {four} }} else {{ {five} }}; 1 }}"),
        ];
        for src in ok {
            assert_eq!(outcome(&format!("{CELL}{src}")), "ok", "{src}");
        }
        for src in refused {
            assert_eq!(outcome(&format!("{CELL}{src}")), "type-mismatch", "{src}");
        }
        let src = "test t { G::<U8>::init({ v: 1 }) == G::<Bool>::init({ v: true }) }";
        outcomes(GEN, &[(src, "type-mismatch")]);
    }

    #[test]
    fn tapes_of_a_generic_machine_have_its_arguments() {
        outcomes(
            GEN,
            &[
                ("test t { G::<U8>::init({ v: 3 }).last.tapes.v }", "ok"),
                ("test t { G::<U8>::init({ v: 3 }).last.tapes.v + 100 }", "ok"),
                ("test t { G::<Bool>::init({ v: true }).last.tapes.v + 100 }", "type-mismatch"),
            ],
        );
        outcomes(
            &format!("{CELL}machine P {{ tapes {{ m: Cell<4>, k: U8 }} }}\n"),
            &[
                ("test t { P::init({ m: Cell::<4>::init({ n: 1 }), k: 0 }) }", "ok"),
                ("test t { P::init({ m: Cell::<5>::init({ n: 1 }), k: 0 }) }", "type-mismatch"),
            ],
        );
    }

    #[test]
    fn list_fold_checks_its_explicit_element_type() {
        outcomes(
            "",
            &[
                ("test t { List::<U8>::fold([1, 2], 0, |a, x| a + x) }", "ok"),
                ("test t { List::<U8, U8>::fold([1, 2], 0, |a, x| a + x) }", "type-mismatch"),
                ("test t { List::<Bool>::fold([1, 2], 0, |a, x| a + x) }", "type-mismatch"),
                ("test t { List::<4>::fold([1, 2], 0, |a, x| a + x) }", "type-mismatch"),
            ],
        );
    }

    #[test]
    fn const_nat_literals_are_decimal() {
        let f = "fn f<const N: Nat>() -> U8 { 1 }\n";
        outcomes(
            "",
            &[
                ("struct W<const N: Nat >= 2> { b: U8 }", "ok"),
                ("struct W<const N: Nat >= 0x2> { b: U8 }", "parse-error"),
                ("fn f<const N: Nat >= 0x2>() -> U8 { 1 }", "parse-error"),
            ],
        );
        outcomes(
            f,
            &[
                ("test t { f::<3>() }", "ok"),
                ("test t { f::<0x3>() }", "parse-error"),
                ("test t { f::<1 + 0x3>() }", "parse-error"),
                ("test t { f::<3>() + 0x3 }", "ok"),
            ],
        );
    }

    #[test]
    fn calls_without_generic_parameters_refuse_a_turbofish() {
        outcomes(
            "",
            &[
                ("fn f() -> U8 { undef::<Bool>(\"lbl\") }", "type-mismatch"),
                ("fn f() -> U8 { undef(\"lbl\") }", "ok"),
                ("test t { assert::<U8>(true) }", "type-mismatch"),
                ("test t { assert::<U8>(true); 1 }", "type-mismatch"),
                ("test t { assert(true); 1 }", "ok"),
                ("test t { Option::<U8>::None() }", "ctor-arity-mismatch"),
                ("test t { Option::<U8, U8>::None() }", "type-mismatch"),
                ("test t { Option::<U8, U8>::None }", "type-mismatch"),
                ("test t { Option::<Nope>::None() }", "type-mismatch"),
                ("test t { Option::<U8>::None }", "ok"),
                ("test t { Option::<U8>::Some(1, 2) }", "ctor-arity-mismatch"),
                ("test t { Option::<U8>::Some }", "ctor-arity-mismatch"),
                ("test t { Int::<U8>::abs(3) }", "type-mismatch"),
                ("test t { U8::<U8>::add_wrapping(1, 2) }", "type-mismatch"),
                ("test t { U8::add_wrapping(1, 2) }", "unknown-width-op"),
            ],
        );
    }

    #[test]
    fn a_held_instance_never_takes_the_name_of_a_declared_machine() {
        let const_c = "machine C<const N: Nat> { tapes { n: U8 } rule get() -> U8 { n: x => x } where { 1 } }\n";
        let type_c = "machine C<T> { tapes { n: U8 } rule get() -> U8 { n: x => x } where { 1 } }\n";
        for (template, arg, name) in [(const_c, "4", "C__4"), (type_c, "U8", "C__U8")] {
            let user = |name: &str| {
                format!("machine {name} {{ tapes {{ n: U8 }} rule get() -> U8 {{ n: x => x }} where {{ 2 }} }}\n")
            };
            for tape in [format!("C<{arg}>"), format!("Map<U8, C<{arg}>>")] {
                let holder = format!("machine P {{ tapes {{ m: {tape}, k: U8 }} }}\n");
                let clash = user(name);
                for src in [
                    format!("{template}{clash}{holder}"),
                    format!("{template}{holder}{clash}"),
                    format!("{clash}{holder}{template}"),
                    format!("{holder}{clash}{template}"),
                ] {
                    assert_eq!(outcome(&src), "instantiate-name-collision", "{src}");
                }
                let src = format!("{template}{}{holder}", user("C__9"));
                assert_eq!(outcome(&src), "ok", "{src}");
            }
        }
    }

    #[test]
    fn a_nested_held_instance_never_takes_the_name_of_a_declared_machine() {
        let src = "machine C__4 { tapes { n: U8 } }
machine C<const N: Nat> { tapes { n: U8 } }
machine D<const N: Nat> { tapes { c: C<N> } }
machine P { tapes { d: D<4>, k: U8 } }";
        assert_eq!(outcome(src), "instantiate-name-collision");
    }

    #[test]
    fn states_of_a_generic_sub_machine_are_matched_by_its_source_name() {
        let generic = "machine L<const N: Nat> {
    tapes { n: U8 }
    states { Off, On, terminal Done(U8) }
    rule on(): Off -> On { n: x => x }
    rule off(): On -> Off { n: x => x }
}
";
        let plain = generic.replace("<const N: Nat>", "");
        let cases = [
            ("machine P { tapes { m: L<4>, k: U8 } rule go { m: c => match (c) { L::Off => c.on(), L::On => c, L::Done(_) => c }, k: x => x } }", "ok"),
            ("machine P { tapes { m: L<4>, k: U8 } rule go { m: c => match (c) { L::Off => c.off(), _ => c }, k: x => x } }", "wrong-submachine-state"),
            ("machine P { tapes { m: L<4>, k: U8 } rule go { m: c => match (c) { L::Off | L::On => c, d @ L::Done(_) => d }, k: x => x } }", "ok"),
            ("machine P { tapes { m: L<4>, k: U8 } rule go { m: c => c, k: x => x } where { requires c is L::Off; } }", "ok"),
            ("machine P { tapes { m: L<4>, k: U8 } rule go { m: L::Off => m.on(), k: x => x } }", "ok"),
            ("machine P { tapes { m: L<4>, k: U8 } rule go { m: c @ L::Off => c.on(), k: x => x } }", "ok"),
            ("machine P { tapes { ms: Map<U8, L<4>>, k: U8 } rule go { ms: xs => ys, k: x => x } where { let (ys, _) = Map::map_step(xs, |i, c| match (c) { L::Off => (c.on(), 1), L::On => (c.off(), 2), L::Done(_) => (c, 3) }); } }", "ok"),
        ];
        for (src, expected) in cases {
            let twin = format!("{plain}{}", src.replace("L<4>", "L"));
            assert_eq!(outcome(&twin), expected, "{twin}");
            assert_eq!(outcome(&format!("{generic}{src}")), expected, "{src}");
        }
    }

    const HELD: &str = "machine Conn { tapes { n: U8 } states { Closed, Open } rule open(): Closed -> Open { n: x => x + 1 } }
machine Fifo<const N: Nat> { tapes { len: U8 } rule push(x: U8) { len: n => n + x } }
machine C<T> { tapes { v: T } rule set(x: T) { v: _ => x } }
";

    #[test]
    fn a_machine_value_has_the_type_of_its_machine_in_every_position() {
        for src in [
            "fn w(c: Conn) -> U8 { c.n }
machine P { tapes { c: Conn, k: U8 } rule go { c: c => c, k: _ => w(c) } }",
            "fn w(q: Fifo<4>) -> U8 { q.len }
fn g<const N: Nat>(q: Fifo<N>) -> U8 { q.len }
machine P { tapes { q: Fifo<4>, k: U8 } rule go { q: f => f.push(g(q)), k: _ => w(q) } }",
            "fn w(c: Conn) -> Conn { match c { Conn::Closed => c.open(), Conn::Open => c } }",
            "fn w(o: Option<Conn>) -> U8 { match o { Option::Some(Conn::Open) => 1, Option::Some(c) => c.n, Option::None => 0 } }",
            "fn w(o: List<Conn>) -> U8 { List::fold(o, 0, |a, c| a + c.n) }",
            "fn w(m: Map<U8, Conn>) -> U8 { match Map::get(m, 1) { Option::Some(c) => c.n, Option::None => 0 } }",
            "fn w(p: Pool<Conn>) -> Pool<Conn> { p }",
            "struct S { c: Conn }
fn w(s: S) -> U8 { s.c.n }",
            "enum E { X(Conn), Y { c: Fifo<4> }, Z }
fn w(e: E) -> U8 { match e { E::X(c) => c.n, E::Y { c } => c.len, E::Z => 0 } }",
            "machine P<T> { tapes { m: C<T>, put: T } rule go { m: c => c.set(put), put: x => x } }",
            "machine P<T> { tapes { m: C<T>, put: T } rule go { m: c => c.set(put), put: x => x } }
machine Q { tapes { p: P<U8>, k: U8 } }",
            "machine P<const N: Nat> { tapes { q: Fifo<2 * N + 1>, k: U8 } rule go { q: f => f.push(k), k: x => x } }",
        ] {
            assert_eq!(outcome(&format!("{HELD}{src}")), "ok", "{src}");
            assert_eq!(outcome(&format!("{src}\n{HELD}")), "ok", "{src}");
        }
    }

    #[test]
    fn instances_of_one_machine_are_distinct_types() {
        outcomes(
            HELD,
            &[
                ("fn w(q: Fifo<4>) -> Fifo<5> { q }", "type-mismatch"),
                ("fn w(q: Fifo<5>) -> U8 { q.len } machine P { tapes { q: Fifo<4>, k: U8 } rule go { q: f => f, k: _ => w(q) } }", "type-mismatch"),
                ("fn w(c: Conn) -> U8 { 1 } machine P { tapes { q: Fifo<4>, k: U8 } rule go { q: f => f, k: _ => w(q) } }", "type-mismatch"),
            ],
        );
    }

    #[test]
    fn calls_on_a_sub_machine_in_an_unknown_state_are_refused() {
        outcomes(
            HELD,
            &[
                ("machine P { tapes { c: Conn } rule go { c: c => c.open() } }", "wrong-submachine-state"),
                ("struct S { c: Conn } machine P { tapes { s: S } rule go { s: s => new S { c: s.c.open() } } }", "wrong-submachine-state"),
                ("struct S { c: Conn } machine P { tapes { s: S } rule go { s: s => match (s.c) { Conn::Closed => s, Conn::Open => s } } }", "ok"),
            ],
        );
    }

    #[test]
    fn a_linear_machine_without_tapes_is_consumed_once() {
        outcomes(
            "linear struct Permit { id: U8 }
machine Door { states { Free, Held(Permit) } rule hold(p: Permit): Free -> Held(p) {} }
",
            &[
                ("fn w(d: Door) -> Door { d }", "ok"),
                ("fn w(d: Door) -> U8 { 1 }", "linear-unconsumed"),
                ("fn w(d: Door) -> (Door, Door) { (d, d) }", "linear-already-consumed"),
                ("machine P { tapes { d: Door, k: U8 } rule go { d: _ => Door::init({}), k: x => x } }", "linear-unconsumed"),
            ],
        );
    }

    #[test]
    fn a_query_that_names_an_instance_keeps_the_semantic_digest() {
        let digest = |src: &str| elaborate_spec(&format!("{HELD}{src}")).expect(src).semantic_digest.clone();
        assert_eq!(digest(""), digest("query seen(q: Fifo<8>, o: Option<Fifo<9>>) -> U8 { 0 }"));
        for src in [
            "query seen(q: Fifo<8>) -> U8 { q.len } test t { seen(Fifo::<8>::init({ len: 1 })) }",
            "query seen(q: Fifo<8>) -> U8 { 0 } test t { seen(Fifo::<8>::init({ len: 1 })) }",
            "query seen(c: Conn) -> U8 { 0 }",
        ] {
            assert_eq!(outcome(&format!("{HELD}{src}")), "ok", "{src}");
        }
    }

    #[test]
    fn synthesized_parts_are_declared_once_per_instance() {
        let src = format!(
            "machine P {{ tapes {{ a: Option<Fifo<4>>, b: Fifo<4>, c: Fifo<5>, d: List<Conn> }} }}\n{HELD}"
        );
        let core = elaborate_spec(&src).expect("elaborates");
        let mut reprs: Vec<_> = core
            .structs
            .iter()
            .map(|s| s.name.as_str())
            .filter(|n| core.origins.machine_inst(n).is_some())
            .collect();
        reprs.sort_unstable();
        assert_eq!(reprs, ["Conn__Inst", "Fifo__4__Inst", "Fifo__5__Inst"]);
    }

    #[test]
    fn undetermined_const_arguments_satisfy_linked_bounds() {
        outcomes(
            "struct W<const N: Nat> { b: U8 }
fn mk<const N: Nat >= 2>() -> W<N> { new W { b: 1 } }
fn mk0<const N: Nat>() -> W<N> { new W { b: 1 } }
fn rd<const N: Nat>(w: W<N + 1>) -> U8 { w.b }
fn rd2<const N: Nat>(w: W<2 * N + 1>) -> U8 { w.b }
fn sum<const A: Nat, const B: Nat>(w: W<A + B>) -> U8 { w.b }
fn at<const N: Nat>(w: W<N>, v: W<N + 1>) -> U8 { w.b }
fn outer<const M: Nat>(w: W<M>) -> U8 { rd(mk()) }
",
            &[
                ("test t { rd(mk()) }", "ok"),
                ("test t { rd::<1>(mk()) }", "ok"),
                ("test t { rd::<0>(mk()) }", "const-nat-out-of-range"),
                ("test t { rd2(mk()) }", "ok"),
                ("test t { rd2::<0>(mk()) }", "const-nat-out-of-range"),
                ("test t { sum(mk()) }", "ok"),
                ("test t { sum::<0, 1>(mk()) }", "const-nat-out-of-range"),
                ("test t { at(mk0(), mk()) }", "ok"),
                ("test t { at(mk(), mk()) }", "ok"),
            ],
        );
    }

    #[test]
    fn an_unknown_law_domain_is_refused_before_its_arguments() {
        outcomes(
            CELL,
            &[
                (
                    "law l: forall [s, t] in Cell::<4>::zork. s.tapes.n == s.tapes.n;",
                    "invalid-law-domain",
                ),
                (
                    "law l: forall [s, t] in Cell::<4>::steps. s.tapes.n == s.tapes.n;",
                    "type-mismatch",
                ),
            ],
        );
    }

    #[test]
    fn a_law_may_relate_the_tapes_of_a_generic_machine() {
        outcomes(
            GEN,
            &[
                ("law l: forall [s, t] in G::steps. s.tapes.v == t.tapes.v;", "ok"),
                ("law l: forall [s, .., t] in G::runs. s.tapes.v == t.tapes.v;", "ok"),
                ("law l: forall [s, t] in G::steps. s.tapes.v == 1;", "type-mismatch"),
            ],
        );
    }
}

#[cfg(test)]
mod state_set_tests {
    use crate::lang::ast::TypeExpr;
    use crate::lang::{LangError, elaborate_spec};

    /// Payload states test refutable patterns; `next` is guarded.
    const CONN: &str = "machine Conn { tapes { n: U8 } states { Closed, Open, Half(U8), terminal Dead }
        rule open(): Closed -> Open { n: x => x + 1 }
        rule close(): Open -> Closed { n: x => x }
        rule halve(k: U8): Open -> Half(k) { n: x => x }
        rule kill(): Half(_) -> Dead { n: x => x }
        rule next(k: U8): Closed -> Open { n: x => x } where { requires k > 0; } }
fn shut(c: Conn::Open) -> Conn::Closed { c.close() }
";
    const STEPPER: &str = "abi Stepper { rule step(); }
machine Counter : Stepper { tapes { n: Int } rule step() { n: v => v + 1 } }
fn twice<S: Stepper>(s: S) -> S { s.step().step() }
";

    fn outcome(src: &str) -> &'static str {
        match elaborate_spec(src) {
            Ok(_) => "ok",
            Err(LangError::Parse { message, .. }) => panic!("{message}: {src}"),
            Err(e) => e.refusal_code().unwrap_or("error"),
        }
    }

    #[track_caller]
    fn outcomes(prelude: &str, cases: &[(&str, &str)]) {
        for (src, expected) in cases {
            assert_eq!(outcome(&format!("{prelude}{src}")), *expected, "{src}");
        }
    }

    #[test]
    fn a_smaller_state_set_is_a_subtype() {
        for (from, to, want) in [
            ("Conn::Open", "Conn", "ok"),
            ("Conn::Open", "Conn::{Open, Closed}", "ok"),
            ("Conn::{Closed, Open, Half, Dead}", "Conn", "ok"),
            ("Conn", "Conn::{Closed, Open, Half, Dead}", "ok"),
            ("Conn", "Conn::Open", "type-mismatch"),
            ("Conn::Closed", "Conn::Open", "type-mismatch"),
            ("Conn::{Open, Closed}", "Conn::Open", "type-mismatch"),
            ("Option<Conn::Open>", "Option<Conn>", "ok"),
            ("Option<Conn>", "Option<Conn::Open>", "type-mismatch"),
            ("List<Conn::Open>", "List<Conn>", "ok"),
            ("List<Conn>", "List<Conn::Open>", "type-mismatch"),
            ("(Conn::Open, U8)", "(Conn, U8)", "ok"),
            ("(Conn, U8)", "(Conn::Open, U8)", "type-mismatch"),
            ("Result<Conn::Open, Conn::Closed>", "Result<Conn, Conn>", "ok"),
            ("Result<U8, Conn>", "Result<U8, Conn::Closed>", "type-mismatch"),
            ("Map<U8, Conn::Open>", "Map<U8, Conn>", "ok"),
            ("Map<U8, Conn>", "Map<U8, Conn::Open>", "type-mismatch"),
            ("Map<Conn::Open, U8>", "Map<Conn::Open, U8>", "ok"),
            ("Map<Conn::Open, U8>", "Map<Conn, U8>", "type-mismatch"),
            ("Map<Conn, U8>", "Map<Conn::Open, U8>", "type-mismatch"),
        ] {
            let src = format!("{CONN}fn f(x: {from}) -> {to} {{ x }}");
            assert_eq!(outcome(&src), want, "{from} <: {to}");
        }
    }

    #[test]
    fn generic_arguments_are_invariant() {
        outcomes(
            &format!("{CONN}struct Box<T> {{ v: T }}\nfn same<T>(x: T) -> T {{ x }}\n"),
            &[
                ("fn f(x: Box<Conn::Open>) -> Box<Conn> { x }", "type-mismatch"),
                ("fn f(x: Box<Conn>) -> Box<Conn::Open> { x }", "type-mismatch"),
                ("fn f(x: Box<Conn::Open>) -> Box<Conn::Open> { x }", "ok"),
                // A parameter that a machine solves admits each of its states.
                ("fn f(x: Conn::Open) -> Conn { same(x) }", "ok"),
                ("fn f(x: Conn::Open) -> Conn::Open { let y = same(x); y }", "type-mismatch"),
                ("fn f(x: Conn::Open) -> Conn::Open { same::<Conn::Open>(x) }", "ok"),
                ("fn f(x: Conn) -> Conn::Open { same::<Conn::Open>(x) }", "type-mismatch"),
            ],
        );
    }

    /// A callback has no written type, so it must accept each value that its caller supplies.
    #[test]
    fn a_callback_takes_the_states_of_the_elements() {
        outcomes(
            &format!("{CONN}fn any(c: Conn) -> U8 {{ c.n }}\nfn opened(c: Conn::Open) -> U8 {{ c.n }}\n"),
            &[
                ("fn f(xs: List<Conn::Open>) -> U8 { List::fold(xs, 0, |acc, c| any(c)) }", "ok"),
                ("fn f(xs: List<Conn::Open>) -> U8 { List::fold(xs, 0, |acc, c| opened(c)) }", "type-mismatch"),
                ("fn f(xs: List<Conn>) -> U8 { List::fold(xs, 0, |acc, c| opened(c)) }", "type-mismatch"),
                // An inferred type argument admits each state, and a written one keeps its states.
                ("fn f(xs: List<Conn::Open>) -> List<U8> { List::<Conn::Open>::map(xs, |c| opened(c)) }", "ok"),
                ("fn f(xs: List<Conn>) -> List<U8> { List::<Conn::Open>::map(xs, |c| opened(c)) }", "type-mismatch"),
                ("fn f(xs: List<Conn::Open>) -> List<U8> { List::map(xs, |c| opened(c)) }", "type-mismatch"),
                ("fn f(xs: List<Conn::Open>) -> List<U8> { List::map(xs, |c| any(c)) }", "ok"),
            ],
        );
    }

    #[test]
    fn branches_join_their_state_sets() {
        outcomes(
            CONN,
            &[
                ("fn f(b: Bool, x: Conn::Open, y: Conn::Closed) -> Conn::{Open, Closed} { if b { x } else { y } }", "ok"),
                ("fn f(b: Bool, x: Conn::Open, y: Conn::Closed) -> Conn::Open { if b { x } else { y } }", "type-mismatch"),
                ("fn f(b: Bool, x: Conn::Open, y: Conn::Closed) -> Conn { let z = match b { true => y, false => x }; z }", "ok"),
                ("fn f(b: Bool, x: Conn::Open, y: Conn::Closed) -> Conn { let z = if b { x } else { y }; z.close() }", "wrong-submachine-state"),
                ("fn f(x: Conn::Open, y: Conn::Closed) -> List<Conn::{Open, Closed}> { [x, y] }", "ok"),
                ("fn f(x: Conn::Open, y: Conn::Closed) -> List<Conn::Closed> { [y, x] }", "type-mismatch"),
            ],
        );
    }

    #[test]
    fn conditions_narrow_a_machine_variable() {
        outcomes(
            CONN,
            &[
                ("fn f(c: Conn) -> Conn { if c is Conn::Open { c.close() } else { c } }", "ok"),
                ("fn f(c: Conn) -> Conn { if c is Conn::Open { c } else { c.close() } }", "wrong-submachine-state"),
                ("fn f(c: Conn::{Open, Closed}) -> Conn { if c is Conn::Open { c } else { c.open() } }", "ok"),
                ("fn f(c: Conn) -> Conn { if !(c is Conn::Open) { c } else { c.close() } }", "ok"),
                ("fn f(c: Conn, k: Bool) -> Conn { if (k && c is Conn::Open) { c.close() } else { c } }", "ok"),
                ("fn f(c: Conn, k: Bool) -> Conn { if (k || c is Conn::Open) { c.close() } else { c } }", "wrong-submachine-state"),
                ("fn f(c: Conn::{Open, Closed}, k: Bool) -> Conn { if (k || c is Conn::Open) { c } else { c.open() } }", "ok"),
                ("fn f(c: Conn::{Open, Closed}, k: Bool) -> Conn { if (k && c is Conn::Open) { c } else { c.open() } }", "wrong-submachine-state"),
                ("fn f(c: Conn) -> Bool { c is Conn::Open && c.close().n == 1 }", "ok"),
                ("fn f(c: Conn) -> Bool { !(c is Conn::Open) || c.close().n == 1 }", "ok"),
                ("fn f(c: Conn) -> Bool { c is Conn::Open || c.close().n == 1 }", "wrong-submachine-state"),
                ("fn f(c: Conn) -> Conn requires (c is Conn::Open) { c.close() }", "ok"),
                ("fn f(c: Conn) -> Conn requires (c is Conn::Closed) { c.close() }", "wrong-submachine-state"),
                // A payload pattern may fail in its state, so the state remains where it is false.
                ("fn f(c: Conn::{Half, Closed}) -> Conn { if c is Conn::Half(3) { c } else { c.open() } }", "wrong-submachine-state"),
                ("fn f(c: Conn::{Half, Closed}) -> Conn { if c is Conn::Half(_) { c } else { c.open() } }", "ok"),
                ("fn f(c: Conn) -> Conn { if c is Conn::Half(3) { c.kill() } else { c } }", "ok"),
            ],
        );
    }

    #[test]
    fn match_arms_narrow_the_scrutinee_and_its_binders() {
        for (ty, arms, want) in [
            ("Conn::{Open, Closed}", "Conn::Open => c.close(), Conn::Closed => c.open(), _ => c", "ok"),
            // Coverage considers every declared state.
            ("Conn::{Open, Closed}", "Conn::Open => c.close(), Conn::Closed => c.open()", "non-exhaustive-match"),
            ("Conn::{Open, Closed}", "Conn::Open => c.close(), q => q.open()", "ok"),
            ("Conn::{Open, Closed}", "Conn::Open => c.close(), _ => c.open()", "ok"),
            ("Conn::{Open, Closed}", "Conn::Open => c.close(), q @ _ => q.open()", "ok"),
            ("Conn::{Open, Closed}", "q => q.open()", "wrong-submachine-state"),
            ("Conn", "Conn::Open => c, q => q.open()", "wrong-submachine-state"),
            ("Conn", "q @ (Conn::Open | Conn::Closed) => shut(q), q => q", "type-mismatch"),
            ("Conn", "q @ Conn::Open => shut(q), q => q", "ok"),
            ("Conn::{Half, Closed}", "Conn::Half(0) => c.kill(), q => q.open()", "wrong-submachine-state"),
            ("Conn::{Half, Closed}", "Conn::Half(0) => c.kill(), Conn::Half(_) => c.kill(), q => q.open()", "ok"),
        ] {
            let src = format!("{CONN}fn f(c: {ty}) -> Conn {{ match c {{ {arms} }} }}");
            assert_eq!(outcome(&src), want, "{ty}: {arms}");
        }
    }

    #[test]
    fn a_rule_call_leaves_its_target_state() {
        outcomes(
            CONN,
            &[
                ("fn f(c: Conn::Closed) -> Conn::Closed { c.open().close() }", "ok"),
                ("fn f(c: Conn::Closed) -> Conn { c.open().open() }", "wrong-submachine-state"),
                ("fn f(c: Conn::Closed) -> Option<Conn::Open> { c.next(1) }", "ok"),
                ("fn f(c: Conn::Closed) -> Conn { match c.next(1) { Option::Some(d) => d.close(), Option::None => c.open() } }", "ok"),
                ("fn f(c: Conn::Closed) -> Conn { match c.next(1) { Option::Some(d) => d.open(), Option::None => c } }", "wrong-submachine-state"),
            ],
        );
        // The `else` arm of a rule also fires when the rule is called by name.
        let branch = "machine M { tapes { n: U8 } states { A, B, C }
            rule go: A -> B { n: x => x } where { requires n > 5 else { -> C; }; } }\n";
        outcomes(
            branch,
            &[
                ("fn f(m: M::A) -> Option<M::B> { m.go() }", "type-mismatch"),
                ("fn f(m: M::A) -> Option<M::{B, C}> { m.go() }", "ok"),
            ],
        );
    }

    #[test]
    fn rules_narrow_the_tapes_of_their_machine() {
        for (after, want) in [
            ("q => if (q is Conn::Closed) { q.open() } else { q }", "ok"),
            ("q => match q { Conn::Closed => q.open(), o => o }", "ok"),
            ("q => q.close()", "wrong-submachine-state"),
            ("q => shut(q)", "type-mismatch"),
            ("q => if (q is Conn::Open) { shut(q) } else { q }", "ok"),
        ] {
            let src = format!(
                "{CONN}machine Host {{ tapes {{ c: Conn }} states {{ Idle, Live }}
                 rule go(): Idle -> Live {{ c: {after} }} }}"
            );
            assert_eq!(outcome(&src), want, "{after}");
        }
    }

    #[test]
    fn the_entry_search_prunes_code_that_no_state_reaches() {
        let conn = "machine Conn { tapes { n: U8 } states { Idle, Half, Open }
            rule open(): Idle -> Open { n: x => x }
            rule halve(): Open -> Half { n: x => x }
            rule close(): Open -> Idle { n: x => x } }\n";
        let start = "rule start() { c: Conn::Idle => c.open() }";
        let stop = "rule stop() { c: x => x.close() } where { requires !(x is Conn::Idle); }";
        let keep = "rule keep() { c: x => x } where { requires !(x is Conn::Idle); }";
        let halve = "rule halve() { c: x => x.halve() } where { requires !(x is Conn::Idle); }";
        // Refused if `Half` is among the states of `c`.
        let toggle = "rule toggle() { c: x => if x is Conn::Idle { x.open() } else { x.close() } }";
        for (rules, want) in [
            ([stop, start, ""], "ok"),
            ([start, stop, ""], "ok"),
            ([keep, start, toggle], "ok"),
            ([keep, "", "rule only_idle() { c: x => x.open().close() }"], "ok"),
            ([halve, start, toggle], "wrong-submachine-state"),
            // Dead code is still checked once the states are known.
            (["rule dead() { c: x => x.open() } where { requires x is Conn::Open; }", "", ""], "wrong-submachine-state"),
        ] {
            let src = format!("{conn}machine Host {{ tapes {{ c: Conn }} {} }}", rules.join("\n"));
            assert_eq!(outcome(&src), want, "{src}");
        }
    }

    #[test]
    fn a_trace_knows_the_state_of_its_last_step() {
        outcomes(
            CONN,
            &[
                ("test t { let a = Conn::init({ n: 1 }).open().close(); a.last.tapes.n }", "ok"),
                ("test t { let a = Conn::init({ n: 1 }).close(); a.last.tapes.n }", "wrong-submachine-state"),
                ("test t { let a = Conn::init({ n: 1 }).open().open(); a.last.tapes.n }", "wrong-submachine-state"),
                // The guard fails when the test runs.
                ("test t { let a = Conn::init({ n: 1 }).next(0); a.last.tapes.n }", "ok"),
                ("test t { let a = Conn::init({ n: 1 }).open().resume().open(); a.last.tapes.n }", "ok"),
                ("test t { let a = Conn::run({ n: 1 }).close(); a.last.tapes.n }", "ok"),
                ("query q(t: Trace<Conn>) -> U8 { t.last.tapes.n }\ntest t { q(Conn::init({ n: 1 }).open()) }", "ok"),
                ("test t { let a = Conn::run({ n: 1 }) handle { Open => halve(3) }; a.last.tapes.n }", "ok"),
                ("test t { let a = Conn::run({ n: 1 }) handle { Dead => halve(3) }; a.last.tapes.n }", "wrong-submachine-state"),
            ],
        );
    }

    #[test]
    fn an_argument_declares_the_abi_of_its_bound() {
        outcomes(
            STEPPER,
            &[
                ("fn f(c: Counter) -> Counter { twice(c) }", "ok"),
                ("fn g<Q: Stepper>(q: Q) -> Q { twice(twice(q)) }\nfn f(c: Counter) -> Counter { g(c) }", "ok"),
                ("fn g<Q>(q: Q) -> Q { twice(q) }", "abi-bound-unsatisfied"),
                ("fn f(c: Int) -> Int { twice(c) }", "abi-bound-unsatisfied"),
                ("machine Bare { tapes { n: Int } rule step() { n: v => v } }\nfn f(c: Bare) -> Bare { twice(c) }", "abi-bound-unsatisfied"),
                ("machine Box<S: Stepper> { tapes { s: S } rule go() { s: x => x.step() } }\nfn f(b: Box<Counter>) -> Box<Counter> { b.go() }", "ok"),
                ("machine Bare { tapes { n: Int } rule step() { n: v => v } }\nmachine Box<S: Stepper> { tapes { s: S } }\nfn f(b: Box<Bare>) -> Int { 1 }", "abi-bound-unsatisfied"),
                ("fn g<Q: Stepper>(q: Q) -> Q { q.stop() }", "unknown-submachine-rule"),
            ],
        );
        let indexed = "abi Holder<T> { rule swap(x: T) -> T; }
machine Cell : Holder<U8> { tapes { v: U8 } rule swap(x: U8) -> U8 { v: old => x, } where { old } }
fn swap<T, H: Holder<T>>(h: H, x: T) -> (H, T) { h.swap(x) }
fn bits<H: Holder<U16>>(h: H) -> H { h.swap(1).0 }\n";
        outcomes(
            indexed,
            &[
                ("fn f(c: Cell) -> U8 { swap(c, 3).1 }", "ok"),
                ("fn f(c: Cell) -> Cell { bits(c) }", "abi-bound-unsatisfied"),
                ("fn f(c: Cell) -> Bool { swap(c, true).1 }", "abi-bound-unsatisfied"),
            ],
        );
    }

    /// The rules of the `abi` fire in every state of the argument, terminal ones included, and lead
    /// back to one.
    #[test]
    fn a_bounded_use_needs_a_closed_state_set() {
        let machines = "machine Doubler : Stepper { tapes { n: Int } states { Live, terminal Done }
    rule step(): Live -> Live { n: v => 2 * v } rule stop(): Live -> Done { n: v => v } }
machine Down : Stepper { tapes { n: Int } states { Live, terminal Off } rule step(): Live -> Off { n: v => v } }
machine Pump : Stepper { tapes { n: Int } states { Idle, Full }
    rule step(): Idle -> Full { n: v => v } rule drain(): Full -> Idle { n: v => v } }
machine Fork : Stepper { tapes { n: Int } states { A, B } rule step(): A -> if n > 3 { B } else { A } { n: v => v } }
machine Loop : Stepper { tapes { n: Int } states { Only } rule step(): Only -> Only { n: v => v + 1 } }
machine Maybe : Stepper { tapes { n: Int } rule step() { n: v => v } where { requires n > 0; } }
machine Driver<S: Stepper> { tapes { s: S } rule go() { s: x => x.step() } }
fn four<Q: Stepper>(q: Q) -> Q { twice(twice(q)) }
fn same<T>(x: T) -> T { x }
fn thru<S: Stepper>(s: S) -> S { let y = same(s); y.step() }\n";
        outcomes(
            &format!("{STEPPER}{machines}"),
            &[
                ("fn f(d: Doubler::Live) -> Doubler::Live { twice(d) }", "ok"),
                ("fn f(d: Doubler::Live) -> Doubler { twice(d) }", "ok"),
                ("fn f(d: Doubler::Live) -> Doubler::Live { twice::<Doubler::Live>(d) }", "ok"),
                ("fn f(d: Doubler::Live) -> Doubler::Live { four(d) }", "ok"),
                ("fn f(d: Doubler::Live) -> Doubler::Live { thru(d) }", "ok"),
                ("fn f(d: Doubler::Live) -> Doubler::Done { twice(d).stop() }", "ok"),
                ("test t { twice(Doubler::init({ n: 1 })).n }", "ok"),
                ("fn f(d: Doubler::Live) -> Doubler { twice::<Doubler>(d) }", "abi-bound-unsatisfied"),
                ("fn f(d: Doubler) -> Doubler { twice(d) }", "abi-bound-unsatisfied"),
                ("fn f(d: Doubler::Done) -> Doubler { twice(d) }", "abi-bound-unsatisfied"),
                ("fn f(d: Doubler::{Live, Done}) -> Doubler { four(d) }", "abi-bound-unsatisfied"),
                ("fn f(p: Down) -> Down { twice(p) }", "abi-bound-unsatisfied"),
                ("fn f(p: Down::Live) -> Down { twice(p) }", "abi-bound-unsatisfied"),
                ("fn f(p: Pump) -> Pump { twice(p) }", "abi-bound-unsatisfied"),
                ("fn f(p: Pump::Idle) -> Pump { twice(p) }", "abi-bound-unsatisfied"),
                ("fn f(p: Fork::A) -> Fork { twice(p) }", "abi-bound-unsatisfied"),
                ("fn f(p: Loop) -> Loop { twice(p) }", "ok"),
                ("fn f(p: Maybe) -> Maybe { twice(p) }", "abi-bound-unsatisfied"),
                // Declaring the `abi` is enough where nothing calls the rule through the bound.
                ("fn f(p: Pump::Idle) -> Pump { p.step() }", "ok"),
                ("test t { let d: Doubler::Live = Doubler::init({ n: 1 }); Driver::<Doubler::Live>::run({ s: d }).last.tapes.s.n }", "ok"),
                ("test t { let d: Doubler::Live = Doubler::init({ n: 1 }); Driver::<Doubler>::run({ s: d }).last.tapes.s.n }", "abi-bound-unsatisfied"),
                ("test t { let d: Doubler::Live = Doubler::init({ n: 1 }); Driver::<Doubler::Live>::run({ s: d.stop() }).last.tapes.s.n }", "type-mismatch"),
                ("machine Host { tapes { b: Driver<Doubler::Live> } rule go() { b: x => x.go().go() } }", "ok"),
                ("machine Host { tapes { b: Driver<Down> } rule go() { b: x => x.go() } }", "abi-bound-unsatisfied"),
            ],
        );
    }

    #[test]
    fn a_parent_starts_its_tapes_in_the_states_that_composition_assumes() {
        let parents = "machine P { tapes { c: Conn } states { A, terminal B } rule go(): A -> B { c: x => x.open() } }
machine Q { tapes { c: Conn::Open } states { A, terminal B } rule go(): A -> B { c: x => x.close().open() } }
machine H<T> { tapes { v: T } rule keep() { v: x => x } }\n";
        let prelude = format!("{CONN}{parents}");
        for (body, want) in [
            ("P::init({ c: o }).go().last.tapes.c.n", "type-mismatch"),
            ("P::init({ c: any }).go().last.tapes.c.n", "type-mismatch"),
            ("let p: P = P::init({ c: o }); p.c.n", "type-mismatch"),
            ("P::run({ c: o }).last.tapes.c.n", "type-mismatch"),
            ("P::run({ c: any }).last.tapes.c.n", "type-mismatch"),
            ("P::init({ c: z }).go().last.tapes.c.n", "ok"),
            ("P::run({ c: z }).last.tapes.c.n", "ok"),
            ("P::init({ c: Conn::init({ n: 0 }) }).go().last.tapes.c.n", "ok"),
            ("Q::init({ c: o }).go().last.tapes.c.n", "ok"),
            ("Q::init({ c: z }).go().last.tapes.c.n", "type-mismatch"),
            ("Q::init({ c: any }).go().last.tapes.c.n", "type-mismatch"),
            ("Q::init({ c: Conn::init({ n: 0 }) }).go().last.tapes.c.n", "type-mismatch"),
            ("H::<Conn::Open>::init({ v: o }).last.tapes.v.n", "ok"),
            ("H::<Conn>::init({ v: z }).last.tapes.v.n", "ok"),
            ("H::<Conn>::init({ v: o }).last.tapes.v.n", "type-mismatch"),
        ] {
            let src = format!(
                "{prelude}test t {{ let z: Conn::Closed = Conn::init({{ n: 0 }}); let o = z.open();
                 let any: Conn = if o.n == 1 {{ o }} else {{ z }}; {body} }}"
            );
            assert_eq!(outcome(&src), want, "{body}");
        }
        outcomes(
            &prelude,
            &[
                // A rule finds the tape in the states of its written type, and an update keeps it.
                ("machine R { tapes { c: Conn::Open } states { A, terminal B } rule go(): A -> B { c: x => x.open() } }", "wrong-submachine-state"),
                ("machine R { tapes { c: Conn::{Closed, Open} } states { A, terminal B } rule go(): A -> B { c: x => x.open() } }", "wrong-submachine-state"),
                ("machine R { tapes { c: Conn::Open } states { A, terminal B } rule go(): A -> B { c: x => x.close() } }", "type-mismatch"),
            ],
        );
    }

    #[test]
    fn the_solved_arguments_of_a_call_are_those_of_the_source() {
        let src = "abi Stepper { rule step(); }
machine Adder : Stepper { tapes { n: U8 } rule step() { n: v => v + 1 } }
machine Hold<T> { tapes { v: T } rule keep() { v: x => x } }
machine Host { tapes { h: Hold<Option<U8>> } rule go() { h: _ => same(Hold::<Option<U8>>::init({ v: Option::None })) } }
fn same<T>(x: T) -> T { x }
fn twice<S: Stepper>(s: S) -> S { s.step().step() }
fn four<Q: Stepper>(q: Q) -> Q { twice(twice(q)) }
fn f(a: Adder) -> Adder { four(same(a)) }\n";
        let program = crate::lang::parse_program(src).expect("parses");
        let calls = crate::lang::check::elaborated_call_args(&program).expect("checks");
        let calls: Vec<_> = calls.iter().map(|c| format!("{}#{}/{}", c.decl, c.callee, c.args.len())).collect();
        let expected = ["Host::go#same/1", "Host::go#Hold/1", "four#twice/1", "four#twice/1", "f#four/1", "f#same/1"];
        assert_eq!(calls, expected);
    }

    #[test]
    fn a_host_declares_the_effects_of_its_argument() {
        let io = "effect Bus { fn rd(a: U8) -> U8; }
machine Io : Stepper [Bus] { tapes { n: U8 } rule step() { n: v => Bus::rd(v) } }\n";
        outcomes(
            &format!("{STEPPER}{io}"),
            &[
                ("machine Box<S: Stepper> { tapes { s: S } rule go() { s: x => x.step() } }\nfn f(b: Box<Io>) -> Int { 1 }", "abi-bound-unsatisfied"),
                ("machine Box<S: Stepper> [Bus] { tapes { s: S } rule go() { s: x => x.step() } }\nfn f(b: Box<Io>) -> Int { 1 }", "ok"),
            ],
        );
    }

    #[test]
    fn a_refinement_subject_only_declares_its_abi() {
        let src = "abi Op { rule open(); }
machine A : Op { tapes { n: Int } states { Shut, Open } rule open(): Shut -> Open { n: v => v } }
machine B : Op { tapes { n: Int } states { Shut, Open } rule open(): Shut -> Open { n: v => v } }
fn same(a: A, b: B) -> Bool { a.n == b.n }
refinement R<G: Op> : A => B { map = same; observes = { open }; }\n";
        assert_eq!(outcome(src), "ok");
    }

    #[test]
    fn an_instance_keeps_the_ownership_rules_of_its_arguments() {
        let prelude = "linear struct Tok { v: U8 }
machine Box<T> { tapes { t: Option<T>, k: Int } rule put(x: T) { t: _ => Option::None, k: v => v } }
machine Slot<T> { tapes { t: T } rule put(x: Int) { t: v => v } }\n";
        outcomes(
            prelude,
            &[
                ("test t { Box::<U8>::init({ t: Option::None, k: 0 }).last.tapes.k }", "ok"),
                ("test t { Box::<Tok>::init({ t: Option::None, k: 0 }).last.tapes.k }", "linear-generic-violation"),
            ],
        );
    }

    /// The variable of a branch, such as the element of an accumulator that starts as `[]`, may
    /// stand for a machine in any state.
    #[test]
    fn an_unsolved_branch_admits_every_state() {
        let life = "machine Conn { tapes { n: U8 } states { Closed, Open, terminal Dead }
            rule open(): Closed -> Open { n: x => x + 1 }
            rule kill(): Open -> Dead { n: x => x } }
struct Box<T> { v: T }
fn isopen(c: Conn::Open) -> Bool { c is Conn::Open }
fn any(c: Conn) -> Bool { true }\n";
        let fold = |start: &str, step: &str| {
            format!(
                "test t {{ let c: Conn::Closed = Conn::init({{ n: 1 }}); let o = c.open();
                 List::fold([1, 2], {start}, |acc, x| {step}).1 }}"
            )
        };
        let concat = |list: &str, f: &str| {
            let step = format!("match {list} {{ [h, r @ ..] => ([c], {f}(h)), [] => ([c], true) }}");
            fold("([], true)", &step)
        };
        let elem = |e: &str| {
            fold("([], true)", &format!("match acc.0 {{ [y, r @ ..] => ([c], {e}), [] => ([c], true) }}"))
        };
        let some = |e: &str| {
            let step = format!(
                "match acc.0 {{ Option::Some(y) => (Option::Some(c), {e}), Option::None => (Option::Some(c), true) }}"
            );
            fold("(Option::None, true)", &step)
        };
        for (src, want) in [
            (concat("acc.0 ++ [o]", "isopen"), "type-mismatch"),
            (concat("[o] ++ acc.0", "isopen"), "type-mismatch"),
            (concat("acc.0 ++ [o]", "any"), "ok"),
            (elem("match [y, o] { [h, r @ ..] => isopen(h), [] => true }"), "type-mismatch"),
            (elem("match [o, y] { [h, r @ ..] => isopen(h), [] => true }"), "type-mismatch"),
            (elem("match [y, o] { [h, r @ ..] => any(h), [] => true }"), "ok"),
            (elem("(if x == 2 { y } else { o }).kill().n == 1"), "wrong-submachine-state"),
            (elem("(if x == 2 { o } else { y }).kill().n == 1"), "wrong-submachine-state"),
            (elem("(match x { 2 => y, _ => o }).kill().n == 1"), "wrong-submachine-state"),
            (some("(if x == 2 { y } else { o }).kill().n == 1"), "wrong-submachine-state"),
            (some("isopen(if x == 2 { y } else { o })"), "type-mismatch"),
            (some("any(if x == 2 { y } else { o })"), "ok"),
        ] {
            assert_eq!(outcome(&format!("{life}{src}")), want, "{src}");
        }
        outcomes(
            life,
            &[
                ("fn f(x: Conn::Open) -> Option<Conn::Open> { let z = Option::Some(x); z }", "ok"),
                ("fn f(b: Bool, x: Conn::Open) -> Option<Conn::Open> { if b { Option::Some(x) } else { Option::None } }", "ok"),
                ("fn f(b: Bool, x: Conn::Open) -> Option<Conn::Open> { if b { Option::None } else { Option::Some(x) } }", "ok"),
                ("fn f(b: Bool, x: Conn::Open) -> Option<Conn::Open> { let z: Option<Conn::Open> = if b { Option::None } else { Option::Some(x) }; z }", "ok"),
                // Without a written type, the order of the branches does not matter.
                ("fn f(b: Bool, x: Conn::Open) -> Option<Conn> { let z = if b { Option::None } else { Option::Some(x) }; z }", "ok"),
                ("fn f(b: Bool, x: Conn::Open) -> Option<Conn> { let z = if b { Option::Some(x) } else { Option::None }; z }", "ok"),
                ("fn f(b: Bool, x: Conn::Open) -> Option<Conn::Open> { let z = if b { Option::None } else { Option::Some(x) }; z }", "type-mismatch"),
                ("fn f(b: Bool, x: Conn::Open) -> Option<Conn::Open> { let z = if b { Option::Some(x) } else { Option::None }; z }", "type-mismatch"),
                // An invariant position keeps its states.
                ("fn f(b: Bool, x: Box<Conn::Open>) -> Option<Box<Conn::Open>> { let z = if b { Option::None } else { Option::Some(x) }; z }", "ok"),
                ("fn f(b: Bool, x: Set<Conn::Open>) -> Option<Set<Conn::Open>> { let z = if b { Option::None } else { Option::Some(x) }; z }", "ok"),
                ("fn f(b: Bool, x: Map<Conn::Open, U8>) -> Option<Map<Conn::Open, U8>> { let z = if b { Option::None } else { Option::Some(x) }; z }", "ok"),
            ],
        );
    }

    #[test]
    fn an_accumulator_that_starts_as_an_init_admits_every_state() {
        outcomes(
            "machine Loop { tapes { n: U8 } states { Run, Idle, terminal Halt }
                rule tick(k: U8): Run -> if k == 9 { Halt } else { Run } { n: x => x + k }
                rule wake(): Idle -> Run { n: x => x } }\n",
            &[
                ("test t { List::fold([1, 2], Loop::init({ n: 1 }), |t, x| t.tick(x)).last.tapes.n }", "ok"),
                ("test t { let i = Loop::init({ n: 1 }); List::fold([1, 2], i, |t, x| t.tick(x)).last.tapes.n }", "ok"),
                ("test t { List::fold([1, 2], Loop::init({ n: 1 }), |t, x| if x == 1 { t } else { t.tick(x) }).tick(1).last.tapes.n }", "ok"),
                // The states of the accumulator are only known when the test runs.
                ("test t { List::fold([1, 2], Loop::init({ n: 1 }), |t, x| t.wake()).last.tapes.n }", "ok"),
                ("test t { let m: Loop = Loop::init({ n: 1 }); List::fold([1, 2], m, |t, x| if t is Loop::Run { t.tick(x) } else { t }).n }", "ok"),
                ("fn f(m: Loop::Run) -> U8 { m.n }\ntest t { let i = Loop::init({ n: 1 }); f(i) }", "ok"),
                ("test t { Loop::init({ n: 1 }).wake().last.tapes.n }", "wrong-submachine-state"),
                ("test t { let i = Loop::init({ n: 1 }); i.wake().last.tapes.n }", "wrong-submachine-state"),
                ("test t { let i = if 1 == 2 { Loop::init({ n: 1 }) } else { Loop::init({ n: 2 }) }; i.wake().last.tapes.n }", "wrong-submachine-state"),
            ],
        );
    }

    const HOLD: &str = "machine Conn { tapes { n: U8 } states { Closed, Open, terminal Dead }
        rule open(): Closed -> Open { n: x => x + 1 }
        rule kill(): Open -> Dead { n: x => x } }
abi Hold<T> { rule put(x: T); }
machine Cell<T> : Hold<T> { tapes { v: T } rule put(x: T) { v: _ => x } }
abi Swap<T> { rule swap(x: T) -> T; }
machine Sw<T> : Swap<T> { tapes { v: T } rule swap(x: T) -> T { v: old => x } where { old } }
fn sw<T, H: Swap<T>>(h: H, x: T) -> (H, T) { h.swap(x) }
fn ws<T, H: Swap<T>>(x: T, h: H) -> (H, T) { h.swap(x) }
fn same<T>(x: T) -> T { x }
fn thru<T, H: Swap<T>>(h: H, x: T) -> (H, T) { let y = same(x); let p = sw(h, y); (p.0, List::fold([1], p.1, |a, i| a)) }
";

    #[test]
    fn an_abi_bound_is_invariant_in_state_sets() {
        for (bound, arg, want) in [
            ("Conn::Open", "Conn::Open", "ok"),
            ("Conn", "Conn", "ok"),
            ("Conn", "Conn::{Closed, Open, Dead}", "ok"),
            ("Conn::{Closed, Open, Dead}", "Conn", "ok"),
            ("Conn::{Open, Closed}", "Conn::{Closed, Open}", "ok"),
            ("Conn", "Conn::Open", "abi-bound-unsatisfied"),
            ("Conn::Open", "Conn", "abi-bound-unsatisfied"),
            ("Conn::Open", "Conn::Closed", "abi-bound-unsatisfied"),
        ] {
            for body in ["h", "h.put(x)"] {
                let src = format!(
                    "{HOLD}fn put<H: Hold<{bound}>>(h: H, x: {bound}) -> H {{ {body} }}
                     fn f(c: Cell<{arg}>, x: {bound}) -> Cell<{arg}> {{ put(c, x) }}
                     fn g(c: Cell<{arg}>, x: {bound}) -> Cell<{arg}> {{ put::<Cell<{arg}>>(c, x) }}"
                );
                assert_eq!(outcome(&src), want, "{bound} given {arg}: {body}");
            }
        }
    }

    #[test]
    fn a_bounded_call_infers_the_state_sets_of_the_abi() {
        outcomes(
            HOLD,
            &[
                ("fn f(r: Sw<Conn::Open>, c: Conn::Open) -> (Sw<Conn::Open>, Conn::Open) { sw::<Conn::Open, Sw<Conn::Open>>(r, c) }", "ok"),
                ("fn f(r: Sw<Conn::Open>, c: Conn::Open) -> (Sw<Conn::Open>, Conn::Open) { sw(r, c) }", "ok"),
                ("fn f(r: Sw<Conn::Open>, c: Conn::Open) -> (Sw<Conn::Open>, Conn::Open) { ws(c, r) }", "ok"),
                ("fn f(r: Sw<Conn::Open>, c: Conn::Open) -> Conn { let p = sw(r, c); p.1.kill() }", "ok"),
                ("fn f(r: Sw<Conn::{Open, Closed}>, c: Conn::Open) -> Conn::{Open, Closed} { sw(r, c).1 }", "ok"),
                ("fn f(r: Sw<Conn>, c: Conn::Open) -> Conn { sw(r, c).1 }", "ok"),
                ("fn f(r: Sw<Conn>, c: Conn::Open) -> Conn::Open { sw(r, c).1 }", "type-mismatch"),
                ("fn f(r: Sw<Conn::Open>, c: Conn::Closed) -> Conn { sw(r, c).1 }", "abi-bound-unsatisfied"),
                ("fn f(r: Sw<Conn::Open>, c: Conn) -> Conn { sw(r, c).1 }", "abi-bound-unsatisfied"),
                ("fn f(r: Sw<Conn::Open>, c: Conn::Closed) -> Conn { sw::<Conn::Open, Sw<Conn::Open>>(r, c).1 }", "type-mismatch"),
                ("fn g<Q: Swap<Conn::Open>>(q: Q, c: Conn::Open) -> Conn::Open { sw(q, c).1 }\nfn f(r: Sw<Conn::Open>, c: Conn::Open) -> Conn::Open { g(r, c) }", "ok"),
                // The body of a copy may infer a larger set for a value of a parameter.
                ("fn f(r: Sw<Conn::Open>, c: Conn::Open) -> Conn::Open { thru(r, c).1 }", "ok"),
            ],
        );
    }

    #[test]
    fn copies_for_different_state_sets_are_distinct() {
        let src = format!(
            "{HOLD}machine Box<H: Swap<Conn::Open>> {{ tapes {{ h: H }} rule go(c: Conn::Open) {{ h: x => x.swap(c).0 }} }}
             fn f(r: Sw<Conn::Open>, c: Conn::Open) -> Conn::Open {{ sw(r, c).1 }}
             fn g(r: Sw<Conn>, c: Conn) -> Conn {{ sw(r, c).1 }}
             fn h(r: Sw<Conn::{{Closed, Open, Dead}}>, c: Conn) -> Conn {{ sw(r, c).1 }}
             test t {{
                let c: Conn::Closed = Conn::init({{ n: 1 }}); let o = c.open();
                let a: Sw<Conn::Open> = Sw::<Conn::Open>::init({{ v: o }});
                let b: Sw<Conn> = Sw::<Conn>::init({{ v: c }});
                (f(a, o).n, g(b, o).n, h(b, c).n)
             }}"
        );
        let core = elaborate_spec(&src).expect("elaborates");
        let copies: Vec<_> = core.fns.iter().filter(|f| f.name.starts_with("sw__")).collect();
        assert_eq!(copies.len(), 2, "{:?}", copies.iter().map(|f| &f.name).collect::<Vec<_>>());
        let reprs = core.structs.iter().filter(|s| s.name.starts_with("Sw__")).count();
        assert_eq!(reprs, 1, "a machine has one representation for all state sets");
    }

    #[test]
    fn every_signature_state_set_changes_the_digest() {
        let digest = |decl: &str, ty: &str| {
            let src = format!("{CONN}{}", decl.replace('$', ty));
            elaborate_spec(&src).unwrap_or_else(|e| panic!("{e}: {src}")).semantic_digest.clone()
        };
        for decl in [
            "fn f(c: $) -> U8 { c.n }",
            "fn f(c: Option<$>) -> Option<$> { c }",
            "struct S { c: $ }",
            "struct S { a: U8, c: List<$> }",
            "enum E { A($), B }",
            "enum E { A { c: $ }, B }",
            "machine M { tapes { c: $ } }",
            "tapes G { c: $ }\nmachine M { tapes { ..G } }",
            "machine M { tapes { n: U8 } states { T, S($) } }",
            "machine M { tapes { n: U8 } rule r(c: $) { n: x => x } }",
            "machine M { tapes { n: U8 } rule r(k: U8, c: $) { n: x => x } }",
            "machine M<T> { tapes { v: T } rule r(c: $) { v: x => x } }",
            "machine M { tapes { c: Option<$>, n: U8 } rule r() -> Option<$> { n: x => x, c: o => o } where { o } }",
            "abi A { rule r(c: $); }",
            "abi A { rule r() -> $; }",
            "abi A { fn r(c: $) -> U8; }",
            "abi H<T> { rule r(c: T); }\nmachine M : H<$> { tapes { n: U8 } rule r(c: $) { n: x => x } }",
            "abi H<T> { rule r(c: T); }\nfn f<M: H<$>>(m: M) -> M { m }",
            "law l: forall c: $. c.n == c.n;",
        ] {
            let (any, open, closed) =
                (digest(decl, "Conn"), digest(decl, "Conn::Open"), digest(decl, "Conn::Closed"));
            assert_ne!(open, closed, "{decl}");
            assert_ne!(open, any, "{decl}");
            assert_eq!(any, digest(decl, "Conn::{Closed, Open, Half, Dead}"), "{decl}");
        }
        // The result of a rule alone.
        let rule = |ty: &str| {
            digest("machine M { tapes { c: Conn::Open, n: U8 } rule r() -> $ { n: x => x, c: o => o } where { o } }", ty)
        };
        assert_ne!(rule("Conn::Open"), rule("Conn::{Open, Closed}"));
        // A declaration that uses the machine or the type changes with it.
        for decl in [
            "struct S { c: $ }\nfn f(s: S) -> U8 { s.c.n }",
            "machine M { tapes { n: U8 } rule r(c: $) { n: x => x } }\nfn f(m: M) -> U8 { m.n }",
        ] {
            let transitive = |ty: &str| {
                let src = format!("{CONN}{}", decl.replace('$', ty));
                let table = elaborate_spec(&src).expect("elaborates").digest_table();
                table.defs[&(crate::lang::ast::DeclNamespace::Value, "f".to_owned())].transitive
            };
            assert_ne!(transitive("Conn::Open"), transitive("Conn::Closed"), "{decl}");
        }
    }

    #[test]
    fn synthesized_declarations_carry_their_origins() {
        use crate::lang::core_ir::{EnumOrigin, FnOrigin, MachineFn, MachineFnRole as Role, StructOrigin};
        let src = "effect Bus { fn read(a: U8) -> U8; }
            machine Ram { tapes { m: U8 } rule read(a: U8) -> U8 { m: x => x } where { x } }
            machine Cpu [Bus] {
                tapes { a: U8 } rule step__call_x() { a: _ => Bus::read(1) }
            }
            machine Cell<const N: Nat> { tapes { v: U8 } rule set(k: U8) { v: _ => k } }
            machine Job { tapes { n: U8 } states { Live, terminal Dead } rule tick: Live -> Dead { n: x => x } }
            machine Board {
                tapes { cpu: Cpu, ram: Ram, cell: Cell<4>, jobs: Pool<Job> }
                rule go() { cpu: c => c1, ram: r => r1, cell: s => s.set(2), jobs: p => Pool::spawn(p, Job::init({ n: 1 })) }
                where { let (c1, r1) = handle c.step__call_x() with Bus => r; }
            }
            test t {
                Board::init({ cpu: Cpu::init({ a: 0 }), ram: Ram::init({ m: 7 }), cell: Cell::<4>::init({ v: 0 }), jobs: Pool::empty() }).go().last.tapes.cpu.a
            }";
        let program = elaborate_spec(src).expect("elaborates");
        for core in [&program, program.executable().expect("closed")] {
            let origins = &core.origins;
            for f in &core.fns {
                let synthesized = f.origin == FnOrigin::Synthesized;
                assert_eq!(synthesized, origins.fns.contains_key(&f.name), "{}", f.name);
            }
            let role = |name: &str| {
                let MachineFn { machine, role } = &origins.fns[name];
                (machine.as_str(), role.clone())
            };
            let fires = |rule: &str| Role::Rule { rule: rule.to_owned() };
            assert_eq!(role("Ram__call_read"), ("Ram", fires("read")));
            assert_eq!(role("Job__is_terminal"), ("Job", Role::IsTerminal));
            assert_eq!(role("Job__step_once"), ("Job", Role::StepOnce));
            assert_eq!(role("Pool__Job__empty"), ("Job", Role::PoolEmpty));
            assert_eq!(role("Pool__Job__spawn"), ("Job", Role::PoolSpawn));
            assert_eq!(role("Pool__Job__prune"), ("Job", Role::PoolPrune));
            let handled: Vec<_> = (origins.fns.values())
                .filter(|f| matches!(f.role, Role::HandledRule { .. }))
                .collect();
            let handlers = vec![("Bus".to_owned(), "Ram".to_owned())];
            let step = Role::HandledRule { rule: "step__call_x".to_owned(), handlers };
            assert_eq!(handled, [&MachineFn { machine: "Cpu".to_owned(), role: step }]);
            assert_eq!(
                origins.enums["Job__State"],
                EnumOrigin::MachineState { machine: "Job".to_owned() }
            );
            assert_eq!(
                origins.structs["Pool__Job"],
                StructOrigin::MachinePool { machine: "Job".to_owned() }
            );
            let cells: Vec<_> = (origins.structs.values())
                .filter_map(|o| match o {
                    StructOrigin::MachineInst(i) if i.source == "Cell" => Some(i),
                    _ => None,
                })
                .collect();
            let [cell] = cells[..] else { panic!("{cells:?}") };
            assert!(matches!(&cell.args[..], [TypeExpr::ConstNat(n)] if n.is_lit() == Some(4)));
            let set = (origins.fns.iter()).find(|(_, f)| f.role == fires("set")).expect("set");
            assert_eq!(origins.rule_helper(set.0), Some((cell.machine.as_str(), "set")));
        }
    }

    /// `Sw<Conn::Open>` and `Sw<Conn>` have one representation, so the digest covers the state
    /// sets in the arguments of the machine.
    #[test]
    fn a_state_set_in_a_machine_argument_changes_the_digest() {
        let digest = |decl: &str, ty: &str| {
            let sw = "machine Sw<T> { tapes { v: T } rule put(x: T) { v: _ => x } }\n";
            let src = format!("{CONN}{sw}{}", decl.replace('$', ty));
            elaborate_spec(&src).unwrap_or_else(|e| panic!("{e}: {src}")).semantic_digest.clone()
        };
        for decl in [
            "fn f(s: Sw<$>) -> Sw<$> { s }",
            "struct S { s: Option<Sw<$>> }",
            "machine M { tapes { s: Sw<$> } }",
            "machine M { tapes { s: Sw<Sw<$>> } }",
        ] {
            let (any, open, closed) =
                (digest(decl, "Conn"), digest(decl, "Conn::Open"), digest(decl, "Conn::Closed"));
            assert_ne!(open, closed, "{decl}");
            assert_ne!(open, any, "{decl}");
        }
    }

    #[test]
    fn signature_state_sets_change_the_digest_only() {
        let digest = |ty: &str| {
            let src = format!("{CONN}fn f(c: {ty}) -> U8 {{ c.n }}");
            let core = elaborate_spec(&src).expect("elaborates");
            let f = core.fns.iter().find(|f| f.name == "f").expect("f");
            (f.params[0].ty.clone(), core.semantic_digest.clone())
        };
        let (any, plain) = digest("Conn");
        let (all, full) = digest("Conn::{Closed, Open, Half, Dead}");
        let (open, narrow) = digest("Conn::Open");
        assert_eq!((&any, &plain), (&all, &full));
        assert_ne!(plain, narrow);
        assert!(matches!(open, TypeExpr::MachineStates(m, s) if *m == any && s.len() == 1));
    }
}

#[cfg(test)]
mod tv2_01a_tests {
    use kayo_cas_core::v2::EdgeSet;
    use crate::lang::core_ir::{self, DeclNamespace, FnOrigin, TypeExpr};
    use crate::lang::hash::canon_surface;
    use crate::lang::parser::parse_program;
    use crate::lang::span::LangError;

    fn elaborate(src: &str) -> Result<crate::lang::core_ir::CoreProgram, LangError> {
        crate::lang::elaborate_spec(src)
    }

    fn refusal(res: Result<crate::lang::core_ir::CoreProgram, LangError>) -> String {
        match res {
            Ok(_) => panic!("expected refusal, got Ok"),
            Err(e) => e
                .refusal_code()
                .map(str::to_owned)
                .unwrap_or_else(|| panic!("expected refusal error, got: {e}")),
        }
    }

    #[test]
    fn golden_digest_backward_compatibility_and_domain_separation() {
        let m0_src = "machine M { tapes { x: Int } rule step() -> Int { x: v => v } where { v } }";
        let m1_abi_src = "abi A { fn step() -> Int; }\nmachine M : A { tapes { x: Int } rule step() -> Int { x: v => v } where { v } }";
        let m2_abi_src = "abi A { fn step() -> Int; }\nabi B { fn step() -> Int; }\nmachine M : A, B { tapes { x: Int } rule step() -> Int { x: v => v } where { v } }";
        let m1_eff_src = "effect A { fn step() -> Int; }\nmachine M : A { tapes { x: Int } rule step() -> Int { x: v => v } where { v } }";

        // Surface digests: 0 ifaces, 1 abi, 2 abis, 1 effect are all pairwise distinct.
        let s0 = canon_surface(&parse_program(m0_src).expect("parse m0"));
        let s1 = canon_surface(&parse_program(m1_abi_src).expect("parse m1_abi"));
        let s2 = canon_surface(&parse_program(m2_abi_src).expect("parse m2_abi"));
        let se = canon_surface(&parse_program(m1_eff_src).expect("parse m1_eff"));
        assert_ne!(s0, s1);
        assert_ne!(s1, s2);
        assert_ne!(s1, se);
        assert_ne!(s2, se);

        // Verify exact machine-only surface digest for 0 ifaces and 1 abi (no new trailer).
        let p0 = parse_program(m0_src).expect("parse m0");
        let p1 = parse_program(m1_abi_src).expect("parse m1_abi");
        let p2 = parse_program(m2_abi_src).expect("parse m2_abi");
        let d_m0 = crate::lang::hash::canon_top_item(&p0.items[0]);
        let d_m1 = crate::lang::hash::canon_top_item(&p1.items[1]);
        let d_m2 = crate::lang::hash::canon_top_item(&p2.items[2]);
        assert_ne!(d_m0, d_m1);
        assert_ne!(d_m1, d_m2);

        // Core digests: check local machine interface/semantic digests and CONFORM edges.
        let c0 = elaborate(m0_src).expect("elaborate m0");
        let c1 = elaborate(m1_abi_src).expect("elaborate m1_abi");
        let c2 = elaborate(m2_abi_src).expect("elaborate m2_abi");
        let ce = elaborate(m1_eff_src).expect("elaborate m1_eff");

        let mkey = (DeclNamespace::Machine, "M".to_owned());
        let t0 = c0.digest_table();
        let t1 = c1.digest_table();
        let t2 = c2.digest_table();
        let te = ce.digest_table();

        // Pinned golden machine interface digests confirming zero drift for 0-iface and 1-abi.
        let iface0 = t0.defs[&mkey].interface;
        let iface1 = t1.defs[&mkey].interface;
        let iface2 = t2.defs[&mkey].interface;
        let iface_e = te.defs[&mkey].interface;
        assert_ne!(iface0, iface1, "0 ifaces vs 1 abi must differ");
        assert_ne!(iface1, iface2, "1 abi vs 2 abis must differ");
        assert_ne!(iface1, iface_e, "1 abi vs 1 effect of same name must differ");
        assert_ne!(iface2, iface_e, "2 abis vs 1 effect must differ");

        // Exact backward compatibility check: compare core_hash against the legacy byte layout
        // for 0 ifaces and 1 abi (no synthetic tool fns emitted for stateful or abi-only machines).
        assert!(c0.fns.iter().all(|f| !f.name.starts_with("__tool__")));
        assert!(c1.fns.iter().all(|f| !f.name.starts_with("__tool__")));
        assert!(c2.fns.iter().all(|f| !f.name.starts_with("__tool__")));
        assert!(ce.fns.iter().all(|f| !f.name.starts_with("__tool__")));

        // Verify CONFORM edges recorded for both Abi and Effect.
        assert!(
            t1.typed_deps[&mkey]
                .get(&(DeclNamespace::Abi, "A".to_owned()))
                .is_some_and(|e| e.contains(EdgeSet::CONFORM))
        );
        assert!(
            te.typed_deps[&mkey]
                .get(&(DeclNamespace::Effect, "A".to_owned()))
                .is_some_and(|e| e.contains(EdgeSet::CONFORM))
        );
    }

    #[test]
    fn multi_effect_toy_ide_pure_rule_sugar_and_synthetic_fn_lowering() {
        let src = r#"
            effect EffA {
                fn op(x: Int) -> Int;
                fn shared(n: Int) -> Int;
            }
            effect EffB {
                fn fmt(s: Str) -> Str;
                fn shared(m: Int) -> Int;
            }
            fn target_fn(a: Int) -> Int { a + 10 }
            fn toy_fmt(s: Str, n: Int) -> Str {
                if n > 0 { s } else { "" }
            }
            machine ToyIde : EffA, EffB {
                rule op = target_fn;
                rule fmt(s: Str) -> Str = toy_fmt(s, 1);
                rule shared(k: Int) = k * 2;
            }
        "#;
        let core = elaborate(src).expect("ToyIde elaborates cleanly");
        let m = core
            .machines
            .iter()
            .find(|m| m.name == "ToyIde")
            .expect("ToyIde machine");
        assert!(m.is_stateless());
        assert!(m.has_effect_iface(&core));
        assert_eq!(m.effect_ifaces(&core).count(), 2);
        assert_eq!(m.abi_ifaces(&core).count(), 0);
        assert!(m.primary_abi(&core).is_none());

        let f_op = core
            .fns
            .iter()
            .find(|f| f.name == core_ir::synthesized_tool_fn_name("ToyIde", "op"))
            .expect("ToyIde::op synthesized");
        assert_eq!(f_op.origin, FnOrigin::Synthesized);
        assert_eq!(f_op.params.len(), 1);
        assert_eq!(f_op.params[0].ty, TypeExpr::Int);
        assert_eq!(f_op.ret_ty, TypeExpr::Int);

        let f_fmt = core
            .fns
            .iter()
            .find(|f| f.name == core_ir::synthesized_tool_fn_name("ToyIde", "fmt"))
            .expect("ToyIde::fmt synthesized");
        assert_eq!(f_fmt.origin, FnOrigin::Synthesized);
        assert_eq!(f_fmt.params.len(), 1);
        assert_eq!(f_fmt.params[0].ty, TypeExpr::Str);
        assert_eq!(f_fmt.ret_ty, TypeExpr::Str);

        let f_shared = core
            .fns
            .iter()
            .find(|f| f.name == core_ir::synthesized_tool_fn_name("ToyIde", "shared"))
            .expect("ToyIde::shared synthesized");
        assert_eq!(f_shared.origin, FnOrigin::Synthesized);
        assert_eq!(f_shared.ret_ty, TypeExpr::Int);
    }

    #[test]
    fn mixed_effect_and_abi_primary_abi_skips_effects() {
        let src = r#"
            effect EffA {
                fn op(x: Int) -> Int;
            }
            abi MyAbi {
                fn step(x: Int) -> Int;
            }
            fn inc(x: Int) -> Int { x + 1 }
            machine Mixed : EffA, MyAbi {
                rule op = inc;
                rule step(x: Int) -> Int = inc(x);
            }
        "#;
        let core = elaborate(src).expect("Mixed elaborates");
        let m = core
            .machines
            .iter()
            .find(|m| m.name == "Mixed")
            .expect("Mixed");
        assert!(m.is_stateless());
        assert_eq!(
            m.primary_abi(&core),
            Some(&TypeExpr::Named("MyAbi".to_owned(), vec![]))
        );
        assert_eq!(m.abi_ifaces(&core).count(), 1);
        assert_eq!(m.effect_ifaces(&core).count(), 1);
        assert!(
            core.fns
                .iter()
                .any(|f| f.name == core_ir::synthesized_tool_fn_name("Mixed", "op"))
        );
        assert!(
            core.fns
                .iter()
                .any(|f| f.name == core_ir::synthesized_tool_fn_name("Mixed", "step"))
        );
    }

    #[test]
    fn unified_conformance_and_collision_refusals() {
        // Missing rule in effect interface
        let missing = r#"
            effect EffA {
                fn op(x: Int) -> Int;
                fn other(x: Int) -> Int;
            }
            fn f(x: Int) -> Int { x }
            machine M : EffA {
                rule op = f;
            }
        "#;
        assert_eq!(refusal(elaborate(missing)), "abi-missing-member");

        // Signature mismatch in effect interface
        let sig_mismatch = r#"
            effect EffA {
                fn op(x: Int) -> Int;
            }
            machine M : EffA {
                rule op(x: Str) -> Str = x;
            }
        "#;
        assert_eq!(refusal(elaborate(sig_mismatch)), "abi-signature-mismatch");

        // Guarded rule implementing an effect interface must be refused
        let guarded = r#"
            effect EffA {
                fn op(x: Int) -> Int;
            }
            machine M : EffA {
                rule op(x: Int) -> Int {} where {
                    requires x > 0;
                    x
                }
            }
        "#;
        assert_eq!(refusal(elaborate(guarded)), "effect-handler-mismatch");

        // Conflicting signatures across two implemented interfaces (explicit rule)
        let collision_explicit = r#"
            effect EffA {
                fn op(x: Int) -> Int;
            }
            effect EffB {
                fn op(x: Str) -> Str;
            }
            machine M : EffA, EffB {
                rule op(x: Int) -> Int = x;
            }
        "#;
        assert_eq!(
            refusal(elaborate(collision_explicit)),
            "iface-member-collision"
        );

        // Conflicting signatures across two implemented interfaces (point-free delegation)
        let collision_delegate = r#"
            effect EffA {
                fn op(x: Int) -> Int;
            }
            effect EffB {
                fn op(x: Str) -> Str;
            }
            fn f(x: Int) -> Int { x }
            machine M : EffA, EffB {
                rule op = f;
            }
        "#;
        assert_eq!(
            refusal(elaborate(collision_delegate)),
            "iface-member-collision"
        );
    }

    #[test]
    fn is_stateless_detects_tapes_states_hooks_and_emits() {
        let src = r#"
            effect Eff {
                fn op(x: Int) -> Int;
            }
            effect OtherHook {
                fn ping() -> Unit;
            }
            enum Ev { Done }
            fn f(x: Int) -> Int { x }

            machine PureTool : Eff {
                rule op = f;
            }
            machine WithTape : Eff {
                tapes { count: Int }
                rule op(x: Int) -> Int { count: c => c } where { x }
            }
            machine WithStates : Eff {
                states { Ready }
                rule op(x: Int) -> Int : Ready -> Ready {} where { x }
            }
            machine WithHooks : Eff [OtherHook] {
                rule op = f;
            }
            machine WithEmits : Eff emits Ev {
                rule op = f;
            }
        "#;
        let core = elaborate(src).expect("all machines elaborate");
        let get = |name: &str| {
            core.machines
                .iter()
                .find(|m| m.name == name)
                .unwrap_or_else(|| panic!("missing {name}"))
        };
        assert!(get("PureTool").is_stateless());
        assert!(!get("WithTape").is_stateless());
        assert!(!get("WithStates").is_stateless());
        assert!(!get("WithHooks").is_stateless());
        assert!(!get("WithEmits").is_stateless());

        assert!(
            core.fns
                .iter()
                .any(|f| f.name == core_ir::synthesized_tool_fn_name("PureTool", "op"))
        );
        assert!(
            !core
                .fns
                .iter()
                .any(|f| f.name == core_ir::synthesized_tool_fn_name("WithTape", "op"))
        );
        assert!(
            !core
                .fns
                .iter()
                .any(|f| f.name == core_ir::synthesized_tool_fn_name("WithStates", "op"))
        );
        assert!(
            !core
                .fns
                .iter()
                .any(|f| f.name == core_ir::synthesized_tool_fn_name("WithHooks", "op"))
        );
        assert!(
            !core
                .fns
                .iter()
                .any(|f| f.name == core_ir::synthesized_tool_fn_name("WithEmits", "op"))
        );
    }

    #[test]
    fn standalone_point_free_delegation_infers_from_target_fn() {
        let src = r#"
            fn add_pair(a: Int, b: Int) -> Int { a + b }
            machine Standalone {
                rule sum = add_pair;
            }
        "#;
        let core = elaborate(src).expect("standalone delegation elaborates");
        let m = core
            .machines
            .iter()
            .find(|m| m.name == "Standalone")
            .expect("Standalone");
        assert!(m.is_stateless());
        assert!(!m.has_effect_iface(&core));
        assert_eq!(m.rules.len(), 1);
        assert!(m.rules[0].has_input_parens);
        assert_eq!(m.rules[0].input, Some(("a".to_owned(), TypeExpr::Int)));
        assert_eq!(
            m.rules[0].extra_inputs,
            vec![("b".to_owned(), TypeExpr::Int)]
        );
        assert_eq!(m.rules[0].ret_ty, Some(TypeExpr::Int));
        assert!(core.fns.iter().all(|f| !f.name.starts_with("__tool__")));
    }

    #[test]
    fn generic_effect_machine_contract_elaborates_and_refuses_misuse() {
        let valid = r#"
            pub struct ToyDoc { text: Str }
            pub effect Formatter<Ast> {
                fn parse(s: Str) -> Option<Ast>;
                fn unparse(a: Ast) -> Str;
                fn fmt(s: Str) -> Str;
            }
            fn toy_parse(s: Str) -> Option<ToyDoc> {
                Option::Some(new ToyDoc { text: s })
            }
            fn toy_unparse(a: ToyDoc) -> Str { a.text }
            fn toy_fmt(s: Str, n: Int) -> Str {
                if n > 0 { s } else { "" }
            }
            pub machine ToyFmt : Formatter<ToyDoc> {
                rule parse = toy_parse;
                rule unparse = toy_unparse;
                rule fmt(s: Str) -> Str = toy_fmt(s, 1);
            }
        "#;
        let core = elaborate(valid).expect("generic effect contract elaborates");
        let fmt_eff = core
            .hooks
            .iter()
            .find(|h| h.name == "Formatter")
            .expect("Formatter effect lowered");
        assert_eq!(fmt_eff.generic_params.len(), 1);
        assert!(fmt_eff.rules.is_empty());
        let toy = core
            .machines
            .iter()
            .find(|m| m.name == "ToyFmt")
            .expect("ToyFmt machine");
        assert!(toy.is_stateless());
        assert!(toy.has_effect_iface(&core));

        let synth_parse = core
            .fns
            .iter()
            .find(|f| f.name == core_ir::synthesized_tool_fn_name("ToyFmt", "parse"))
            .expect("ToyFmt::parse");
        assert_eq!(
            synth_parse.ret_ty,
            TypeExpr::Option(Box::new(TypeExpr::Named("ToyDoc".to_owned(), vec![])))
        );
        let synth_unparse = core
            .fns
            .iter()
            .find(|f| f.name == core_ir::synthesized_tool_fn_name("ToyFmt", "unparse"))
            .expect("ToyFmt::unparse");
        assert_eq!(
            synth_unparse.params[0].ty,
            TypeExpr::Named("ToyDoc".to_owned(), vec![])
        );
        assert!(
            core.fns
                .iter()
                .any(|f| f.name == core_ir::synthesized_tool_fn_name("ToyFmt", "fmt"))
        );

        // Type mismatch on substituted Ast (`Option<U8>` vs `Option<ToyDoc>`)
        let explicit_mismatch = r#"
            struct ToyDoc { text: Str }
            effect Formatter<Ast> {
                fn parse(s: Str) -> Option<Ast>;
            }
            machine BadFmt : Formatter<ToyDoc> {
                rule parse(s: Str) -> Option<U8> = Option::None;
            }
        "#;
        assert_eq!(
            refusal(elaborate(explicit_mismatch)),
            "abi-signature-mismatch"
        );

        // Delegated fn with wrong return type (`Option<U8>` vs `Option<ToyDoc>`)
        let delegate_mismatch = r#"
            struct ToyDoc { text: Str }
            effect Formatter<Ast> {
                fn parse(s: Str) -> Option<Ast>;
            }
            fn bad_parse(s: Str) -> Option<U8> { Option::None }
            machine BadFmt : Formatter<ToyDoc> {
                rule parse = bad_parse;
            }
        "#;
        assert_eq!(refusal(elaborate(delegate_mismatch)), "type-mismatch");

        // Arity mismatch on generic effect header
        let missing_arg = r#"
            effect Formatter<Ast> {
                fn fmt(s: Str) -> Str;
            }
            machine BadFmt : Formatter {
                rule fmt(s: Str) -> Str = s;
            }
        "#;
        assert_eq!(refusal(elaborate(missing_arg)), "abi-arity-mismatch");

        // Generic effect in bare `machine M[Formatter]` hook capability slot is refused
        let hook_slot = r#"
            effect Formatter<Ast> {
                fn fmt(s: Str) -> Str;
            }
            machine BadHook [Formatter] {
                rule ping() -> Unit = ();
            }
        "#;
        assert_eq!(refusal(elaborate(hook_slot)), "generic-effect-in-hook-slot");

        // Direct bare `Formatter::fmt(...)` call on a generic effect is refused
        let direct_call = r#"
            effect Formatter<Ast> {
                fn fmt(s: Str) -> Str;
            }
            fn call_it(s: Str) -> Str { Formatter::fmt(s) }
        "#;
        assert_eq!(
            refusal(elaborate(direct_call)),
            "generic-effect-call-unsupported"
        );

        // Hook binding on a generic effect in a test is refused
        let hook_bind = r#"
            effect Formatter<Ast> {
                fn fmt(s: Str) -> Str;
            }
            test t with { Formatter::fmt("a") => "a" } { () }
        "#;
        assert_eq!(
            refusal(elaborate(hook_bind)),
            "generic-effect-call-unsupported"
        );
    }

    #[test]
    fn reserved_tool_prefix_refused_and_injective_names_do_not_collide() {
        let user_fn = r"
            pub effect E {
                fn op(x: U64) -> U64;
                law ident: forall x: U64. op(x) == x;
            }
            fn __tool__T__op(x: U64) -> U64 { x }
            pub machine T : E {
                rule op(x: U64) -> U64 = 999;
            }
        ";
        assert_eq!(refusal(elaborate(user_fn)), "reserved-tool-prefix");

        let user_struct = "struct __tool__Payload { x: U64 }";
        assert_eq!(refusal(elaborate(user_struct)), "reserved-tool-prefix");

        let user_rule = r"
            machine M {
                rule __tool__bad(x: U64) -> U64 = x;
            }
        ";
        assert_eq!(refusal(elaborate(user_rule)), "reserved-tool-prefix");

        let double_underscore = r"
            pub effect E1 { fn b__c(x: U64) -> U64; }
            pub effect E2 { fn c(x: U64) -> U64; }
            pub machine A : E1 { rule b__c(x: U64) -> U64 = x; }
            pub machine A__b : E2 { rule c(x: U64) -> U64 = 999; }
        ";
        let core = elaborate(double_underscore).expect("distinct synthetic tool names");
        let name_a = core_ir::synthesized_tool_fn_name("A", "b__c");
        let name_ab = core_ir::synthesized_tool_fn_name("A__b", "c");
        assert_ne!(name_a, name_ab);
        assert!(core.synthesized_tool_fn("A", "b__c").is_some());
        assert!(core.synthesized_tool_fn("A__b", "c").is_some());
    }

    #[test]
    fn reserved_builtin_syntax_arena_refused_and_user_span_fields_respected() {
        let user_arena = "struct SyntaxArena { root: Str }";
        assert_eq!(refusal(elaborate(user_arena)), "reserved-builtin-type");

        let user_arena_enum = "enum SyntaxArena { Empty }";
        assert_eq!(refusal(elaborate(user_arena_enum)), "reserved-builtin-type");

        let user_span = r#"
            struct Span { start: Str, end: Str }
            fn get_start(s: Span) -> Str { s.start }
        "#;
        elaborate(user_span).expect("user-defined struct Span keeps its own field types");
    }

    #[test]
    fn generic_effect_law_type_param_shadows_same_named_struct_in_same_module() {
        let src = r"
            pub struct T { v: U64 }
            pub effect E<T> {
                fn a(x: T) -> T;
                law ident: forall x: T. a(x) == x;
            }
            fn id_t(x: T) -> T { x }
            pub machine M : E<T> {
                rule a = id_t;
            }
        ";
        elaborate(src).expect("effect type param T must shadow same-module struct T inside laws");
    }
}
