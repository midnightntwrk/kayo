#![forbid(unsafe_code)]
//! Canonical tool handler contracts, effect contract/law digests, and handler extraction.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;

use serde::{Deserialize, Serialize};

use crate::lang::ast::{AdmittedStates, ConstNatExpr, DeclModules, DeclNamespace, Program};
use crate::lang::core_hash::{CoreDigestTable, QualKey};
use crate::lang::core_ir::{
    CoreGenericParam, CoreProgram, EnumDecl, FnOrigin, HookDecl, HookFnSig, IfaceKind, Linearity,
    StructDecl, TypeExpr, VariantKind,
};
pub use crate::lang::core_ir::synthesized_tool_fn_name;
use crate::lang::hash::CanonSink;

const DOMAIN_TOOL_EFFECT_CONTRACT: &[u8] = b"kayo-dsl:v1:tool-effect-contract\0";
const CONTRACT_DIGEST_VERSION: u32 = 3;
const LOCAL_PACKAGE_NAME: &str = "<local>";
const LOCAL_PACKAGE_VERSION: &str = "0.0.0";

/// Canonical identity and dual digests of an `effect` implemented by a tool handler.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EffectContractId {
    /// Owning package name (or `"<local>"` for manifest-less scripts).
    pub package: String,
    /// Owning package version (or `"0.0.0"` for manifest-less scripts).
    pub version: String,
    /// Effect declaration name (source spelling).
    pub effect: String,
    /// Canonical BLAKE3 hex digest over the effect's name, generic arity, ordered
    /// `(fn_name, param_types, ret_ty)` signatures, and transitive structural layout closure of
    /// every referenced user-defined `struct`/`enum` (laws excluded for wire/ABI compatibility).
    pub contract_digest: String,
    /// Full transitive BLAKE3 hex digest from `DefDigest.transitive` (includes effect laws and
    /// all transitive law helpers).
    pub law_digest: String,
}

/// Callable rule exported by a tool handler machine.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolRuleInfo {
    /// Rule name.
    pub name: String,
    /// Synthesized `__tool__<Handler>__<rule>` function name when the handler is stateless and
    /// the function exists in `core.fns`.
    pub synthetic_fn: Option<String>,
    /// Ordered `(param_name, formatted_type)` parameter descriptors.
    pub params: Vec<(String, String)>,
    /// Formatted return type (`"Unit"` when omitted).
    pub ret_ty: String,
}

/// Discovered `pub` effect-implementing machine exported by a `[tools]` entry module.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolHandlerInfo {
    /// Tool entry key declared under `[tools]` in `kayo.toml` (or caller-supplied label).
    pub tool: String,
    /// Canonical machine name in `core.machines`.
    pub handler: String,
    /// Whether the machine has no tapes, typestates, hooks, or emitted events.
    pub stateless: bool,
    /// Effects (`IfaceKind::Effect`) implemented by this handler, in declaration order.
    pub effects: Vec<EffectContractId>,
    /// Callable rules exposed by this handler, in declaration order.
    pub rules: Vec<ToolRuleInfo>,
}

/// Computes the canonical BLAKE3 hex `contract_digest` for an `effect` declaration over its
/// source name, generic arity, ordered `(fn_name, param_types, ret_ty)` signatures, and the
/// transitive structural layout closure of every user-defined `struct`/`enum` referenced by those
/// signatures.
#[must_use]
pub fn compute_effect_contract_digest(hook: &HookDecl, core: &CoreProgram) -> String {
    let decl_modules = &core.decl_modules;
    let mut sink = CanonSink::with_version(DOMAIN_TOOL_EFFECT_CONTRACT, CONTRACT_DIGEST_VERSION);
    let source_name = decl_modules.source_name(&hook.name);
    sink.write_str(source_name.as_ref());
    sink.write_usize(hook.generic_params.len());
    let ty_params = build_generic_param_index(&hook.generic_params);

    let (reached, closure_index) = collect_contract_type_closure(hook, core, &ty_params);

    sink.write_usize(hook.fns.len());
    for sig in &hook.fns {
        encode_contract_fn_sig(&mut sink, sig, &ty_params, decl_modules, &closure_index);
    }
    encode_contract_type_closure(&mut sink, core, &reached, &closure_index);
    sink.finish().to_string()
}

/// Builds an [`EffectContractId`] for `hook` using `core` and its `digests` table.
#[must_use]
pub fn effect_contract_id(
    hook: &HookDecl,
    core: &CoreProgram,
    digests: &CoreDigestTable,
) -> EffectContractId {
    let (package, version) = resolve_effect_package(&hook.name, &core.decl_modules);
    let effect = core.decl_modules.source_name(&hook.name).into_owned();
    let contract_digest = compute_effect_contract_digest(hook, core);
    let law_digest = digests
        .get(&(DeclNamespace::Effect, hook.name.clone()))
        .map_or_else(|| contract_digest.clone(), |d| d.transitive.to_string());
    EffectContractId {
        package,
        version,
        effect,
        contract_digest,
        law_digest,
    }
}

/// Extracts every `pub` effect-implementing `machine` exported by the root entry module of
/// `program` (including `pub import` re-exports) and its sealed [`CoreProgram`].
///
/// Excludes non-`pub` machines, `pub` machines from imported modules that are not re-exported by
/// the entry module, plain functions/structs, and machines that implement no `effect`.
#[must_use]
pub fn extract_tool_handlers(
    tool_name: &str,
    program: &Program,
    core: &CoreProgram,
) -> Vec<ToolHandlerInfo> {
    let entry_exports = program.entry_exports();
    let owned_digests;
    let digests = if let Some(cached) = core.digest_table_cached() {
        cached
    } else {
        owned_digests = core.digest_table();
        &owned_digests
    };
    let synth_fns: BTreeSet<&str> = core
        .fns
        .iter()
        .filter(|f| f.origin == FnOrigin::Synthesized)
        .map(|f| f.name.as_str())
        .collect();
    let hooks_by_name: BTreeMap<&str, &HookDecl> = core
        .hooks
        .iter()
        .filter(|h| h.kind == IfaceKind::Effect)
        .map(|h| (h.name.as_str(), h))
        .collect();

    let mut out = Vec::new();
    for m in &core.machines {
        if !entry_exports.contains(&(DeclNamespace::Machine, m.name.clone())) {
            continue;
        }
        if !m.has_effect_iface(core) {
            continue;
        }
        let mut effects = Vec::new();
        for iface_ty in m.effect_ifaces(core) {
            if let TypeExpr::Named(eff_name, _) = iface_ty
                && let Some(hook) = hooks_by_name.get(eff_name.as_str())
            {
                effects.push(effect_contract_id(hook, core, digests));
            }
        }
        if effects.is_empty() {
            continue;
        }
        let stateless = m.is_stateless();
        let mut rules = Vec::new();
        for r in &m.rules {
            if r.else_of.is_some() || r.is_autonomous() {
                continue;
            }
            let synthetic_fn = if stateless {
                let candidate = synthesized_tool_fn_name(&m.name, &r.name);
                synth_fns.contains(candidate.as_str()).then_some(candidate)
            } else {
                None
            };
            let params: Vec<(String, String)> = r
                .input
                .iter()
                .chain(&r.extra_inputs)
                .map(|(pname, ty)| (pname.clone(), format_type_expr(ty, &core.decl_modules)))
                .collect();
            let ret_ty = format_type_expr(
                r.ret_ty.as_ref().unwrap_or(&TypeExpr::Unit),
                &core.decl_modules,
            );
            rules.push(ToolRuleInfo {
                name: r.name.clone(),
                synthetic_fn,
                params,
                ret_ty,
            });
        }
        out.push(ToolHandlerInfo {
            tool: tool_name.to_owned(),
            handler: m.name.clone(),
            stateless,
            effects,
            rules,
        });
    }
    out
}

/// Formats a [`TypeExpr`] using source spellings from `decl_modules`.
#[must_use]
#[deny(clippy::wildcard_enum_match_arm)]
pub fn format_type_expr(ty: &TypeExpr, decl_modules: &DeclModules) -> String {
    match ty {
        TypeExpr::Unit => "Unit".to_owned(),
        TypeExpr::Bool => "Bool".to_owned(),
        TypeExpr::U8 => "U8".to_owned(),
        TypeExpr::U16 => "U16".to_owned(),
        TypeExpr::U32 => "U32".to_owned(),
        TypeExpr::U64 => "U64".to_owned(),
        TypeExpr::I64 => "I64".to_owned(),
        TypeExpr::U256 => "U256".to_owned(),
        TypeExpr::F32 => "F32".to_owned(),
        TypeExpr::F64 => "F64".to_owned(),
        TypeExpr::Int => "Int".to_owned(),
        TypeExpr::Str => "Str".to_owned(),
        TypeExpr::Bytes => "Bytes".to_owned(),
        TypeExpr::Option(inner) => format!("Option<{}>", format_type_expr(inner, decl_modules)),
        TypeExpr::Result(ok, err) => format!(
            "Result<{}, {}>",
            format_type_expr(ok, decl_modules),
            format_type_expr(err, decl_modules)
        ),
        TypeExpr::List(inner) => format!("List<{}>", format_type_expr(inner, decl_modules)),
        TypeExpr::Trace(inner) => format!("Trace<{}>", format_type_expr(inner, decl_modules)),
        TypeExpr::Map(k, v) => format!(
            "Map<{}, {}>",
            format_type_expr(k, decl_modules),
            format_type_expr(v, decl_modules)
        ),
        TypeExpr::Set(inner) => format!("Set<{}>", format_type_expr(inner, decl_modules)),
        TypeExpr::Pool(inner) => format!("Pool<{}>", format_type_expr(inner, decl_modules)),
        TypeExpr::Tuple(_, _, _) => {
            let mut parts = Vec::new();
            let mut cur = ty;
            while let TypeExpr::Tuple(a, b, is_tail) = cur {
                parts.push(format_type_expr(a, decl_modules));
                if *is_tail {
                    cur = b;
                } else {
                    parts.push(format_type_expr(b, decl_modules));
                    break;
                }
            }
            format!("({})", parts.join(", "))
        }
        TypeExpr::Named(name, args) => {
            let spelled = decl_modules.source_name(name);
            if args.is_empty() {
                spelled.into_owned()
            } else {
                let rendered: Vec<String> = args
                    .iter()
                    .map(|a| format_type_expr(a, decl_modules))
                    .collect();
                format!("{spelled}<{}>", rendered.join(", "))
            }
        }
        TypeExpr::ConstNat(expr) => format_const_nat(expr, decl_modules),
        TypeExpr::MachineStates(machine, states) => {
            let base = format_type_expr(machine, decl_modules);
            let mut own = states.iter();
            match (own.next(), own.next()) {
                (None, _) => base,
                (Some(only), None) => format!("{base}::{only}"),
                (Some(_), Some(_)) => {
                    let list: Vec<&str> = states.iter().map(String::as_str).collect();
                    format!("{base}::{{{}}}", list.join(", "))
                }
            }
        }
    }
}

fn format_const_nat(expr: &ConstNatExpr, decl_modules: &DeclModules) -> String {
    let mut out = String::new();
    for (name, coeff) in expr.terms() {
        let spelled = decl_modules.source_name(name);
        if !out.is_empty() {
            if *coeff >= 0 {
                out.push_str(" + ");
            } else {
                out.push_str(" - ");
            }
        } else if *coeff < 0 {
            out.push('-');
        }
        let mag = coeff.unsigned_abs();
        if mag == 1 {
            out.push_str(spelled.as_ref());
        } else {
            let _ = write!(out, "{mag} * {spelled}");
        }
    }
    let c = expr.constant();
    if out.is_empty() {
        return c.to_string();
    }
    if c > 0 {
        let _ = write!(out, " + {c}");
    } else if c < 0 {
        let _ = write!(out, " - {}", c.unsigned_abs());
    }
    out
}

fn resolve_effect_package(effect_name: &str, decl_modules: &DeclModules) -> (String, String) {
    let loader_pkg = decl_modules
        .get(DeclNamespace::Effect, effect_name)
        .map_or(QualKey::ROOT_PKG, |mod_id| QualKey::split_module_id(mod_id).0);
    if let Some(pkg) = decl_modules.package(loader_pkg) {
        (pkg.name.clone(), pkg.version.clone())
    } else {
        (
            LOCAL_PACKAGE_NAME.to_owned(),
            LOCAL_PACKAGE_VERSION.to_owned(),
        )
    }
}

fn build_generic_param_index(params: &[CoreGenericParam]) -> BTreeMap<String, u32> {
    params
        .iter()
        .enumerate()
        .map(|(idx, p)| {
            let pos = u32::try_from(idx).unwrap_or(u32::MAX);
            (p.name().to_owned(), pos)
        })
        .collect()
}

fn encode_contract_fn_sig(
    sink: &mut CanonSink,
    sig: &HookFnSig,
    ty_params: &BTreeMap<String, u32>,
    decl_modules: &DeclModules,
    closure_index: &BTreeMap<String, u32>,
) {
    sink.write_str(&sig.name);
    sink.write_usize(sig.params.len());
    for p in &sig.params {
        encode_contract_type_expr(sink, &p.ty, ty_params, decl_modules, closure_index);
    }
    encode_contract_type_expr(sink, &sig.ret_ty, ty_params, decl_modules, closure_index);
}

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_contract_type_expr(
    sink: &mut CanonSink,
    ty: &TypeExpr,
    ty_params: &BTreeMap<String, u32>,
    decl_modules: &DeclModules,
    closure_index: &BTreeMap<String, u32>,
) {
    match ty {
        TypeExpr::Unit => sink.write_tag(1),
        TypeExpr::Bool => sink.write_tag(2),
        TypeExpr::U8 => sink.write_tag(3),
        TypeExpr::U16 => sink.write_tag(4),
        TypeExpr::U32 => sink.write_tag(5),
        TypeExpr::U64 => sink.write_tag(6),
        TypeExpr::I64 => sink.write_tag(7),
        TypeExpr::U256 => sink.write_tag(8),
        TypeExpr::Int => sink.write_tag(9),
        TypeExpr::Str => sink.write_tag(10),
        TypeExpr::Bytes => sink.write_tag(11),
        TypeExpr::Option(inner) => {
            sink.write_tag(12);
            encode_contract_type_expr(sink, inner, ty_params, decl_modules, closure_index);
        }
        TypeExpr::Result(ok, err) => {
            sink.write_tag(13);
            encode_contract_type_expr(sink, ok, ty_params, decl_modules, closure_index);
            encode_contract_type_expr(sink, err, ty_params, decl_modules, closure_index);
        }
        TypeExpr::List(inner) => {
            sink.write_tag(14);
            encode_contract_type_expr(sink, inner, ty_params, decl_modules, closure_index);
        }
        TypeExpr::Trace(inner) => {
            sink.write_tag(15);
            encode_contract_type_expr(sink, inner, ty_params, decl_modules, closure_index);
        }
        TypeExpr::Map(k, v) => {
            sink.write_tag(16);
            encode_contract_type_expr(sink, k, ty_params, decl_modules, closure_index);
            encode_contract_type_expr(sink, v, ty_params, decl_modules, closure_index);
        }
        TypeExpr::Set(inner) => {
            sink.write_tag(17);
            encode_contract_type_expr(sink, inner, ty_params, decl_modules, closure_index);
        }
        TypeExpr::Pool(inner) => {
            sink.write_tag(18);
            encode_contract_type_expr(sink, inner, ty_params, decl_modules, closure_index);
        }
        TypeExpr::Tuple(a, b, is_tail) => {
            sink.write_tag(19);
            encode_contract_type_expr(sink, a, ty_params, decl_modules, closure_index);
            encode_contract_type_expr(sink, b, ty_params, decl_modules, closure_index);
            sink.write_bool(*is_tail);
        }
        TypeExpr::Named(name, args) => {
            if args.is_empty()
                && let Some(&param_idx) = ty_params.get(name)
            {
                sink.write_tag(20);
                sink.write_u32(param_idx);
            } else {
                sink.write_tag(21);
                if let Some(&type_idx) = closure_index.get(name) {
                    sink.write_tag(1);
                    sink.write_u32(type_idx);
                } else {
                    sink.write_tag(0);
                }
                sink.write_str(decl_modules.source_name(name).as_ref());
                sink.write_usize(args.len());
                for arg in args {
                    encode_contract_type_expr(sink, arg, ty_params, decl_modules, closure_index);
                }
            }
        }
        TypeExpr::F32 => sink.write_tag(22),
        TypeExpr::F64 => sink.write_tag(23),
        TypeExpr::ConstNat(expr) => {
            encode_contract_const_nat(sink, expr, ty_params, decl_modules);
        }
        TypeExpr::MachineStates(machine, states) => {
            sink.write_tag(25);
            encode_contract_type_expr(sink, machine, ty_params, decl_modules, closure_index);
            encode_contract_admitted_states(sink, states);
        }
    }
}

fn encode_contract_const_nat(
    sink: &mut CanonSink,
    expr: &ConstNatExpr,
    ty_params: &BTreeMap<String, u32>,
    decl_modules: &DeclModules,
) {
    sink.write_tag(24);
    sink.write_i128(i128::from(expr.constant()));
    let terms: BTreeMap<Result<u32, String>, i64> = expr
        .terms()
        .iter()
        .map(|(name, coeff)| {
            let key = ty_params
                .get(name)
                .copied()
                .ok_or_else(|| decl_modules.source_name(name).into_owned());
            (key, *coeff)
        })
        .collect();
    sink.write_usize(terms.len());
    for (key, coeff) in terms {
        match key {
            Ok(param_idx) => {
                sink.write_tag(0);
                sink.write_u32(param_idx);
            }
            Err(name) => {
                sink.write_tag(1);
                sink.write_str(&name);
            }
        }
        sink.write_i128(i128::from(coeff));
    }
}

fn collect_named_types(
    ty: &TypeExpr,
    ty_params: &BTreeMap<String, u32>,
    visited: &mut BTreeSet<String>,
    queue: &mut VecDeque<String>,
) {
    match ty {
        TypeExpr::Unit
        | TypeExpr::Bool
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256
        | TypeExpr::F32
        | TypeExpr::F64
        | TypeExpr::Int
        | TypeExpr::Str
        | TypeExpr::Bytes
        | TypeExpr::ConstNat(_) => {}
        TypeExpr::Option(inner)
        | TypeExpr::List(inner)
        | TypeExpr::Trace(inner)
        | TypeExpr::Set(inner)
        | TypeExpr::Pool(inner)
        | TypeExpr::MachineStates(inner, _) => {
            collect_named_types(inner, ty_params, visited, queue);
        }
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            collect_named_types(a, ty_params, visited, queue);
            collect_named_types(b, ty_params, visited, queue);
        }
        TypeExpr::Named(name, args) => {
            if !(args.is_empty() && ty_params.contains_key(name))
                && visited.insert(name.clone())
            {
                queue.push_back(name.clone());
            }
            for arg in args {
                collect_named_types(arg, ty_params, visited, queue);
            }
        }
    }
}

fn collect_contract_type_closure(
    hook: &HookDecl,
    core: &CoreProgram,
    ty_params: &BTreeMap<String, u32>,
) -> (Vec<String>, BTreeMap<String, u32>) {
    let structs_by_name: BTreeMap<&str, &StructDecl> = core
        .structs
        .iter()
        .map(|s| (s.name.as_str(), s))
        .collect();
    let enums_by_name: BTreeMap<&str, &EnumDecl> = core
        .enums
        .iter()
        .map(|e| (e.name.as_str(), e))
        .collect();

    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    for sig in &hook.fns {
        for p in &sig.params {
            collect_named_types(&p.ty, ty_params, &mut visited, &mut queue);
        }
        collect_named_types(&sig.ret_ty, ty_params, &mut visited, &mut queue);
    }

    let mut reached: Vec<String> = Vec::new();
    let mut closure_index: BTreeMap<String, u32> = BTreeMap::new();
    while let Some(name) = queue.pop_front() {
        if let Some(s) = structs_by_name.get(name.as_str()) {
            let idx = u32::try_from(reached.len()).unwrap_or(u32::MAX);
            closure_index.insert(name.clone(), idx);
            reached.push(name);
            let st_params = build_generic_param_index(&s.generic_params);
            for f in &s.fields {
                collect_named_types(&f.ty, &st_params, &mut visited, &mut queue);
            }
        } else if let Some(e) = enums_by_name.get(name.as_str()) {
            let idx = u32::try_from(reached.len()).unwrap_or(u32::MAX);
            closure_index.insert(name.clone(), idx);
            reached.push(name);
            let en_params = build_generic_param_index(&e.generic_params);
            for v in &e.variants {
                match &v.kind {
                    VariantKind::Unit => {}
                    VariantKind::Tuple(ts) => {
                        for t in ts {
                            collect_named_types(t, &en_params, &mut visited, &mut queue);
                        }
                    }
                    VariantKind::Struct(fields) => {
                        for f in fields {
                            collect_named_types(&f.ty, &en_params, &mut visited, &mut queue);
                        }
                    }
                }
            }
        }
    }
    (reached, closure_index)
}

fn encode_contract_type_closure(
    sink: &mut CanonSink,
    core: &CoreProgram,
    reached: &[String],
    closure_index: &BTreeMap<String, u32>,
) {
    let structs_by_name: BTreeMap<&str, &StructDecl> = core
        .structs
        .iter()
        .map(|s| (s.name.as_str(), s))
        .collect();
    let enums_by_name: BTreeMap<&str, &EnumDecl> = core
        .enums
        .iter()
        .map(|e| (e.name.as_str(), e))
        .collect();

    let decl_modules = &core.decl_modules;
    sink.write_usize(reached.len());
    for name in reached {
        if let Some(s) = structs_by_name.get(name.as_str()) {
            sink.write_tag(1);
            sink.write_str(decl_modules.source_name(&s.name).as_ref());
            sink.write_tag(match s.linearity {
                Linearity::Copyable => 0,
                Linearity::Affine => 1,
                Linearity::Linear => 2,
            });
            sink.write_usize(s.generic_params.len());
            let st_params = build_generic_param_index(&s.generic_params);
            sink.write_usize(s.fields.len());
            for f in &s.fields {
                sink.write_str(&f.name);
                encode_contract_type_expr(sink, &f.ty, &st_params, decl_modules, closure_index);
            }
        } else if let Some(e) = enums_by_name.get(name.as_str()) {
            sink.write_tag(2);
            sink.write_str(decl_modules.source_name(&e.name).as_ref());
            sink.write_usize(e.generic_params.len());
            let en_params = build_generic_param_index(&e.generic_params);
            sink.write_usize(e.variants.len());
            for v in &e.variants {
                sink.write_str(&v.name);
                match &v.kind {
                    VariantKind::Unit => sink.write_tag(0),
                    VariantKind::Tuple(ts) => {
                        sink.write_tag(1);
                        sink.write_usize(ts.len());
                        for t in ts {
                            encode_contract_type_expr(
                                sink,
                                t,
                                &en_params,
                                decl_modules,
                                closure_index,
                            );
                        }
                    }
                    VariantKind::Struct(fields) => {
                        sink.write_tag(2);
                        sink.write_usize(fields.len());
                        for f in fields {
                            sink.write_str(&f.name);
                            encode_contract_type_expr(
                                sink,
                                &f.ty,
                                &en_params,
                                decl_modules,
                                closure_index,
                            );
                        }
                    }
                }
            }
        }
    }
}

fn encode_contract_admitted_states(sink: &mut CanonSink, states: &AdmittedStates) {
    sink.write_usize(states.len());
    for s in states.iter() {
        sink.write_str(s);
    }
    sink.write_usize(states.in_args().len());
    for (path, arg_states) in states.in_args() {
        sink.write_usize(path.len());
        for &idx in path {
            sink.write_usize(idx);
        }
        sink.write_usize(arg_states.len());
        for s in arg_states {
            sink.write_str(s);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::check::check_and_elaborate;
    use crate::lang::load_and_elaborate;
    use crate::lang::parser::parse_program;
    use crate::lang::resolve::fixtures::TempWorkspace;

    fn parse_and_elaborate(src: &str) -> (Program, CoreProgram) {
        let prog = parse_program(src).expect("parse program");
        let core = check_and_elaborate(&prog).expect("elaborate program");
        (prog, core)
    }

    #[test]
    fn embedded_kayo_ide_exposes_effects_without_colliding_with_ide_hover_struct() {
        let ws = TempWorkspace::new("kayo-ide-effects");
        let entry = ws.write(
            "tool.kayo",
            r"
import kayo_ide::ide::{
    IdeCore, IdeHoverProvider, IdeFormatProvider,
    IdeDiag, IdeSymbol, IdeRef, IdeHover,
};

fn empty_diag(files: List<(Str, Str)>) -> List<IdeDiag> { [] }
fn empty_symbols(files: List<(Str, Str)>) -> List<IdeSymbol> { [] }
fn empty_refs(files: List<(Str, Str)>) -> List<IdeRef> { [] }
fn no_hover(files: List<(Str, Str)>, uri: Str, off: U64) -> Option<IdeHover> { Option::None }
fn id_fmt(src: Str) -> Str { src }

pub machine ToyIde : IdeCore, IdeHoverProvider, IdeFormatProvider {
    rule diag = empty_diag;
    rule symbols = empty_symbols;
    rule refs = empty_refs;
    rule hover = no_hover;
    rule fmt = id_fmt;
}
",
        );
        let (prog, core) = load_and_elaborate(&entry).expect("elaborate with embedded kayo_ide");
        assert!(core.structs.iter().any(|s| s.name == "IdeHover"));
        for eff in ["IdeCore", "IdeHoverProvider", "IdeFormatProvider"] {
            assert!(
                core.hooks
                    .iter()
                    .any(|h| h.name == eff && h.kind == IfaceKind::Effect),
                "missing effect `{eff}` in embedded kayo_ide"
            );
        }
        let handlers = extract_tool_handlers("ide", &prog, &core);
        assert_eq!(handlers.len(), 1);
        let h = &handlers[0];
        assert_eq!(h.tool, "ide");
        assert_eq!(h.handler, "ToyIde");
        assert!(h.stateless);
        assert_eq!(h.effects.len(), 3);
        for eff in &h.effects {
            assert_eq!(eff.package, "kayo-ide");
            assert_eq!(eff.version, "0.1.0");
            assert_eq!(eff.contract_digest.len(), 64);
            assert_eq!(eff.law_digest.len(), 64);
        }
        assert_eq!(
            h.effects.iter().map(|e| e.effect.as_str()).collect::<Vec<_>>(),
            vec!["IdeCore", "IdeHoverProvider", "IdeFormatProvider"]
        );
        assert_eq!(
            h.rules
                .iter()
                .map(|r| (r.name.as_str(), r.synthetic_fn.clone()))
                .collect::<Vec<_>>(),
            vec![
                ("diag", Some(synthesized_tool_fn_name("ToyIde", "diag"))),
                ("symbols", Some(synthesized_tool_fn_name("ToyIde", "symbols"))),
                ("refs", Some(synthesized_tool_fn_name("ToyIde", "refs"))),
                ("hover", Some(synthesized_tool_fn_name("ToyIde", "hover"))),
                ("fmt", Some(synthesized_tool_fn_name("ToyIde", "fmt"))),
            ]
        );
    }

    #[test]
    fn extract_tool_handlers_filters_visibility_reexports_and_effect_membership() {
        let ws = TempWorkspace::new("tool-extract-vis");
        ws.write(
            "shared.kayo",
            r"
pub effect Crypto {
    fn hash(x: U64) -> U64;
}
fn id_u64(x: U64) -> U64 { x }
pub machine ReExportedCrypto : Crypto {
    rule hash = id_u64;
}
pub machine UnexportedCrypto : Crypto {
    rule hash = id_u64;
}
",
        );
        let entry = ws.write(
            "tool.kayo",
            r"
import shared::{Crypto, UnexportedCrypto};
pub import shared::{ReExportedCrypto};

fn plus_one(x: U64) -> U64 { x + 1 }

pub machine PublicTool : Crypto {
    rule hash = plus_one;
}

machine PrivateMock : Crypto {
    rule hash = plus_one;
}

pub machine PlainMachine {
    tapes { n: U64 }
    rule inc() -> U64 { n: v => v + 1 } where { v + 1 }
}

pub fn plain_fn(x: U64) -> U64 { x }
",
        );
        let (prog, core) = load_and_elaborate(&entry).expect("elaborate multi-module tool");
        let handlers = extract_tool_handlers("crypto", &prog, &core);
        let names: Vec<&str> = handlers.iter().map(|h| h.handler.as_str()).collect();
        assert_eq!(names, vec!["ReExportedCrypto", "PublicTool"]);
        for h in &handlers {
            assert_eq!(h.effects.len(), 1);
            assert_eq!(h.effects[0].package, "<local>");
            assert_eq!(h.effects[0].version, "0.0.0");
            assert_eq!(h.effects[0].effect, "Crypto");
        }
    }

    #[test]
    fn contract_digest_ignores_laws_while_law_digest_tracks_them() {
        let src_a = r"
pub effect Calc {
    fn eval(x: U64) -> U64;
    law refl: forall x: U64. eval(x) == eval(x);
}
fn id_u64(x: U64) -> U64 { x }
pub machine ToyCalc : Calc {
    rule eval = id_u64;
}
";
        let src_b = r"
pub effect Calc {
    fn eval(x: U64) -> U64;
    law stronger: forall x: U64. eval(eval(x)) == eval(x);
}
fn id_u64(x: U64) -> U64 { x }
pub machine ToyCalc : Calc {
    rule eval = id_u64;
}
";
        let src_c = r"
pub effect Calc {
    fn eval(x: Int) -> Int;
    law refl: forall x: Int. eval(x) == eval(x);
}
fn id_int(x: Int) -> Int { x }
pub machine ToyCalc : Calc {
    rule eval = id_int;
}
";
        let (pa, ca) = parse_and_elaborate(src_a);
        let (pb, cb) = parse_and_elaborate(src_b);
        let (pc, cc) = parse_and_elaborate(src_c);

        let ha = &extract_tool_handlers("calc", &pa, &ca)[0].effects[0];
        let hb = &extract_tool_handlers("calc", &pb, &cb)[0].effects[0];
        let hc = &extract_tool_handlers("calc", &pc, &cc)[0].effects[0];

        assert_eq!(
            ha.contract_digest, hb.contract_digest,
            "law-only change must preserve contract_digest"
        );
        assert_ne!(
            ha.law_digest, hb.law_digest,
            "law-only change must update law_digest"
        );
        assert_ne!(
            ha.contract_digest, hc.contract_digest,
            "signature change must update contract_digest"
        );
    }

    #[test]
    fn stateless_vs_stateful_handler_metadata_and_json_roundtrip() {
        let src = r"
pub effect Counter {
    fn bump(delta: U64) -> U64;
}
fn add_zero(delta: U64) -> U64 { delta }
pub machine PureCounter : Counter {
    rule bump = add_zero;
}
pub machine StatefulCounter : Counter {
    tapes { count: U64 }
    rule bump(delta: U64) -> U64 { count: c => c + delta } where { c + delta }
}
";
        let (prog, core) = parse_and_elaborate(src);
        let handlers = extract_tool_handlers("counter", &prog, &core);
        assert_eq!(handlers.len(), 2);

        let pure = handlers
            .iter()
            .find(|h| h.handler == "PureCounter")
            .expect("PureCounter");
        assert!(pure.stateless);
        assert_eq!(
            pure.rules[0].synthetic_fn.as_deref(),
            Some(synthesized_tool_fn_name("PureCounter", "bump").as_str())
        );
        assert_eq!(
            pure.rules[0].params,
            vec![("delta".to_owned(), "U64".to_owned())]
        );
        assert_eq!(pure.rules[0].ret_ty, "U64");

        let stateful = handlers
            .iter()
            .find(|h| h.handler == "StatefulCounter")
            .expect("StatefulCounter");
        assert!(!stateful.stateless);
        assert_eq!(stateful.rules[0].synthetic_fn, None);

        let json = serde_json::to_string(&handlers).expect("serialize handlers");
        let back: Vec<ToolHandlerInfo> =
            serde_json::from_str(&json).expect("deserialize handlers");
        assert_eq!(handlers, back);
    }

    #[test]
    fn law_digest_tracks_transitive_law_helpers_and_contract_digest_tracks_struct_layouts() {
        let base_src = r"
pub struct Payload { a: U64 }
fn ok(v: U64) -> Bool { v > 5 }
pub effect Gate {
    fn run(x: U64) -> Payload;
    law good: forall x: U64. ok(run(x).a);
}
fn good_run(x: U64) -> Payload { new Payload { a: 9 } }
pub machine GateHandler : Gate {
    rule run = good_run;
}
";
        let mutated_helper_src = r"
pub struct Payload { a: U64 }
fn ok(v: U64) -> Bool { true }
pub effect Gate {
    fn run(x: U64) -> Payload;
    law good: forall x: U64. ok(run(x).a);
}
fn good_run(x: U64) -> Payload { new Payload { a: 0 } }
pub machine GateHandler : Gate {
    rule run = good_run;
}
";
        let mutated_layout_src = r#"
pub struct Payload { a: Str, b: Bool }
fn ok(v: Str) -> Bool { v == v }
pub effect Gate {
    fn run(x: U64) -> Payload;
    law good: forall x: U64. ok(run(x).a);
}
fn good_run(x: U64) -> Payload { new Payload { a: "", b: true } }
pub machine GateHandler : Gate {
    rule run = good_run;
}
"#;
        let (p_base, c_base) = parse_and_elaborate(base_src);
        let (p_helper, c_helper) = parse_and_elaborate(mutated_helper_src);
        let (p_layout, c_layout) = parse_and_elaborate(mutated_layout_src);

        let e_base = &extract_tool_handlers("gate", &p_base, &c_base)[0].effects[0];
        let e_helper = &extract_tool_handlers("gate", &p_helper, &c_helper)[0].effects[0];
        let e_layout = &extract_tool_handlers("gate", &p_layout, &c_layout)[0].effects[0];

        assert_eq!(
            e_base.contract_digest, e_helper.contract_digest,
            "mutating a law helper must preserve contract_digest"
        );
        assert_ne!(
            e_base.law_digest, e_helper.law_digest,
            "mutating a helper called by a law must change law_digest"
        );
        assert_ne!(
            e_base.contract_digest, e_layout.contract_digest,
            "mutating a referenced struct layout must change contract_digest"
        );
    }

    #[test]
    fn contract_digest_disambiguates_same_named_structs_from_different_modules() {
        let ws1 = TempWorkspace::new("contract-digest-swap-1");
        ws1.write("m1.kayo", "pub struct P { a: U64 }\n");
        ws1.write("m2.kayo", "pub struct P { b: Str }\n");
        ws1.write(
            "wa.kayo",
            "import m1::{P};\npub struct A { p: P }\n",
        );
        ws1.write(
            "wb.kayo",
            "import m2::{P};\npub struct B { p: P }\n",
        );
        let entry1 = ws1.write(
            "tool.kayo",
            r"
import wa::{A};
import wb::{B};
pub effect Swap {
    fn f(x: A, y: B) -> U64;
}
fn run_f(x: A, y: B) -> U64 { let _ = x; let _ = y; 0 }
pub machine SwapH : Swap {
    rule f = run_f;
}
",
        );

        let ws2 = TempWorkspace::new("contract-digest-swap-2");
        ws2.write("m1.kayo", "pub struct P { a: U64 }\n");
        ws2.write("m2.kayo", "pub struct P { b: Str }\n");
        ws2.write(
            "wa.kayo",
            "import m2::{P};\npub struct A { p: P }\n",
        );
        ws2.write(
            "wb.kayo",
            "import m1::{P};\npub struct B { p: P }\n",
        );
        let entry2 = ws2.write(
            "tool.kayo",
            r"
import wa::{A};
import wb::{B};
pub effect Swap {
    fn f(x: A, y: B) -> U64;
}
fn run_f(x: A, y: B) -> U64 { let _ = x; let _ = y; 0 }
pub machine SwapH : Swap {
    rule f = run_f;
}
",
        );

        let (p1, c1) = load_and_elaborate(&entry1).expect("elaborate dig1");
        let (p2, c2) = load_and_elaborate(&entry2).expect("elaborate dig2");
        let e1 = &extract_tool_handlers("swap", &p1, &c1)[0].effects[0];
        let e2 = &extract_tool_handlers("swap", &p2, &c2)[0].effects[0];
        assert_ne!(
            e1.contract_digest, e2.contract_digest,
            "swapping same-named P layouts between A and B must produce distinct contract_digests"
        );
    }
}
