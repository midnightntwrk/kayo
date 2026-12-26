#![forbid(unsafe_code)]
//! WebAssembly Component step driver (`kayo:step-driver@0.1.0`) codegen, fail-closed validation,
//! cached two-step `wasm32-unknown-unknown` build, and pooled `WasmComponentDispatcher` support.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use kayo_hooks::step_driver_wit::{
    KAYO_STEP_DRIVER_WIT, STEP_DRIVER_PACKAGE, STEP_DRIVER_WORLD,
};
use kayo_lang_core::lang::core_ir::{
    CalleeTarget, CoreMachine, CoreProgram, Expr, FieldDecl, QualTarget, RuleDecl, TypeExpr,
    VariantDecl, VariantKind,
};
use kayo_lang_core::lang::tool_contract::format_type_expr;
use kayo_lang_core::lang::typed_ir::{machine_of_pool_repr, machine_of_repr};
use serde_json::{Value as JsonValue, json};
use thiserror::Error;

#[cfg(feature = "wasm-hooks")]
use kayo_hooks::{GuestPoolConfig, HookError, WasmComponentDispatcher, WasmProfile};

use super::backend::check_tier_a_explicit_grammars;
use super::backend::native::emit_runner_lib;
use super::backend::native::types::{bare_ident, mangle_user_type, prefixed_ident};
use super::compare::validate_native_lib;
use super::ide_wasm::{DataTypes, SHIM_ARG_DECODER_PRELUDE};
use super::itf_replay::machine_exec_digest;

#[cfg(feature = "wasm-hooks")]
use super::ide_wasm::{build_or_load_component_bytes_with_sources, component_cache_key};
#[cfg(feature = "wasm-hooks")]
use super::native_runner::rustc_version;

/// Default deterministic Wasmtime fuel ceiling per step-driver component call.
pub const DEFAULT_STEP_DRIVER_FUEL_PER_CALL: u64 = 1_000_000_000;

/// Default linear-memory ceiling (64 MiB) per step-driver component call.
pub const DEFAULT_STEP_DRIVER_MAX_MEMORY_BYTES: usize = 64 * 1024 * 1024;

/// Tagged-JSON wire encoding identifier reported in `describe()` metadata.
pub const STEP_DRIVER_ENCODING: &str = "tagged-json-v1";

/// Errors produced when validating, emitting, or building a `kayo:step-driver@0.1.0` component.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum StepDriverError {
    /// Target machine could not be resolved uniquely in the closed executable program.
    #[error("unknown step-driver machine: {0}")]
    UnknownMachine(String),
    /// A tape, state, event, input argument, or return value uses a type unsupported by the
    /// deterministic step-driver wire contract (`Pool`, `Trace`, `ConstNat`, `Cst`, etc.).
    #[error("unsupported step-driver type: {0}")]
    UnsupportedStepDriverType(String),
    /// The target machine or a transitively reachable helper uses external Wasm or `effect` hooks,
    /// which are refused fail-closed by the pure step-driver component contract.
    #[error("unsupported step-driver hooks: {0}")]
    UnsupportedStepDriverHooks(String),
    /// Closing the [`CoreProgram`] via [`CoreProgram::executable`] failed.
    #[error("failed to close executable program: {0}")]
    ExecutableClosure(String),
    /// Native library or backend validation failed before component compilation.
    #[error("step-driver validation failed: {0}")]
    Validation(String),
    /// Compilation or componentization of the `wasm32-unknown-unknown` guest failed.
    #[error("step-driver build failed: {0}")]
    Build(String),
    /// The requested build operation requires enabling the `wasm-hooks` Cargo feature.
    #[error("step-driver Wasm compilation unsupported: {0}")]
    Unsupported(String),
}

/// Generated Rust sources and deterministic metadata for a `kayo:step-driver@0.1.0` component.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StepDriverSources {
    /// Canonical machine name in the closed executable [`CoreProgram`].
    pub machine: String,
    /// Canonical executable-only BLAKE3 hex digest from [`machine_exec_digest`].
    pub exec_digest: String,
    /// Deterministic JSON schema metadata returned by the component's `describe()` export.
    pub describe_json: String,
    /// `#![no_std] #![forbid(unsafe_code)]` generated specification library (`libspec.rs`).
    pub lib_rs: String,
    /// Generated `kayo:step-driver@0.1.0` WebAssembly Component guest shim (`shim.rs`).
    pub shim_rs: String,
}

/// Compiled WebAssembly Component artifact implementing `kayo:step-driver@0.1.0`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StepDriverArtifact {
    /// Canonical machine name in the closed executable [`CoreProgram`].
    pub machine: String,
    /// Canonical executable-only BLAKE3 hex digest from [`machine_exec_digest`].
    pub exec_digest: String,
    /// Deterministic JSON schema metadata returned by the component's `describe()` export.
    pub describe_json: String,
    /// Self-contained WebAssembly Component binary bytes exporting `kayo:step-driver/driver@0.1.0`.
    pub wasm_bytes: Vec<u8>,
    /// BLAKE3 hex digest of [`Self::wasm_bytes`].
    pub component_digest: String,
}

/// Resolves `machine` on the closed executable form of `core` and validates fail-closed that it
/// uses only supported step-driver types and zero external/effect hooks.
///
/// When `machine` is `None`, the program must declare exactly one concrete machine.
///
/// # Errors
///
/// Returns [`StepDriverError`] if closure fails, the machine is missing/ambiguous, or any
/// unsupported type or hook is reachable from the machine.
pub fn validate_step_driver_machine(
    core: &CoreProgram,
    machine: Option<&str>,
) -> Result<String, StepDriverError> {
    let program = core
        .executable()
        .map_err(|e| StepDriverError::ExecutableClosure(e.to_string()))?;
    let resolved = resolve_step_driver_machine(program, machine)?;
    let _ = validate_and_collect_types(program, resolved)?;
    Ok(resolved.name.clone())
}

/// Closes `core` via [`CoreProgram::executable`], validates fail-closed, and emits the
/// `#![no_std]` spec library, guest shim, `exec_digest`, and `describe_json` metadata without
/// invoking `rustc`.
///
/// # Errors
///
/// Returns [`StepDriverError`] on closure failure, unknown/ambiguous machine, unsupported type or
/// hook, or native library validation failure.
pub fn emit_step_driver_sources(
    core: &CoreProgram,
    machine: Option<&str>,
) -> Result<StepDriverSources, StepDriverError> {
    let program = core
        .executable()
        .map_err(|e| StepDriverError::ExecutableClosure(e.to_string()))?;
    let resolved = resolve_step_driver_machine(program, machine)?;
    let collected = validate_and_collect_types(program, resolved)?;

    check_tier_a_explicit_grammars(program, "native", "StepDriverWasm")
        .map_err(|e| StepDriverError::Validation(e.to_string()))?;

    let exec_digest = machine_exec_digest(program, &resolved.name)
        .map_err(|e| StepDriverError::Validation(e.to_string()))?;
    let describe_json = build_describe_json(program, resolved, &exec_digest)?;

    let lib_rs = emit_runner_lib(program);
    validate_native_lib(program, &lib_rs)
        .map_err(|e| StepDriverError::Validation(format!("{e:?}")))?;

    let shim_rs = emit_step_driver_shim(program, resolved, &exec_digest, &describe_json, &collected);

    Ok(StepDriverSources {
        machine: resolved.name.clone(),
        exec_digest,
        describe_json,
        lib_rs,
        shim_rs,
    })
}

/// Compiles (or loads from the persistent disk cache) a self-contained WebAssembly Component
/// implementing `kayo:step-driver@0.1.0` for `machine` in `core`.
///
/// Uses the two-step raw `rustc` (`wasm32-unknown-unknown`) + `wit-component` cache shared with
/// `ide_wasm`, keyed by BLAKE3 over the generated spec library, shim, runtime sources, and
/// `rustc` version.
///
/// # Errors
///
/// Returns [`StepDriverError::Unsupported`] when built without `--features wasm-hooks`, or
/// [`StepDriverError`] if validation, compilation, or componentization fails.
pub fn build_step_driver_component(
    core: &CoreProgram,
    machine: Option<&str>,
) -> Result<StepDriverArtifact, StepDriverError> {
    let sources = emit_step_driver_sources(core, machine)?;
    #[cfg(feature = "wasm-hooks")]
    {
        let version = rustc_version()
            .ok_or_else(|| StepDriverError::Build("rustc unavailable".to_owned()))?;
        let cache_key = component_cache_key(&sources.lib_rs, &sources.shim_rs, version);
        let wasm_bytes =
            build_or_load_component_bytes_with_sources(cache_key, &sources.lib_rs, &sources.shim_rs)
                .map_err(StepDriverError::Build)?;
        let component_digest = blake3::hash(&wasm_bytes).to_hex().to_string();
        Ok(StepDriverArtifact {
            machine: sources.machine,
            exec_digest: sources.exec_digest,
            describe_json: sources.describe_json,
            wasm_bytes,
            component_digest,
        })
    }
    #[cfg(not(feature = "wasm-hooks"))]
    {
        let _ = sources;
        Err(StepDriverError::Unsupported(
            "building step-driver Wasm components requires `--features wasm-hooks`".to_owned(),
        ))
    }
}

/// Instantiates a compiled `kayo:step-driver@0.1.0` WebAssembly Component on a
/// [`WasmComponentDispatcher`] using [`WasmProfile::COMPONENT`] and the supplied pool
/// configuration.
///
/// # Errors
///
/// Returns [`HookError`] if component validation, pooling-allocator setup, or Wasmtime
/// pre-instantiation fails.
#[cfg(feature = "wasm-hooks")]
pub fn instantiate_step_driver_dispatcher(
    wasm_bytes: &[u8],
    config: GuestPoolConfig,
) -> Result<WasmComponentDispatcher, HookError> {
    WasmComponentDispatcher::from_wasm_bytes_with_profile(
        wasm_bytes,
        WasmProfile::COMPONENT,
        config,
    )
}

// ============================================================================
// Machine Resolution & Fail-Closed Validation
// ============================================================================

fn resolve_step_driver_machine<'a>(
    program: &'a CoreProgram,
    machine: Option<&str>,
) -> Result<&'a CoreMachine, StepDriverError> {
    match machine.map(str::trim).filter(|s| !s.is_empty()) {
        Some(name) => {
            if let Some(exact) = program.machines.iter().find(|m| m.name == name) {
                return Ok(exact);
            }
            let mut by_source = program
                .machines
                .iter()
                .filter(|m| m.source_name() == name);
            match (by_source.next(), by_source.next()) {
                (Some(only), None) => Ok(only),
                (Some(_), Some(_)) => Err(StepDriverError::UnknownMachine(format!(
                    "ambiguous machine name `{name}`; use a concrete instantiated machine name"
                ))),
                (None, _) => Err(StepDriverError::UnknownMachine(format!(
                    "machine `{name}` not found in closed executable program"
                ))),
            }
        }
        None => match program.machines.as_slice() {
            [only] => Ok(only),
            [] => Err(StepDriverError::UnknownMachine(
                "program declares no machines".to_owned(),
            )),
            many => {
                let names: Vec<&str> = many.iter().map(|m| m.name.as_str()).collect();
                Err(StepDriverError::UnknownMachine(format!(
                    "program declares multiple machines ({}); specify a machine name",
                    names.join(", ")
                )))
            }
        },
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum StepDataKey {
    User(String),
    MachineTapes(String),
    MachineState(String),
    MachineStep(String),
    BuiltinSpan,
}

struct CollectedStepTypes {
    keys: BTreeSet<StepDataKey>,
    decoders: DataTypes,
}

fn validate_and_collect_types(
    program: &CoreProgram,
    machine: &CoreMachine,
) -> Result<CollectedStepTypes, StepDriverError> {
    if !machine.generic_params.is_empty() {
        return Err(StepDriverError::UnsupportedStepDriverType(format!(
            "machine `{}` has uninstantiated generic parameters",
            machine.name
        )));
    }

    validate_no_hooks(program, machine)?;

    let mut keys = BTreeSet::new();
    let mut decoders = DataTypes::default();

    let tapes_ty = TypeExpr::Named(format!("{}Tapes", machine.name), Vec::new());
    validate_type_expr(
        program,
        &tapes_ty,
        &[],
        &format!("machine `{}` tapes", machine.name),
        &mut keys,
    )?;
    if !decoders.add(program, &tapes_ty) {
        return Err(StepDriverError::UnsupportedStepDriverType(format!(
            "machine `{}` tapes cannot be decoded by step-driver codec",
            machine.name
        )));
    }

    if !machine.states.is_empty() {
        let state_ty = TypeExpr::Named(format!("{}State", machine.name), Vec::new());
        validate_type_expr(
            program,
            &state_ty,
            &[],
            &format!("machine `{}` state", machine.name),
            &mut keys,
        )?;
        if !decoders.add(program, &state_ty) {
            return Err(StepDriverError::UnsupportedStepDriverType(format!(
                "machine `{}` state cannot be decoded by step-driver codec",
                machine.name
            )));
        }
    }

    if let Some(ev_ty) = &machine.emits {
        validate_type_expr(
            program,
            ev_ty,
            &[],
            &format!("machine `{}` emits type", machine.name),
            &mut keys,
        )?;
        if !decoders.add(program, ev_ty) {
            return Err(StepDriverError::UnsupportedStepDriverType(format!(
                "machine `{}` emits type `{}` cannot be decoded by step-driver codec",
                machine.name,
                format_type_expr(ev_ty, &program.decl_modules)
            )));
        }
    }

    for rule in &machine.rules {
        if !rule.has_input_parens && rule.input.is_none() {
            continue;
        }
        for (pname, pty) in rule.input.iter().chain(&rule.extra_inputs) {
            validate_type_expr(
                program,
                pty,
                &[],
                &format!("input rule `{}::{}` parameter `{pname}`", machine.name, rule.name),
                &mut keys,
            )?;
            if !decoders.add(program, pty) {
                return Err(StepDriverError::UnsupportedStepDriverType(format!(
                    "input rule `{}::{}` parameter `{pname}` type `{}` cannot be decoded by step-driver codec",
                    machine.name,
                    rule.name,
                    format_type_expr(pty, &program.decl_modules)
                )));
            }
        }
        if let Some(ret_ty) = rule_return_type(rule) {
            validate_type_expr(
                program,
                &ret_ty,
                &[],
                &format!("input rule `{}::{}` return type", machine.name, rule.name),
                &mut keys,
            )?;
            if !decoders.add(program, &ret_ty) {
                return Err(StepDriverError::UnsupportedStepDriverType(format!(
                    "input rule `{}::{}` return type `{}` cannot be decoded by step-driver codec",
                    machine.name,
                    rule.name,
                    format_type_expr(&ret_ty, &program.decl_modules)
                )));
            }
        }
    }

    Ok(CollectedStepTypes { keys, decoders })
}

fn rule_return_type(rule: &RuleDecl) -> Option<TypeExpr> {
    let ret_expr = rule.ret_expr.as_ref()?;
    Some(
        rule.ret_ty
            .clone()
            .or_else(|| ret_expr.ty().repr())
            .unwrap_or(TypeExpr::Unit),
    )
}

struct HookScanWorklist<'a> {
    program: &'a CoreProgram,
    visited_machines: BTreeSet<String>,
    machine_stack: Vec<&'a CoreMachine>,
    visited_fns: BTreeSet<String>,
    fn_stack: Vec<String>,
    visited_consts: BTreeSet<String>,
    const_stack: Vec<String>,
    visited_types: BTreeSet<String>,
}

impl<'a> HookScanWorklist<'a> {
    fn new(program: &'a CoreProgram, root_machine: &'a CoreMachine) -> Self {
        Self {
            program,
            visited_machines: BTreeSet::new(),
            machine_stack: vec![root_machine],
            visited_fns: BTreeSet::new(),
            fn_stack: Vec::new(),
            visited_consts: BTreeSet::new(),
            const_stack: Vec::new(),
            visited_types: BTreeSet::new(),
        }
    }

    fn push_machine_by_name(&mut self, name: &str) {
        if let Some(m) = self.program.machines.iter().find(|m| m.name == name) {
            self.machine_stack.push(m);
        }
    }

    fn collect_submachines_in_type(&mut self, ty: &TypeExpr) {
        match ty {
            TypeExpr::Option(t)
            | TypeExpr::List(t)
            | TypeExpr::Set(t)
            | TypeExpr::Trace(t)
            | TypeExpr::Pool(t)
            | TypeExpr::MachineStates(t, _) => self.collect_submachines_in_type(t),
            TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
                self.collect_submachines_in_type(a);
                self.collect_submachines_in_type(b);
            }
            TypeExpr::Named(name, args) => {
                for arg in args {
                    self.collect_submachines_in_type(arg);
                }
                let target = machine_of_repr(name)
                    .or_else(|| machine_of_pool_repr(name))
                    .unwrap_or(name.as_str());
                self.push_machine_by_name(target);
                if self.visited_types.insert(name.clone()) {
                    if let Some(s) = self.program.structs.iter().find(|s| s.name == *name) {
                        for f in &s.fields {
                            self.collect_submachines_in_type(&f.ty);
                        }
                    } else if let Some(e) = self.program.enums.iter().find(|e| e.name == *name) {
                        for v in &e.variants {
                            self.collect_submachines_in_variant(v);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn collect_submachines_in_variant(&mut self, v: &VariantDecl) {
        match &v.kind {
            VariantKind::Unit => {}
            VariantKind::Tuple(ts) => {
                for t in ts {
                    self.collect_submachines_in_type(t);
                }
            }
            VariantKind::Struct(fs) => {
                for f in fs {
                    self.collect_submachines_in_type(&f.ty);
                }
            }
        }
    }

    fn scan_expr(&mut self, expr: &Expr, hook_err: &mut Option<String>) {
        if hook_err.is_some() {
            return;
        }
        match expr {
            Expr::QualCall {
                target: QualTarget::Hook { effect, op },
                ..
            } if effect != "undef" => {
                *hook_err = Some(format!("external/effect hook `{effect}::{op}`"));
                return;
            }
            Expr::Call {
                target: CalleeTarget::Fn(name) | CalleeTarget::Query(name),
                ..
            } => {
                self.fn_stack.push(name.clone());
            }
            Expr::Call {
                target: CalleeTarget::Mapping { mapping, dir },
                ..
            } => {
                self.fn_stack.push(format!("{mapping}{}", dir.suffix()));
            }
            Expr::Const(name, _) => {
                self.const_stack.push(name.clone());
            }
            Expr::MachineInit {
                machine,
                hook_binds,
                ..
            }
            | Expr::MachineRun {
                machine,
                hook_binds,
                ..
            } => {
                if !hook_binds.is_empty() {
                    *hook_err = Some(format!("inline hook binding(s) on machine `{machine}`"));
                    return;
                }
                self.push_machine_by_name(machine);
            }
            _ => {}
        }
        kayo_lang_core::lang::core_ir::for_each_child(expr, &mut |child| {
            if hook_err.is_none() {
                self.scan_expr(child, hook_err);
            }
        });
    }

    fn process_machine(&mut self, machine: &'a CoreMachine) -> Result<(), StepDriverError> {
        if !self.visited_machines.insert(machine.name.clone()) {
            return Ok(());
        }
        if !machine.hooks.is_empty() {
            return Err(StepDriverError::UnsupportedStepDriverHooks(format!(
                "machine `{}` declares external hooks [{}]",
                machine.name,
                machine.hooks.join(", ")
            )));
        }
        if machine.has_effect_iface(self.program) {
            let effs: Vec<String> = machine
                .effect_ifaces(self.program)
                .map(|ty| format_type_expr(ty, &self.program.decl_modules))
                .collect();
            return Err(StepDriverError::UnsupportedStepDriverHooks(format!(
                "machine `{}` implements effect interface(s) [{}]",
                machine.name,
                effs.join(", ")
            )));
        }
        for tape in &machine.tapes {
            self.collect_submachines_in_type(&tape.ty);
        }
        for st in &machine.states {
            self.collect_submachines_in_variant(st);
        }
        if let Some(ev_ty) = &machine.emits {
            self.collect_submachines_in_type(ev_ty);
        }
        for rule in &machine.rules {
            for (_, pty) in rule.input.iter().chain(&rule.extra_inputs) {
                self.collect_submachines_in_type(pty);
            }
            if let Some(ret_ty) = rule_return_type(rule) {
                self.collect_submachines_in_type(&ret_ty);
            }
            let mut hook_err = None;
            rule.for_each_expr(|expr| {
                if hook_err.is_none() {
                    self.scan_expr(expr, &mut hook_err);
                }
            });
            if let Some(detail) = hook_err {
                return Err(StepDriverError::UnsupportedStepDriverHooks(format!(
                    "rule `{}::{}` invokes {detail}",
                    machine.name, rule.name
                )));
            }
        }
        Ok(())
    }

    fn process_fn(&mut self, fname: &str) -> Result<(), StepDriverError> {
        if !self.visited_fns.insert(fname.to_owned()) {
            return Ok(());
        }
        if let Some(eff) = self.program.fn_effects.get(fname)
            && eff.uses_hooks
        {
            return Err(StepDriverError::UnsupportedStepDriverHooks(format!(
                "helper function `{fname}` invokes an external/effect hook"
            )));
        }
        let mut hook_err = None;
        if let Some(func) = self.program.fns.iter().find(|f| f.name == fname) {
            for p in &func.params {
                self.collect_submachines_in_type(&p.ty);
            }
            self.collect_submachines_in_type(&func.ret_ty);
            if let Some(req) = &func.requires {
                self.scan_expr(req, &mut hook_err);
            }
            if hook_err.is_none()
                && let Some(dec) = &func.decreases
            {
                self.scan_expr(dec, &mut hook_err);
            }
            if hook_err.is_none() {
                self.scan_expr(&func.body, &mut hook_err);
            }
        } else if let Some(query) = self.program.queries.iter().find(|q| q.name == fname) {
            for p in &query.params {
                self.collect_submachines_in_type(&p.ty);
            }
            self.collect_submachines_in_type(&query.ret_ty);
            self.scan_expr(&query.body, &mut hook_err);
        }
        if let Some(detail) = hook_err {
            return Err(StepDriverError::UnsupportedStepDriverHooks(format!(
                "helper function `{fname}` invokes {detail}"
            )));
        }
        Ok(())
    }

    fn process_const(&mut self, cname: &str) -> Result<(), StepDriverError> {
        if !self.visited_consts.insert(cname.to_owned()) {
            return Ok(());
        }
        if let Some(c) = self.program.consts.iter().find(|c| c.name == cname) {
            self.collect_submachines_in_type(&c.ty);
            let mut hook_err = None;
            self.scan_expr(&c.value, &mut hook_err);
            if let Some(detail) = hook_err {
                return Err(StepDriverError::UnsupportedStepDriverHooks(format!(
                    "constant `{cname}` invokes {detail}"
                )));
            }
        }
        Ok(())
    }
}

fn validate_no_hooks(
    program: &CoreProgram,
    root_machine: &CoreMachine,
) -> Result<(), StepDriverError> {
    let mut worklist = HookScanWorklist::new(program, root_machine);
    loop {
        if let Some(machine) = worklist.machine_stack.pop() {
            worklist.process_machine(machine)?;
        } else if let Some(fname) = worklist.fn_stack.pop() {
            worklist.process_fn(&fname)?;
        } else if let Some(cname) = worklist.const_stack.pop() {
            worklist.process_const(&cname)?;
        } else {
            break;
        }
    }
    Ok(())
}

fn validate_type_expr(
    program: &CoreProgram,
    ty: &TypeExpr,
    type_params: &[String],
    context: &str,
    keys: &mut BTreeSet<StepDataKey>,
) -> Result<(), StepDriverError> {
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
        | TypeExpr::Bytes => Ok(()),
        TypeExpr::Option(t)
        | TypeExpr::List(t)
        | TypeExpr::Set(t)
        | TypeExpr::MachineStates(t, _) => {
            validate_type_expr(program, t, type_params, context, keys)
        }
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            validate_type_expr(program, a, type_params, context, keys)?;
            validate_type_expr(program, b, type_params, context, keys)
        }
        TypeExpr::Pool(_) => Err(StepDriverError::UnsupportedStepDriverType(format!(
            "{context} uses unsupported `Pool` type `{}`",
            format_type_expr(ty, &program.decl_modules)
        ))),
        TypeExpr::Trace(_) => Err(StepDriverError::UnsupportedStepDriverType(format!(
            "{context} uses unsupported `Trace` type `{}`",
            format_type_expr(ty, &program.decl_modules)
        ))),
        TypeExpr::ConstNat(_) => Err(StepDriverError::UnsupportedStepDriverType(format!(
            "{context} uses unsupported `ConstNat` type `{}`",
            format_type_expr(ty, &program.decl_modules)
        ))),
        TypeExpr::Named(name, args) => {
            if args.is_empty() && type_params.contains(name) {
                return Ok(());
            }
            if matches!(name.as_str(), "Cst" | "SyntaxArena" | "SyntaxArenaNode") {
                return Err(StepDriverError::UnsupportedStepDriverType(format!(
                    "{context} uses unsupported concrete-syntax type `{name}`"
                )));
            }
            if let Some(member) = machine_of_pool_repr(name) {
                return Err(StepDriverError::UnsupportedStepDriverType(format!(
                    "{context} uses unsupported `Pool<{member}>` type `{name}`"
                )));
            }
            for arg in args {
                validate_type_expr(program, arg, type_params, context, keys)?;
            }
            let Some(key) = resolve_step_data_key(program, name) else {
                return Err(StepDriverError::UnsupportedStepDriverType(format!(
                    "{context} references unsupported named type `{name}`"
                )));
            };
            validate_step_data_key(program, &key, context, keys)
        }
    }
}

fn resolve_step_data_key(program: &CoreProgram, name: &str) -> Option<StepDataKey> {
    if program.structs.iter().any(|s| s.name == name)
        || program.enums.iter().any(|e| e.name == name)
    {
        return Some(StepDataKey::User(name.to_owned()));
    }
    let machine = |suffix: &str| {
        let owner = name.strip_suffix(suffix)?;
        program
            .machines
            .iter()
            .find(|m| m.name == owner && m.generic_params.is_empty())
    };
    if let Some(m) = machine("State").filter(|m| !m.states.is_empty()) {
        return Some(StepDataKey::MachineState(m.name.clone()));
    }
    if let Some(m) = machine("Tapes") {
        return Some(StepDataKey::MachineTapes(m.name.clone()));
    }
    if let Some(m) = machine("__Step") {
        return Some(StepDataKey::MachineStep(m.name.clone()));
    }
    (name == "Span").then_some(StepDataKey::BuiltinSpan)
}

fn validate_user_type_key(
    program: &CoreProgram,
    name: &str,
    context: &str,
    keys: &mut BTreeSet<StepDataKey>,
) -> Result<(), StepDriverError> {
    if let Some(s) = program.structs.iter().find(|s| s.name == name) {
        if s.generic_params
            .iter()
            .any(|gp| matches!(gp, kayo_lang_core::lang::core_ir::CoreGenericParam::ConstNat { .. }))
        {
            return Err(StepDriverError::UnsupportedStepDriverType(format!(
                "{context} uses struct `{name}` with `const Nat` generic parameter"
            )));
        }
        let params = s.generic_param_names();
        for f in &s.fields {
            validate_type_expr(
                program,
                &f.ty,
                &params,
                &format!("struct `{name}` field `{}`", f.name),
                keys,
            )?;
        }
        return Ok(());
    }
    if let Some(e) = program.enums.iter().find(|e| e.name == name) {
        if e.generic_params
            .iter()
            .any(|gp| matches!(gp, kayo_lang_core::lang::core_ir::CoreGenericParam::ConstNat { .. }))
        {
            return Err(StepDriverError::UnsupportedStepDriverType(format!(
                "{context} uses enum `{name}` with `const Nat` generic parameter"
            )));
        }
        let params = e.generic_param_names();
        for v in &e.variants {
            validate_variant(program, name, v, &params, keys)?;
        }
        return Ok(());
    }
    Err(StepDriverError::UnsupportedStepDriverType(format!(
        "{context} references unknown user type `{name}`"
    )))
}

fn validate_step_data_key(
    program: &CoreProgram,
    key: &StepDataKey,
    context: &str,
    keys: &mut BTreeSet<StepDataKey>,
) -> Result<(), StepDriverError> {
    if !keys.insert(key.clone()) {
        return Ok(());
    }
    match key {
        StepDataKey::User(name) => validate_user_type_key(program, name, context, keys),
        StepDataKey::MachineTapes(mname) => {
            let Some(m) = program.machines.iter().find(|m| m.name == *mname) else {
                return Err(StepDriverError::UnsupportedStepDriverType(format!(
                    "{context} references unknown machine tapes `{mname}Tapes`"
                )));
            };
            for t in &m.tapes {
                validate_type_expr(
                    program,
                    &t.ty,
                    &[],
                    &format!("machine `{mname}` tape `{}`", t.name),
                    keys,
                )?;
            }
            Ok(())
        }
        StepDataKey::MachineState(mname) => {
            let Some(m) = program.machines.iter().find(|m| m.name == *mname) else {
                return Err(StepDriverError::UnsupportedStepDriverType(format!(
                    "{context} references unknown machine state `{mname}State`"
                )));
            };
            for v in &m.states {
                validate_variant(program, &format!("{mname}State"), v, &[], keys)?;
            }
            Ok(())
        }
        StepDataKey::MachineStep(mname) => {
            let Some(m) = program.machines.iter().find(|m| m.name == *mname) else {
                return Err(StepDriverError::UnsupportedStepDriverType(format!(
                    "{context} references unknown machine step `{mname}__Step`"
                )));
            };
            validate_step_data_key(program, &StepDataKey::MachineTapes(mname.clone()), context, keys)?;
            if !m.states.is_empty() {
                validate_step_data_key(
                    program,
                    &StepDataKey::MachineState(mname.clone()),
                    context,
                    keys,
                )?;
            }
            if let Some(ev_ty) = &m.emits {
                validate_type_expr(
                    program,
                    ev_ty,
                    &[],
                    &format!("machine `{mname}` emits type"),
                    keys,
                )?;
            }
            Ok(())
        }
        StepDataKey::BuiltinSpan => Ok(()),
    }
}

fn validate_variant(
    program: &CoreProgram,
    owner: &str,
    v: &VariantDecl,
    params: &[String],
    keys: &mut BTreeSet<StepDataKey>,
) -> Result<(), StepDriverError> {
    match &v.kind {
        VariantKind::Unit => Ok(()),
        VariantKind::Tuple(ts) => {
            for (idx, t) in ts.iter().enumerate() {
                validate_type_expr(
                    program,
                    t,
                    params,
                    &format!("variant `{owner}::{}` field #{idx}", v.name),
                    keys,
                )?;
            }
            Ok(())
        }
        VariantKind::Struct(fs) => {
            for f in fs {
                validate_type_expr(
                    program,
                    &f.ty,
                    params,
                    &format!("variant `{owner}::{}` field `{}`", v.name, f.name),
                    keys,
                )?;
            }
            Ok(())
        }
    }
}

// ============================================================================
// Deterministic `describe()` Schema Metadata
// ============================================================================

fn describe_state_variant(program: &CoreProgram, v: &VariantDecl) -> JsonValue {
    match &v.kind {
        VariantKind::Unit => json!({
            "name": v.name,
            "kind": "unit",
        }),
        VariantKind::Tuple(ts) => json!({
            "name": v.name,
            "kind": "tuple",
            "fields": ts
                .iter()
                .map(|t| format_type_expr(t, &program.decl_modules))
                .collect::<Vec<_>>(),
        }),
        VariantKind::Struct(fs) => json!({
            "name": v.name,
            "kind": "struct",
            "fields": fs
                .iter()
                .map(|f| json!({
                    "name": f.name,
                    "type": format_type_expr(&f.ty, &program.decl_modules),
                }))
                .collect::<Vec<_>>(),
        }),
    }
}

fn build_describe_json(
    program: &CoreProgram,
    machine: &CoreMachine,
    exec_digest: &str,
) -> Result<String, StepDriverError> {
    let tapes: Vec<JsonValue> = machine
        .tapes
        .iter()
        .map(|t| {
            json!({
                "name": t.name,
                "type": format_type_expr(&t.ty, &program.decl_modules),
                "readonly": t.readonly,
            })
        })
        .collect();

    let states: Vec<JsonValue> = machine
        .states
        .iter()
        .map(|v| describe_state_variant(program, v))
        .collect();

    let state_type = if machine.states.is_empty() {
        "Unit".to_owned()
    } else {
        format!("{}State", machine.name)
    };
    let initial_state = machine
        .states
        .first()
        .filter(|v| matches!(v.kind, VariantKind::Unit))
        .map(|v| v.name.as_str());

    let auto_rules: Vec<&str> = machine
        .rules
        .iter()
        .filter(|r| !r.has_input_parens && r.input.is_none())
        .map(|r| r.name.as_str())
        .collect();

    let input_rules: Vec<JsonValue> = machine
        .rules
        .iter()
        .filter(|r| r.has_input_parens || r.input.is_some())
        .map(|r| {
            let args: Vec<JsonValue> = r
                .input
                .iter()
                .chain(&r.extra_inputs)
                .map(|(pname, pty)| {
                    json!({
                        "name": pname,
                        "type": format_type_expr(pty, &program.decl_modules),
                    })
                })
                .collect();
            let returns =
                rule_return_type(r).map(|ty| format_type_expr(&ty, &program.decl_modules));
            json!({
                "name": r.name,
                "args": args,
                "returns": returns,
            })
        })
        .collect();

    let emits = machine
        .emits
        .as_ref()
        .map(|ty| format_type_expr(ty, &program.decl_modules));

    let payload = json!({
        "contract": STEP_DRIVER_PACKAGE,
        "encoding": STEP_DRIVER_ENCODING,
        "machine": machine.name,
        "source_name": machine.source_name(),
        "exec_digest": exec_digest,
        "semantic_digest": program.semantic_digest,
        "state_type": state_type,
        "initial_state": initial_state,
        "states": states,
        "tapes": tapes,
        "emits": emits,
        "auto_rules": auto_rules,
        "input_rules": input_rules,
    });
    serde_json::to_string(&payload).map_err(|e| StepDriverError::Validation(e.to_string()))
}

// ============================================================================
// Guest Shim Codegen (`shim.rs`)
// ============================================================================

fn emit_step_driver_shim(
    program: &CoreProgram,
    machine: &CoreMachine,
    exec_digest: &str,
    describe_json: &str,
    collected: &CollectedStepTypes,
) -> String {
    let mn = &machine.name;
    let st_ty = if machine.states.is_empty() {
        "()".to_owned()
    } else {
        format!("spec::{mn}State")
    };
    let mut out = String::with_capacity(24 * 1024);

    out.push_str("// Generated by `kayo-lang-verify` step_driver_wasm builder.\n");
    out.push_str("#![no_std]\n");
    out.push_str("#![allow(dead_code, unused_imports, unused_variables, unused_mut, non_snake_case, clippy::all)]\n\n");
    out.push_str("extern crate alloc;\n\n");
    out.push_str("use alloc::borrow::ToOwned;\n");
    out.push_str("use alloc::boxed::Box;\n");
    out.push_str("use alloc::collections::{BTreeMap, BTreeSet};\n");
    out.push_str("use alloc::format;\n");
    out.push_str("use alloc::string::{String, ToString};\n");
    out.push_str("use alloc::sync::Arc;\n");
    out.push_str("use alloc::vec::Vec;\n\n");

    let _ = writeln!(
        out,
        "wit_bindgen::generate!({{\n    inline: {KAYO_STEP_DRIVER_WIT:?},\n    world: {STEP_DRIVER_WORLD:?},\n}});\n"
    );
    out.push_str("use exports::kayo::step_driver::driver::Guest;\n\n");

    let _ = writeln!(out, "const EXEC_DIGEST: &str = {exec_digest:?};");
    let _ = writeln!(out, "const DESCRIBE_JSON: &str = {describe_json:?};\n");

    out.push_str(SHIM_ARG_DECODER_PRELUDE);
    out.push_str(STEP_DRIVER_CODEC_PRELUDE);

    collected.decoders.emit(program, &mut out);
    emit_step_data_encoders(program, &collected.keys, &mut out);

    emit_state_and_init_helpers(&mut out, machine, &st_ty);
    emit_step_dispatch_helpers(&mut out, machine, &st_ty);
    emit_component_guest_impl(&mut out, machine, &st_ty);

    out
}

const STEP_DRIVER_CODEC_PRELUDE: &str = r#"
// --- Symmetric lossless tagged-JSON encoder & envelope parser ---

trait Encode {
    fn encode(&self, out: &mut String);
}

impl Encode for () {
    fn encode(&self, out: &mut String) {
        out.push_str("[\"unit\"]");
    }
}

impl Encode for bool {
    fn encode(&self, out: &mut String) {
        out.push_str(if *self { "[\"bool\",true]" } else { "[\"bool\",false]" });
    }
}

impl Encode for str {
    fn encode(&self, out: &mut String) {
        out.push_str("[\"str\",");
        spec::__kayo_json_escape_str(self, out);
        out.push(']');
    }
}

impl Encode for String {
    fn encode(&self, out: &mut String) {
        self.as_str().encode(out);
    }
}

macro_rules! encode_decimal {
    ($($ty:ty: $tag:literal),*) => {$(
        impl Encode for $ty {
            fn encode(&self, out: &mut String) {
                use core::fmt::Write as _;
                let _ = write!(out, "[\"{}\",\"{self}\"]", $tag);
            }
        }
    )*};
}

encode_decimal!(u8: "u8", u16: "u16", u32: "u32", u64: "u64", i64: "i64", spec::KayoInt: "int");

impl Encode for spec::KayoU256 {
    fn encode(&self, out: &mut String) {
        out.push_str("[\"u256\",\"");
        out.push_str(&self.to_dec_string());
        out.push_str("\"]");
    }
}

impl Encode for spec::KayoF32 {
    fn encode(&self, out: &mut String) {
        use core::fmt::Write as _;
        let _ = write!(out, "[\"f32\",\"{:08x}\"]", self.to_bits());
    }
}

impl Encode for spec::KayoF64 {
    fn encode(&self, out: &mut String) {
        use core::fmt::Write as _;
        let _ = write!(out, "[\"f64\",\"{:016x}\"]", self.to_bits());
    }
}

impl Encode for spec::KayoBytes {
    fn encode(&self, out: &mut String) {
        use core::fmt::Write as _;
        out.push_str("[\"bytes\",\"");
        for b in &self.0 {
            let _ = write!(out, "{b:02x}");
        }
        out.push_str("\"]");
    }
}

impl<T: Encode> Encode for Box<T> {
    fn encode(&self, out: &mut String) {
        (**self).encode(out);
    }
}

impl<T: Encode> Encode for Arc<T> {
    fn encode(&self, out: &mut String) {
        (**self).encode(out);
    }
}

impl<T: Encode> Encode for Option<T> {
    fn encode(&self, out: &mut String) {
        match self {
            None => out.push_str("[\"none\"]"),
            Some(v) => {
                out.push_str("[\"some\",");
                v.encode(out);
                out.push(']');
            }
        }
    }
}

impl<T: Encode, E: Encode> Encode for Result<T, E> {
    fn encode(&self, out: &mut String) {
        match self {
            Ok(v) => {
                out.push_str("[\"ok\",");
                v.encode(out);
                out.push(']');
            }
            Err(e) => {
                out.push_str("[\"err\",");
                e.encode(out);
                out.push(']');
            }
        }
    }
}

impl<T: Encode> Encode for Vec<T> {
    fn encode(&self, out: &mut String) {
        out.push_str("[\"list\"");
        for item in self {
            out.push(',');
            item.encode(out);
        }
        out.push(']');
    }
}

impl<T: Encode> Encode for BTreeSet<T> {
    fn encode(&self, out: &mut String) {
        out.push_str("[\"set\"");
        for item in self {
            out.push(',');
            item.encode(out);
        }
        out.push(']');
    }
}

impl<K: Encode, V: Encode> Encode for BTreeMap<K, V> {
    fn encode(&self, out: &mut String) {
        out.push_str("[\"map\"");
        for (k, v) in self {
            out.push_str(",[");
            k.encode(out);
            out.push(',');
            v.encode(out);
            out.push(']');
        }
        out.push(']');
    }
}

impl<A: Encode, B: Encode> Encode for (A, B) {
    fn encode(&self, out: &mut String) {
        out.push_str("[\"tuple\",");
        self.0.encode(out);
        out.push(',');
        self.1.encode(out);
        out.push(']');
    }
}

enum JsonVal {
    Null,
    Arg(Arg),
    Object(BTreeMap<String, JsonVal>),
}

fn parse_json_val(input: &mut &str, depth: usize) -> Option<JsonVal> {
    if depth > 256 {
        return None;
    }
    if j_take(input, "null") {
        Some(JsonVal::Null)
    } else if j_take(input, "{") {
        let mut map = BTreeMap::new();
        if !j_take(input, "}") {
            loop {
                if !j_take(input, "\"") {
                    return None;
                }
                let key = j_str(input)?;
                if !j_take(input, ":") {
                    return None;
                }
                let val = parse_json_val(input, depth + 1)?;
                if map.insert(key, val).is_some() {
                    return None;
                }
                if j_take(input, "}") {
                    break;
                }
                if !j_take(input, ",") {
                    return None;
                }
            }
        }
        Some(JsonVal::Object(map))
    } else {
        parse_arg_node(input, depth).map(JsonVal::Arg)
    }
}

fn parse_json(src: &str) -> Option<JsonVal> {
    let mut rest = src;
    let val = parse_json_val(&mut rest, 0)?;
    rest.trim_start_matches(JSON_WS).is_empty().then_some(val)
}
"#;

fn emit_step_data_encoders(
    program: &CoreProgram,
    keys: &BTreeSet<StepDataKey>,
    out: &mut String,
) {
    for key in keys {
        match key {
            StepDataKey::User(name) => {
                if let Some(s) = program.structs.iter().find(|s| s.name == *name) {
                    emit_struct_encoder(
                        out,
                        &mangle_user_type(name),
                        name,
                        &s.generic_param_names(),
                        &s.fields,
                    );
                } else if let Some(e) = program.enums.iter().find(|e| e.name == *name) {
                    emit_enum_encoder(
                        out,
                        &mangle_user_type(name),
                        name,
                        &e.generic_param_names(),
                        &e.variants,
                    );
                }
            }
            StepDataKey::BuiltinSpan => {
                let fields = [
                    FieldDecl {
                        name: "start".to_owned(),
                        ty: TypeExpr::U64,
                    },
                    FieldDecl {
                        name: "end".to_owned(),
                        ty: TypeExpr::U64,
                    },
                    FieldDecl {
                        name: "line".to_owned(),
                        ty: TypeExpr::U64,
                    },
                    FieldDecl {
                        name: "col".to_owned(),
                        ty: TypeExpr::U64,
                    },
                ];
                emit_struct_encoder(out, "Span", "Span", &[], &fields);
            }
            StepDataKey::MachineTapes(mname) => {
                if let Some(m) = program.machines.iter().find(|m| m.name == *mname) {
                    emit_tapes_encoder(out, m);
                }
            }
            StepDataKey::MachineState(mname) => {
                if let Some(m) = program.machines.iter().find(|m| m.name == *mname) {
                    emit_enum_encoder(out, &format!("{mname}State"), mname, &[], &m.states);
                }
            }
            StepDataKey::MachineStep(mname) => {
                emit_step_encoder(out, mname);
            }
        }
    }
}

fn format_encode_generics(params: &[String]) -> (String, String) {
    if params.is_empty() {
        return (String::new(), String::new());
    }
    let bounds: Vec<String> = params.iter().map(|p| format!("{p}: Encode")).collect();
    (
        format!("<{}>", bounds.join(", ")),
        format!("<{}>", params.join(", ")),
    )
}

fn emit_struct_encoder(
    out: &mut String,
    rust_name: &str,
    wire_name: &str,
    params: &[String],
    fields: &[FieldDecl],
) {
    let (bounds, generics) = format_encode_generics(params);
    let _ = writeln!(
        out,
        "impl{bounds} Encode for spec::{rust_name}{generics} {{\n    fn encode(&self, __out: &mut String) {{\n        __out.push_str(\"[\\\"struct\\\",\");\n        spec::__kayo_json_escape_str({wire_name:?}, __out);"
    );
    let sorted: BTreeSet<&str> = fields.iter().map(|f| f.name.as_str()).collect();
    for fname in sorted {
        let ident = bare_ident(fname);
        let _ = writeln!(
            out,
            "        __out.push_str(\",[\");\n        spec::__kayo_json_escape_str({fname:?}, __out);\n        __out.push(',');\n        self.{ident}.encode(__out);\n        __out.push(']');"
        );
    }
    out.push_str("        __out.push(']');\n    }\n}\n");
}

fn emit_tapes_encoder(out: &mut String, machine: &CoreMachine) {
    let mn = &machine.name;
    let _ = writeln!(
        out,
        "impl Encode for spec::{mn}Tapes {{\n    fn encode(&self, __out: &mut String) {{\n        __out.push_str(\"[\\\"struct\\\",\\\"Tapes\\\"\");"
    );
    let sorted: BTreeSet<&str> = machine.tapes.iter().map(|t| t.name.as_str()).collect();
    for tname in sorted {
        let ident = bare_ident(tname);
        let _ = writeln!(
            out,
            "        __out.push_str(\",[\");\n        spec::__kayo_json_escape_str({tname:?}, __out);\n        __out.push(',');\n        self.{ident}.encode(__out);\n        __out.push(']');"
        );
    }
    out.push_str("        __out.push(']');\n    }\n}\n");
}

fn emit_step_encoder(out: &mut String, mname: &str) {
    let _ = writeln!(
        out,
        "impl Encode for spec::{mname}Step {{\n    fn encode(&self, __out: &mut String) {{\n        __out.push_str(\"[\\\"step\\\",\");\n        spec::__kayo_json_escape_str({mname:?}, __out);\n        __out.push(',');\n        self.tapes.encode(__out);\n        __out.push(',');\n        self.state.encode(__out);\n        __out.push(',');\n        self.event.encode(__out);\n        __out.push(']');\n    }}\n}}\n"
    );
}

fn emit_enum_encoder(
    out: &mut String,
    rust_name: &str,
    owner: &str,
    params: &[String],
    variants: &[VariantDecl],
) {
    let (bounds, generics) = format_encode_generics(params);
    if variants.is_empty() {
        let _ = writeln!(
            out,
            "impl{bounds} Encode for spec::{rust_name}{generics} {{\n    fn encode(&self, __out: &mut String) {{\n        let _ = __out;\n        match *self {{}}\n    }}\n}}\n"
        );
        return;
    }
    let _ = writeln!(
        out,
        "impl{bounds} Encode for spec::{rust_name}{generics} {{\n    fn encode(&self, __out: &mut String) {{\n        match self {{"
    );
    for v in variants {
        match &v.kind {
            VariantKind::Unit => {
                let _ = writeln!(
                    out,
                    "            Self::{} => {{\n                __out.push_str(\"[\\\"ctor\\\",\");\n                spec::__kayo_json_escape_str({owner:?}, __out);\n                __out.push(',');\n                spec::__kayo_json_escape_str({:?}, __out);\n                __out.push(']');\n            }}",
                    v.name, v.name
                );
            }
            VariantKind::Tuple(ts) => {
                let vars: Vec<String> = (0..ts.len()).map(|i| format!("__v_{i}")).collect();
                let _ = writeln!(
                    out,
                    "            Self::{}({}) => {{\n                __out.push_str(\"[\\\"ctor\\\",\");\n                spec::__kayo_json_escape_str({owner:?}, __out);\n                __out.push(',');\n                spec::__kayo_json_escape_str({:?}, __out);",
                    v.name,
                    vars.join(", "),
                    v.name
                );
                for var in &vars {
                    let _ = writeln!(
                        out,
                        "                __out.push(',');\n                {var}.encode(__out);"
                    );
                }
                out.push_str("                __out.push(']');\n            }\n");
            }
            VariantKind::Struct(fs) => {
                let sorted: Vec<&str> = fs
                    .iter()
                    .map(|f| f.name.as_str())
                    .collect::<BTreeSet<_>>()
                    .into_iter()
                    .collect();
                let pats: Vec<String> = sorted
                    .iter()
                    .enumerate()
                    .map(|(i, f)| format!("{}: __f_{i}", bare_ident(f)))
                    .collect();
                let _ = writeln!(
                    out,
                    "            Self::{} {{ {} }} => {{\n                __out.push_str(\"[\\\"ctor_struct\\\",\");\n                spec::__kayo_json_escape_str({owner:?}, __out);\n                __out.push(',');\n                spec::__kayo_json_escape_str({:?}, __out);",
                    v.name,
                    pats.join(", "),
                    v.name
                );
                for (i, fname) in sorted.iter().enumerate() {
                    let _ = writeln!(
                        out,
                        "                __out.push_str(\",[\");\n                spec::__kayo_json_escape_str({fname:?}, __out);\n                __out.push(',');\n                __f_{i}.encode(__out);\n                __out.push(']');"
                    );
                }
                out.push_str("                __out.push(']');\n            }\n");
            }
        }
    }
    out.push_str("        }\n    }\n}\n");
}

fn emit_state_and_init_helpers(out: &mut String, machine: &CoreMachine, st_ty: &str) {
    let mn = &machine.name;

    let default_state_body = match machine.states.first() {
        None => "Ok(())".to_owned(),
        Some(first) if matches!(first.kind, VariantKind::Unit) => {
            format!("Ok(spec::{mn}State::{})", first.name)
        }
        Some(first) => format!(
            "Err(String::from(\"initial state `{}` requires explicit `state` value in init JSON\"))",
            first.name
        ),
    };
    let _ = writeln!(
        out,
        "\nfn default_initial_state() -> Result<{st_ty}, String> {{\n    {default_state_body}\n}}\n"
    );

    let _ = writeln!(
        out,
        "fn encode_state_envelope(tapes: &spec::{mn}Tapes, state: &{st_ty}) -> String {{\n    let mut out = String::new();\n    out.push_str(\"{{\\\"tapes\\\":\");\n    tapes.encode(&mut out);\n    out.push_str(\",\\\"state\\\":\");\n    state.encode(&mut out);\n    out.push('}}');\n    out\n}}\n"
    );

    let _ = writeln!(
        out,
        "fn decode_state_envelope(src: &str) -> Result<(spec::{mn}Tapes, {st_ty}), String> {{\n    let JsonVal::Object(map) = parse_json(src).ok_or_else(|| String::from(\"invalid state JSON\"))? else {{\n        return Err(String::from(\"state JSON must be an object\"));\n    }};\n    if map.len() != 2 {{\n        return Err(String::from(\"state JSON must contain exactly `tapes` and `state`\"));\n    }}\n    let Some(JsonVal::Arg(tapes_arg)) = map.get(\"tapes\") else {{\n        return Err(String::from(\"state JSON missing tagged-JSON `tapes`\"));\n    }};\n    let Some(JsonVal::Arg(state_arg)) = map.get(\"state\") else {{\n        return Err(String::from(\"state JSON missing tagged-JSON `state`\"));\n    }};\n    let tapes = <spec::{mn}Tapes as Decode>::decode(tapes_arg)\n        .ok_or_else(|| String::from(\"failed to decode `tapes` in state JSON\"))?;\n    let state = <{st_ty} as Decode>::decode(state_arg)\n        .ok_or_else(|| String::from(\"failed to decode `state` in state JSON\"))?;\n    Ok((tapes, state))\n}}\n"
    );

    let tape_count = machine.tapes.len();
    let _ = writeln!(
        out,
        "fn decode_tapes_object(__map: &BTreeMap<String, JsonVal>) -> Result<spec::{mn}Tapes, String> {{\n    if __map.len() != {tape_count} {{\n        return Err(format!(\"expected {tape_count} tape(s), got {{}}\", __map.len()));\n    }}"
    );
    let mut field_inits = Vec::with_capacity(tape_count);
    for (idx, t) in machine.tapes.iter().enumerate() {
        let ident = bare_ident(&t.name);
        let local = format!("__tape_{idx}");
        let _ = writeln!(
            out,
            "    let {local} = match __map.get({:?}) {{\n        Some(JsonVal::Arg(arg)) => Arc::new(Decode::decode(arg).ok_or_else(|| format!(\"failed to decode tape `{}`\"))?),\n        _ => return Err(format!(\"missing or invalid tape `{}`\")),\n    }};",
            t.name, t.name, t.name
        );
        field_inits.push(format!("{ident}: {local}"));
    }
    let _ = writeln!(
        out,
        "    Ok(spec::{mn}Tapes {{ {} }})\n}}\n",
        field_inits.join(", ")
    );

    let has_tape_named_tapes = machine.tapes.iter().any(|t| t.name == "tapes");
    let zero_tapes = machine.tapes.is_empty();
    let _ = writeln!(
        out,
        "fn decode_init_payload(consts_json: &str) -> Result<(spec::{mn}Tapes, {st_ty}), String> {{\n    let parsed = parse_json(consts_json).ok_or_else(|| String::from(\"invalid init JSON\"))?;\n    match parsed {{\n        JsonVal::Null => {{\n            if {zero_tapes} {{\n                Ok((decode_tapes_object(&BTreeMap::new())?, default_initial_state()?))\n            }} else {{\n                Err(String::from(\"init JSON cannot be null for machine with tapes\"))\n            }}\n        }}\n        JsonVal::Arg(arg) => {{\n            let tapes = <spec::{mn}Tapes as Decode>::decode(&arg)\n                .ok_or_else(|| String::from(\"failed to decode tagged-JSON tapes in init\"))?;\n            Ok((tapes, default_initial_state()?))\n        }}\n        JsonVal::Object(map) => {{\n            let is_wrapper = (map.contains_key(\"tapes\") && (!{has_tape_named_tapes} || map.contains_key(\"state\")))\n                || ({zero_tapes} && map.contains_key(\"state\"));\n            if is_wrapper {{\n                for key in map.keys() {{\n                    if key != \"tapes\" && key != \"state\" {{\n                        return Err(format!(\"unexpected key `{{key}}` in init JSON\"));\n                    }}\n                }}\n                let tapes = match map.get(\"tapes\") {{\n                    Some(JsonVal::Arg(arg)) => <spec::{mn}Tapes as Decode>::decode(arg)\n                        .ok_or_else(|| String::from(\"failed to decode `tapes` in init JSON\"))?,\n                    Some(JsonVal::Object(tmap)) => decode_tapes_object(tmap)?,\n                    None if {zero_tapes} => decode_tapes_object(&BTreeMap::new())?,\n                    _ => return Err(String::from(\"invalid `tapes` field in init JSON\")),\n                }};\n                let state = match map.get(\"state\") {{\n                    None | Some(JsonVal::Null) => default_initial_state()?,\n                    Some(JsonVal::Arg(arg)) => <{st_ty} as Decode>::decode(arg)\n                        .ok_or_else(|| String::from(\"failed to decode `state` in init JSON\"))?,\n                    _ => return Err(String::from(\"invalid `state` field in init JSON\")),\n                }};\n                Ok((tapes, state))\n            }} else {{\n                Ok((decode_tapes_object(&map)?, default_initial_state()?))\n            }}\n        }}\n    }}\n}}\n"
    );
}

fn emit_step_dispatch_helpers(out: &mut String, machine: &CoreMachine, st_ty: &str) {
    let mn = &machine.name;

    let _ = writeln!(
        out,
        "fn encode_step_response(\n    status: &str,\n    tapes: &spec::{mn}Tapes,\n    state: &{st_ty},\n    fired_rule: Option<&str>,\n    event_json: Option<&str>,\n    returned_json: Option<&str>,\n) -> String {{\n    let mut out = String::new();\n    out.push_str(\"{{\\\"status\\\":\");\n    spec::__kayo_json_escape_str(status, &mut out);\n    out.push_str(\",\\\"next_state\\\":\");\n    out.push_str(&encode_state_envelope(tapes, state));\n    out.push_str(\",\\\"fired_rule\\\":\");\n    match fired_rule {{\n        Some(r) => spec::__kayo_json_escape_str(r, &mut out),\n        None => out.push_str(\"null\"),\n    }}\n    out.push_str(\",\\\"event\\\":\");\n    out.push_str(event_json.unwrap_or(\"null\"));\n    out.push_str(\",\\\"returned\\\":\");\n    out.push_str(returned_json.unwrap_or(\"null\"));\n    out.push('}}');\n    out\n}}\n"
    );

    let _ = writeln!(
        out,
        "fn encode_opt_event<E: Encode>(event: &Option<E>) -> Option<String> {{\n    event.as_ref().map(|e| {{\n        let mut s = String::new();\n        e.encode(&mut s);\n        s\n    }})\n}}\n"
    );

    let _ = writeln!(
        out,
        "fn dispatch_input_rule(\n    tapes: &spec::{mn}Tapes,\n    state: &{st_ty},\n    rule_name: &str,\n    args: &[Arg],\n    hooks: &spec::__KayoHooks,\n) -> Result<String, String> {{\n    match rule_name {{"
    );
    for rule in &machine.rules {
        if !rule.has_input_parens && rule.input.is_none() {
            continue;
        }
        let arity = usize::from(rule.input.is_some()) + rule.extra_inputs.len();
        let _ = writeln!(out, "        {:?} => {{", rule.name);
        let _ = writeln!(
            out,
            "            if args.len() != {arity} {{\n                return Err(format!(\"input rule `{}` expects {arity} argument(s), got {{}}\", args.len()));\n            }}",
            rule.name
        );
        let mut arg_names = Vec::with_capacity(arity);
        for idx in 0..arity {
            let var = format!("__a{idx}");
            let _ = writeln!(
                out,
                "            let {var} = Decode::decode(&args[{idx}])\n                .ok_or_else(|| String::from(\"failed to decode argument {idx} for input rule `{}`\"))?;",
                rule.name
            );
            arg_names.push(var);
        }
        let call_args = if arg_names.is_empty() {
            String::new()
        } else {
            format!("{}, ", arg_names.join(", "))
        };
        if rule.ret_expr.is_some() {
            let fn_name = prefixed_ident(&format!("__kayo_input_ret_{mn}_"), &rule.name);
            let _ = writeln!(
                out,
                "            match spec::{fn_name}(tapes, state, {call_args}hooks).map_err(|code| hooks.__format_err(code))? {{\n                Some((next_tapes, next_state, event, ret_val)) => {{\n                    let ev_json = encode_opt_event(&event);\n                    let mut ret_json = String::new();\n                    ret_val.encode(&mut ret_json);\n                    Ok(encode_step_response(\"stepped\", &next_tapes, &next_state, Some({:?}), ev_json.as_deref(), Some(&ret_json)))\n                }}\n                None => Ok(encode_step_response(\"quiescent\", tapes, state, None, None, None)),\n            }}",
                rule.name
            );
        } else {
            let fn_name = prefixed_ident(&format!("__kayo_input_{mn}_"), &rule.name);
            let _ = writeln!(
                out,
                "            match spec::{fn_name}(tapes, state, {call_args}hooks).map_err(|code| hooks.__format_err(code))? {{\n                Some((next_tapes, next_state, event)) => {{\n                    let ev_json = encode_opt_event(&event);\n                    Ok(encode_step_response(\"stepped\", &next_tapes, &next_state, Some({:?}), ev_json.as_deref(), None))\n                }}\n                None => Ok(encode_step_response(\"quiescent\", tapes, state, None, None, None)),\n            }}",
                rule.name
            );
        }
        out.push_str("        }\n");
    }
    out.push_str("        _ => Err(format!(\"unknown input rule `{rule_name}`\")),\n    }\n}\n\n");
}

fn emit_component_resume_body(out: &mut String, mn: &str, st_ty: &str) {
    let _ = writeln!(
        out,
        r#"    fn resume(state_json: String, max_steps: u64) -> Result<String, String> {{
        let (mut tapes, mut state): (spec::{mn}Tapes, {st_ty}) =
            decode_state_envelope(&state_json)?;
        let hooks = spec::__KayoHooks::__evaluation();
        let mut steps_run: u64 = 0;
        let mut fired_rules: Vec<&'static str> = Vec::new();
        let mut events: Vec<String> = Vec::new();
        let status = loop {{
            if steps_run == max_steps {{
                break "budget";
            }}
            match spec::__kayo_step_named_{mn}(&tapes, &state, &hooks)
                .map_err(|code| hooks.__format_err(code))?
            {{
                Some((next_tapes, next_state, event, rule_name)) => {{
                    steps_run += 1;
                    tapes = next_tapes;
                    state = next_state;
                    fired_rules.push(rule_name);
                    if let Some(ev) = event {{
                        let mut s = String::new();
                        ev.encode(&mut s);
                        events.push(s);
                    }}
                }}
                None => break "quiescent",
            }}
        }};
        let mut out = String::new();
        out.push_str("{{\"status\":");
        spec::__kayo_json_escape_str(status, &mut out);
        {{
            use core::fmt::Write as _;
            let _ = write!(out, ",\"steps_run\":{{steps_run}},\"next_state\":");
        }}
        out.push_str(&encode_state_envelope(&tapes, &state));
        out.push_str(",\"fired_rules\":[");
        for (i, rule_name) in fired_rules.iter().enumerate() {{
            if i != 0 {{
                out.push(',');
            }}
            spec::__kayo_json_escape_str(rule_name, &mut out);
        }}
        out.push_str("],\"events\":[");
        for (i, ev_json) in events.iter().enumerate() {{
            if i != 0 {{
                out.push(',');
            }}
            out.push_str(ev_json);
        }}
        out.push_str("]}}");
        Ok(out)
    }}
}}

export!(KayoStepDriverComponent);"#
    );
}

fn emit_component_guest_impl(out: &mut String, machine: &CoreMachine, st_ty: &str) {
    let mn = &machine.name;
    let _ = writeln!(
        out,
        r#"struct KayoStepDriverComponent;

impl Guest for KayoStepDriverComponent {{
    fn exec_digest() -> String {{
        String::from(EXEC_DIGEST)
    }}

    fn describe() -> String {{
        String::from(DESCRIBE_JSON)
    }}

    fn init(consts_json: String) -> Result<String, String> {{
        let (tapes, state) = decode_init_payload(&consts_json)?;
        Ok(encode_state_envelope(&tapes, &state))
    }}

    fn step(state_json: String, action_json: String) -> Result<String, String> {{
        let (tapes, state) = decode_state_envelope(&state_json)?;
        let JsonVal::Object(map) = parse_json(&action_json)
            .ok_or_else(|| String::from("invalid action JSON"))?
        else {{
            return Err(String::from("action JSON must be an object"));
        }};
        let Some(JsonVal::Arg(Arg::Text(kind))) = map.get("kind") else {{
            return Err(String::from("action JSON missing string `kind`"));
        }};
        let hooks = spec::__KayoHooks::__evaluation();
        match kind.as_str() {{
            "auto" => {{
                if map.len() != 1 {{
                    return Err(String::from("auto action must only contain `kind`"));
                }}
                match spec::__kayo_step_named_{mn}(&tapes, &state, &hooks)
                    .map_err(|code| hooks.__format_err(code))?
                {{
                    Some((next_tapes, next_state, event, fired_rule)) => {{
                        let ev_json = encode_opt_event(&event);
                        Ok(encode_step_response(
                            "stepped",
                            &next_tapes,
                            &next_state,
                            Some(fired_rule),
                            ev_json.as_deref(),
                            None,
                        ))
                    }}
                    None => Ok(encode_step_response(
                        "quiescent",
                        &tapes,
                        &state,
                        None,
                        None,
                        None,
                    )),
                }}
            }}
            "input" => {{
                for key in map.keys() {{
                    if key != "kind" && key != "rule" && key != "args" {{
                        return Err(format!("unexpected key `{{key}}` in input action"));
                    }}
                }}
                let Some(JsonVal::Arg(Arg::Text(rule_name))) = map.get("rule") else {{
                    return Err(String::from("input action missing string `rule`"));
                }};
                let empty: [Arg; 0] = [];
                let args: &[Arg] = match map.get("args") {{
                    None | Some(JsonVal::Null) => &empty,
                    Some(JsonVal::Arg(Arg::Array(items))) => items.as_slice(),
                    _ => return Err(String::from("input action `args` must be a JSON array")),
                }};
                dispatch_input_rule(&tapes, &state, rule_name, args, &hooks)
            }}
            other => Err(format!("unknown action kind `{{other}}`")),
        }}
    }}"#
    );
    emit_component_resume_body(out, mn, st_ty);
}

// ============================================================================
// Unit & Integration Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::elaborate_spec;

    const LEDGER_SPEC: &str = r#"
pub struct Entry {
    tag: Str,
    amount: U256,
}

pub enum LedgerEvent {
    Deposited(U256),
    Settled { total: U256, count: U64 },
}

pub machine Ledger emits LedgerEvent {
    tapes {
        balances: Map<Str, U256>,
        pending: Option<Entry>,
        settled_count: U64,
    }
    states {
        Ready,
        PendingSettle(Str),
        Settled,
    }

    rule deposit(owner: Str, amount: U256) -> U256 : Ready -> PendingSettle(owner) {
        balances: b => b,
        pending: _ => Option::Some(new Entry { tag: owner, amount: amount }),
    } where {
        requires amount > 0;
        emit LedgerEvent::Deposited(amount);
        amount
    }

    rule settle : PendingSettle(owner) -> Settled {
        balances: b => Map::insert(b, owner, entry.amount),
        pending: Option::Some(entry) => Option::None,
        settled_count: c => c + 1,
    } where {
        emit LedgerEvent::Settled { total: entry.amount, count: c + 1 };
    }
}
"#;

    #[test]
    fn step_driver_emits_no_std_sources_and_additive_native_helpers() {
        let core = elaborate_spec(LEDGER_SPEC).expect("elaborate ledger spec");
        let sources = emit_step_driver_sources(&core, Some("Ledger"))
            .expect("emit step-driver sources");

        assert_eq!(sources.machine, "Ledger");
        assert_eq!(sources.exec_digest.len(), 64);
        assert!(sources.lib_rs.contains("pub fn __kayo_step_named_Ledger("));
        assert!(sources.lib_rs.contains("pub fn __kayo_input_ret_Ledger_deposit("));
        assert!(sources.lib_rs.contains("pub fn __kayo_input_Ledger_deposit("));
        assert!(sources.lib_rs.contains("pub fn from_steps(steps: Vec<LedgerStep>, hooks: __KayoHooks) -> Self"));

        assert!(sources.shim_rs.contains("#![no_std]"));
        assert!(sources.shim_rs.contains("extern crate alloc;"));
        assert!(sources.shim_rs.contains("impl Encode for spec::LedgerTapes"));
        assert!(sources.shim_rs.contains("impl Encode for spec::LedgerState"));
        assert!(sources.shim_rs.contains("impl Encode for spec::KUser_Entry"));
        assert!(sources.shim_rs.contains("impl Encode for spec::KUser_LedgerEvent"));

        let described: JsonValue =
            serde_json::from_str(&sources.describe_json).expect("valid describe JSON");
        assert_eq!(described["contract"], STEP_DRIVER_PACKAGE);
        assert_eq!(described["machine"], "Ledger");
        assert_eq!(described["exec_digest"], sources.exec_digest);
        assert_eq!(described["state_type"], "LedgerState");
        assert_eq!(described["initial_state"], "Ready");
        assert_eq!(described["auto_rules"], json!(["settle"]));
        assert_eq!(described["input_rules"][0]["name"], "deposit");
        assert_eq!(described["input_rules"][0]["returns"], "U256");
    }

    #[test]
    fn step_driver_rejects_pool_type_fail_closed() {
        let spec = r#"
machine Worker {
    tapes { x: U64 }
    states { Idle, Done }
    rule run : Idle -> Done { x: n => n + 1 }
}

machine Farm {
    tapes { workers: Pool<Worker> }
    states { Active }
}
"#;
        let core = elaborate_spec(spec).expect("elaborate pool spec");
        let err = emit_step_driver_sources(&core, Some("Farm"))
            .expect_err("Pool tape must fail closed");
        assert!(
            matches!(err, StepDriverError::UnsupportedStepDriverType(_)),
            "expected UnsupportedStepDriverType for Pool, got: {err:?}"
        );
    }

    #[test]
    fn step_driver_rejects_trace_type_fail_closed() {
        let spec = r#"
machine Sub {
    tapes { x: U64 }
    states { Idle }
}

machine Auditor {
    tapes { history: Trace<Sub> }
    states { Idle }
}
"#;
        let core = elaborate_spec(spec).expect("elaborate trace spec");
        let err = emit_step_driver_sources(&core, Some("Auditor"))
            .expect_err("Trace tape must fail closed");
        assert!(
            matches!(err, StepDriverError::UnsupportedStepDriverType(_)),
            "expected UnsupportedStepDriverType for Trace, got: {err:?}"
        );
    }

    #[test]
    fn step_driver_rejects_cst_type_fail_closed() {
        let spec = r#"
pub struct Dummy { x: U64 }

machine ParserHost {
    tapes { tree: Cst<Dummy> }
    states { Idle }
}
"#;
        let core = elaborate_spec(spec).expect("elaborate cst spec");
        let err = emit_step_driver_sources(&core, Some("ParserHost"))
            .expect_err("Cst tape must fail closed");
        assert!(
            matches!(err, StepDriverError::UnsupportedStepDriverType(_)),
            "expected UnsupportedStepDriverType for Cst, got: {err:?}"
        );
    }

    #[test]
    fn step_driver_rejects_external_hooks_fail_closed() {
        let spec = r#"
effect Oracle {
    fn read(k: U64) -> U64;
}

machine Hooked [Oracle] {
    tapes { x: U64 }
    states { Idle, Done }
    rule fetch : Idle -> Done {
        x: n => Oracle::read(n)
    }
}
"#;
        let core = elaborate_spec(spec).expect("elaborate hooked spec");
        let err = emit_step_driver_sources(&core, Some("Hooked"))
            .expect_err("machine declaring hooks must fail closed");
        assert!(
            matches!(err, StepDriverError::UnsupportedStepDriverHooks(_)),
            "expected UnsupportedStepDriverHooks, got: {err:?}"
        );
    }

    #[test]
    fn step_driver_supports_nested_machine_instance_tapes() {
        let spec = r#"
machine Child {
    tapes { v: U64 }
    states { Ready, Done }
    rule inc(d: U64) -> U64 : Ready -> Done {
        v: x => x + d,
    } where { x + d }
}

machine Parent {
    tapes { child: Child, out: U64 }
    states { Init, Finished }
    rule drive(d: U64) -> U64 : Init -> Finished {
        child: c => next_c,
        out: _ => res,
    } where {
        let (next_c, res) = c.inc(d);
        res
    }
}
"#;
        let core = elaborate_spec(spec).expect("elaborate nested machine spec");
        let sources = emit_step_driver_sources(&core, Some("Parent"))
            .expect("nested machine-instance tape must be supported");
        assert!(sources.shim_rs.contains("impl Encode for spec::KUser_Child__Inst"));
        assert!(sources.shim_rs.contains("impl Encode for spec::KUser_Child__State"));
    }

    #[test]
    fn step_driver_rejects_transitive_hooked_const_mapping_and_struct_submachine() {
        let hooked_via_const = r#"
effect Oracle {
    fn read(k: U64) -> U64;
}

fn read_oracle(k: U64) -> U64 {
    Oracle::read(k)
}

const HOOKED_VAL: U64 = if false { read_oracle(1) } else { 0 };

machine Caller {
    tapes { v: U64 }
    states { Idle, Done }
    rule go : Idle -> Done {
        v: _ => HOOKED_VAL,
    }
}
"#;
        let core = elaborate_spec(hooked_via_const).expect("elaborate hooked const spec");
        let err = emit_step_driver_sources(&core, Some("Caller"))
            .expect_err("rule referencing const that calls hooked helper must fail closed");
        assert!(
            matches!(err, StepDriverError::UnsupportedStepDriverHooks(_)),
            "expected UnsupportedStepDriverHooks for hooked const, got: {err:?}"
        );

        let hooked_via_indirect_const = r#"
effect Oracle {
    fn read(k: U64) -> U64;
}

fn leaf(k: U64) -> U64 {
    Oracle::read(k)
}

fn wrapper(k: U64) -> U64 {
    leaf(k)
}

const INDIRECT_HOOKED: U64 = if false { wrapper(1) } else { 7 };

machine IndirectCaller {
    tapes { v: U64 }
    states { Idle, Done }
    rule go : Idle -> Done {
        v: _ => INDIRECT_HOOKED,
    }
}
"#;
        let core_indirect =
            elaborate_spec(hooked_via_indirect_const).expect("elaborate indirect hooked const");
        let err_indirect = emit_step_driver_sources(&core_indirect, Some("IndirectCaller"))
            .expect_err("rule referencing const -> fn -> fn -> hook must fail closed");
        assert!(
            matches!(err_indirect, StepDriverError::UnsupportedStepDriverHooks(_)),
            "expected UnsupportedStepDriverHooks for indirect hooked const, got: {err_indirect:?}"
        );

        let hooked_in_struct = r#"
effect Oracle {
    fn read(k: U64) -> U64;
}

machine HookedChild [Oracle] {
    tapes { x: U64 }
    states { Idle, Done }
    rule fetch : Idle -> Done {
        x: n => Oracle::read(n),
    }
}

struct Wrapper {
    inner: HookedChild,
}

machine Host {
    tapes { w: Wrapper }
    states { Idle }
}
"#;
        let core_struct = elaborate_spec(hooked_in_struct).expect("elaborate struct-wrapped hook");
        let err_struct = emit_step_driver_sources(&core_struct, Some("Host"))
            .expect_err("hooked submachine nested inside user struct must fail closed");
        assert!(
            matches!(err_struct, StepDriverError::UnsupportedStepDriverHooks(_)),
            "expected UnsupportedStepDriverHooks for struct-nested submachine, got: {err_struct:?}"
        );
    }

    #[test]
    fn step_driver_emits_hygienic_bindings_for_tape_map_and_variant_field_out() {
        let spec = r#"
pub enum Ev {
    Recorded { out: U64, map: Str },
}

pub machine ShadowCheck emits Ev {
    tapes {
        map: U64,
        other: Str,
    }
    states {
        Init,
        Done { out: U64 },
    }
    rule step_once : Init -> Done { out: m + 1 } {
        map: m => m + 1,
        other: s => s,
    } where {
        emit Ev::Recorded { out: m + 1, map: s };
    }
}
"#;
        let core = elaborate_spec(spec).expect("elaborate shadow check spec");
        let sources =
            emit_step_driver_sources(&core, Some("ShadowCheck")).expect("emit shadow check");
        assert!(sources.shim_rs.contains("fn decode_tapes_object(__map:"));
        assert!(sources.shim_rs.contains("let __tape_0 = match __map.get("));
        assert!(sources.shim_rs.contains("fn encode(&self, __out: &mut String)"));
        assert!(sources.shim_rs.contains("out: __f_"));
    }

    #[cfg(feature = "wasm-hooks")]
    #[test]
    fn step_driver_component_end_to_end_pooled_execution() {
        use kayo_hooks::ComponentVal;
        use kayo_hooks::step_driver_wit::{
            STEP_DRIVER_FN_DESCRIBE, STEP_DRIVER_FN_EXEC_DIGEST, STEP_DRIVER_FN_INIT,
            STEP_DRIVER_FN_RESUME, STEP_DRIVER_FN_STEP, STEP_DRIVER_INTERFACE,
        };

        let core = elaborate_spec(LEDGER_SPEC).expect("elaborate ledger spec");
        let artifact = build_step_driver_component(&core, Some("Ledger"))
            .expect("build step-driver Wasm component");
        assert_eq!(artifact.machine, "Ledger");
        assert!(!artifact.wasm_bytes.is_empty());

        let pool = GuestPoolConfig {
            max_instances: 4,
            max_memory_bytes: DEFAULT_STEP_DRIVER_MAX_MEMORY_BYTES,
            fallback_to_ondemand: true,
            fuel_per_call: DEFAULT_STEP_DRIVER_FUEL_PER_CALL,
        };
        let dispatcher = instantiate_step_driver_dispatcher(&artifact.wasm_bytes, pool)
            .expect("instantiate pooled step-driver dispatcher");
        assert!(
            dispatcher.uses_pooling_allocator(),
            "step-driver dispatcher must run on Wasmtime pooling allocator"
        );

        let call = |func: &str, args: &[ComponentVal]| -> ComponentVal {
            dispatcher
                .call_interface_func(
                    STEP_DRIVER_INTERFACE,
                    func,
                    args,
                    DEFAULT_STEP_DRIVER_FUEL_PER_CALL,
                    DEFAULT_STEP_DRIVER_MAX_MEMORY_BYTES,
                )
                .unwrap_or_else(|e| panic!("WIT call `{func}` failed: {e}"))
        };
        let unwrap_ok_str = |val: ComponentVal| -> String {
            match val {
                ComponentVal::Result(Ok(inner)) => match *inner {
                    ComponentVal::String(s) => s,
                    other => panic!("expected Ok(string), got {other:?}"),
                },
                other => panic!("expected Result::Ok, got {other:?}"),
            }
        };

        // 1. exec-digest
        let ComponentVal::String(digest) = call(STEP_DRIVER_FN_EXEC_DIGEST, &[]) else {
            panic!("exec-digest must return string");
        };
        assert_eq!(digest, artifact.exec_digest);

        // 2. describe
        let ComponentVal::String(described_str) = call(STEP_DRIVER_FN_DESCRIBE, &[]) else {
            panic!("describe must return string");
        };
        let described: JsonValue =
            serde_json::from_str(&described_str).expect("parse describe JSON");
        assert_eq!(described["machine"], "Ledger");
        assert_eq!(described["exec_digest"], artifact.exec_digest);

        // 3. init
        let init_payload = json!({
            "balances": ["map"],
            "pending": ["none"],
            "settled_count": ["u64", "0"],
        })
        .to_string();
        let state0_str = unwrap_ok_str(call(
            STEP_DRIVER_FN_INIT,
            &[ComponentVal::String(init_payload)],
        ));
        let state0: JsonValue = serde_json::from_str(&state0_str).expect("parse init state");
        assert_eq!(state0["state"], json!(["ctor", "Ledger", "Ready"]));

        // 4. step(input): deposit("alice", 1000) -> returns U256("1000") & emits Deposited
        let deposit_action = json!({
            "kind": "input",
            "rule": "deposit",
            "args": [["str", "alice"], ["u256", "1000"]],
        })
        .to_string();
        let step1_str = unwrap_ok_str(call(
            STEP_DRIVER_FN_STEP,
            &[
                ComponentVal::String(state0_str),
                ComponentVal::String(deposit_action),
            ],
        ));
        let step1: JsonValue = serde_json::from_str(&step1_str).expect("parse step1 JSON");
        assert_eq!(step1["status"], "stepped");
        assert_eq!(step1["fired_rule"], "deposit");
        assert_eq!(step1["returned"], json!(["u256", "1000"]));
        assert_eq!(
            step1["event"],
            json!(["ctor", "LedgerEvent", "Deposited", ["u256", "1000"]])
        );
        assert_eq!(
            step1["next_state"]["state"],
            json!(["ctor", "Ledger", "PendingSettle", ["str", "alice"]])
        );

        // 5. step(auto): settle -> updates Map<Str, U256>, emits Settled struct event
        let state1_str = step1["next_state"].to_string();
        let auto_action = json!({"kind": "auto"}).to_string();
        let step2_str = unwrap_ok_str(call(
            STEP_DRIVER_FN_STEP,
            &[
                ComponentVal::String(state1_str),
                ComponentVal::String(auto_action),
            ],
        ));
        let step2: JsonValue = serde_json::from_str(&step2_str).expect("parse step2 JSON");
        assert_eq!(step2["status"], "stepped");
        assert_eq!(step2["fired_rule"], "settle");
        assert_eq!(step2["returned"], JsonValue::Null);
        assert_eq!(
            step2["event"],
            json!([
                "ctor_struct",
                "LedgerEvent",
                "Settled",
                ["count", ["u64", "1"]],
                ["total", ["u256", "1000"]]
            ])
        );
        assert_eq!(
            step2["next_state"]["state"],
            json!(["ctor", "Ledger", "Settled"])
        );

        // 6. resume on settled state -> quiescent with 0 steps_run
        let state2_str = step2["next_state"].to_string();
        let resume_str = unwrap_ok_str(call(
            STEP_DRIVER_FN_RESUME,
            &[ComponentVal::String(state2_str), ComponentVal::U64(16)],
        ));
        let resume: JsonValue = serde_json::from_str(&resume_str).expect("parse resume JSON");
        assert_eq!(resume["status"], "quiescent");
        assert_eq!(resume["steps_run"], 0);
        assert_eq!(resume["fired_rules"], json!([]));
        assert_eq!(resume["events"], json!([]));

        // 7. resume from state1 (before settle) -> executes settle and hits quiescent
        let resume_from_pending_str = unwrap_ok_str(call(
            STEP_DRIVER_FN_RESUME,
            &[
                ComponentVal::String(step1["next_state"].to_string()),
                ComponentVal::U64(10),
            ],
        ));
        let resume_from_pending: JsonValue =
            serde_json::from_str(&resume_from_pending_str).expect("parse resume_from_pending");
        assert_eq!(resume_from_pending["status"], "quiescent");
        assert_eq!(resume_from_pending["steps_run"], 1);
        assert_eq!(resume_from_pending["fired_rules"], json!(["settle"]));
        assert_eq!(
            resume_from_pending["events"],
            json!([[
                "ctor_struct",
                "LedgerEvent",
                "Settled",
                ["count", ["u64", "1"]],
                ["total", ["u256", "1000"]]
            ]])
        );

        // 8. Cache determinism: second build returns byte-identical component.
        let artifact2 = build_step_driver_component(&core, Some("Ledger"))
            .expect("second cached build");
        assert_eq!(artifact2.component_digest, artifact.component_digest);
        assert_eq!(artifact2.wasm_bytes, artifact.wasm_bytes);
    }

    #[cfg(feature = "wasm-hooks")]
    #[test]
    fn step_driver_component_roundtrips_ieee754_bytes_nested_machine_and_resume_budget() {
        use kayo_hooks::ComponentVal;
        use kayo_hooks::step_driver_wit::{
            STEP_DRIVER_FN_INIT, STEP_DRIVER_FN_RESUME, STEP_DRIVER_FN_STEP, STEP_DRIVER_INTERFACE,
        };

        let spec = r#"
machine Child {
    tapes { v: U64 }
    states { Ready, Done }
    rule inc(d: U64) -> U64 : Ready -> Done {
        v: x => x + d,
    } where { x + d }
}

machine Rich {
    tapes {
        child: Child,
        ticks: U64,
        signed: Int,
        weight32: F32,
        weight64: F64,
        payload: Bytes,
        tags: Set<Str>,
        pair: (Bool, Result<U8, Str>),
    }
    states {
        Start,
        Counting,
        Halted,
    }

    rule trigger(d: U64) -> U64 : Start -> Counting {
        child: c => next_c,
        ticks: _ => 3,
    } where {
        let (next_c, res) = c.inc(d);
        res
    }

    rule tick : Counting -> Counting {
        ticks: n => n - 1,
    } where {
        requires n > 0;
    }

    rule finish : Counting -> Halted {
        ticks: 0 => 0,
    }
}
"#;
        let core = elaborate_spec(spec).expect("elaborate rich spec");
        let artifact = build_step_driver_component(&core, Some("Rich"))
            .expect("build rich step-driver component");
        let pool = GuestPoolConfig {
            max_instances: 4,
            max_memory_bytes: DEFAULT_STEP_DRIVER_MAX_MEMORY_BYTES,
            fallback_to_ondemand: true,
            fuel_per_call: DEFAULT_STEP_DRIVER_FUEL_PER_CALL,
        };
        let dispatcher = instantiate_step_driver_dispatcher(&artifact.wasm_bytes, pool)
            .expect("instantiate rich dispatcher");
        assert!(dispatcher.uses_pooling_allocator());

        let call_ok = |func: &str, args: &[ComponentVal]| -> JsonValue {
            let raw = dispatcher
                .call_interface_func(
                    STEP_DRIVER_INTERFACE,
                    func,
                    args,
                    DEFAULT_STEP_DRIVER_FUEL_PER_CALL,
                    DEFAULT_STEP_DRIVER_MAX_MEMORY_BYTES,
                )
                .unwrap_or_else(|e| panic!("WIT call `{func}` failed: {e}"));
            match raw {
                ComponentVal::Result(Ok(inner)) => match *inner {
                    ComponentVal::String(s) => {
                        serde_json::from_str(&s).expect("parse JSON response")
                    }
                    other => panic!("expected Ok(string), got {other:?}"),
                },
                other => panic!("expected Ok, got {other:?}"),
            }
        };

        // Initialize with negative zero F32 (0x80000000), -inf F64 (0xfff0000000000000),
        // negative unbounded Int, hex Bytes, Set, Tuple+Result, and nested Child__Inst.
        let init_json = json!({
            "child": [
                "struct",
                "Child__Inst",
                ["__state", ["ctor", "Child__State", "Ready"]],
                ["v", ["u64", "10"]]
            ],
            "ticks": ["u64", "0"],
            "signed": ["int", "-999999999999999999999"],
            "weight32": ["f32", "80000000"],
            "weight64": ["f64", "fff0000000000000"],
            "payload": ["bytes", "deadbeef"],
            "tags": ["set", ["str", "alpha"], ["str", "beta"]],
            "pair": ["tuple", ["bool", true], ["ok", ["u8", "7"]]]
        })
        .to_string();
        let state0 = call_ok(STEP_DRIVER_FN_INIT, &[ComponentVal::String(init_json)]);

        // Step input rule `trigger(5)` -> updates nested Child__Inst to Done with v=15, returns 15.
        let step1 = call_ok(
            STEP_DRIVER_FN_STEP,
            &[
                ComponentVal::String(state0.to_string()),
                ComponentVal::String(
                    json!({"kind": "input", "rule": "trigger", "args": [["u64", "5"]]}).to_string(),
                ),
            ],
        );
        assert_eq!(step1["status"], "stepped");
        assert_eq!(step1["returned"], json!(["u64", "15"]));
        let tapes1 = &step1["next_state"]["tapes"];
        let tapes1_str = tapes1.to_string();
        assert!(tapes1_str.contains("[\"f32\",\"80000000\"]"));
        assert!(tapes1_str.contains("[\"f64\",\"fff0000000000000\"]"));
        assert!(tapes1_str.contains("[\"bytes\",\"deadbeef\"]"));
        assert!(tapes1_str.contains("[\"int\",\"-999999999999999999999\"]"));
        assert!(tapes1_str.contains("[\"ctor\",\"Child__State\",\"Done\"]"));
        assert!(tapes1_str.contains("[\"v\",[\"u64\",\"15\"]]"));

        // Resume with budget=2 (needs 4 auto steps: 3 ticks + 1 finish) -> status="budget".
        let res_budget = call_ok(
            STEP_DRIVER_FN_RESUME,
            &[
                ComponentVal::String(step1["next_state"].to_string()),
                ComponentVal::U64(2),
            ],
        );
        assert_eq!(res_budget["status"], "budget");
        assert_eq!(res_budget["steps_run"], 2);
        assert_eq!(res_budget["fired_rules"], json!(["tick", "tick"]));

        // Resume remaining steps with budget=10 -> finishes in 2 more steps and hits quiescent.
        let res_done = call_ok(
            STEP_DRIVER_FN_RESUME,
            &[
                ComponentVal::String(res_budget["next_state"].to_string()),
                ComponentVal::U64(10),
            ],
        );
        assert_eq!(res_done["status"], "quiescent");
        assert_eq!(res_done["steps_run"], 2);
        assert_eq!(res_done["fired_rules"], json!(["tick", "finish"]));
        assert_eq!(
            res_done["next_state"]["state"],
            json!(["ctor", "Rich", "Halted"])
        );
    }

    #[cfg(feature = "wasm-hooks")]
    #[test]
    fn step_driver_component_hygiene_resume_budget_no_speculative_step_and_depth_cap() {
        use kayo_hooks::ComponentVal;
        use kayo_hooks::step_driver_wit::{
            STEP_DRIVER_FN_INIT, STEP_DRIVER_FN_RESUME, STEP_DRIVER_FN_STEP, STEP_DRIVER_INTERFACE,
        };

        // Covers H1 (tape named `map`), H2 (struct-variant field named `out`), H3 (`resume(0)`
        // and `resume(1)` right before a refusing 2nd step), and M1 (deeply nested JSON > 256).
        let spec = r#"
pub enum ShadowEv {
    Emitted { out: U64 },
}

pub machine BudgetAndHygiene emits ShadowEv {
    tapes {
        map: U64,
        denom: U64,
    }
    states {
        Step0,
        Step1 { out: U64 },
        Exploded,
    }

    rule first : Step0 -> Step1 { out: m + 1 } {
        map: m => m + 1,
        denom: d => d,
    } where {
        emit ShadowEv::Emitted { out: m + 1 };
    }

    rule explode : Step1 { out } -> Exploded {
        map: _ => out / denom,
        denom: d => d,
    }
}
"#;
        let core = elaborate_spec(spec).expect("elaborate budget/hygiene spec");
        let artifact = build_step_driver_component(&core, Some("BudgetAndHygiene"))
            .expect("build budget/hygiene component");
        let pool = GuestPoolConfig {
            max_instances: 4,
            max_memory_bytes: DEFAULT_STEP_DRIVER_MAX_MEMORY_BYTES,
            fallback_to_ondemand: true,
            fuel_per_call: DEFAULT_STEP_DRIVER_FUEL_PER_CALL,
        };
        let dispatcher = instantiate_step_driver_dispatcher(&artifact.wasm_bytes, pool)
            .expect("instantiate budget/hygiene dispatcher");
        assert!(dispatcher.uses_pooling_allocator());

        let call_raw = |func: &str, args: &[ComponentVal]| -> ComponentVal {
            dispatcher
                .call_interface_func(
                    STEP_DRIVER_INTERFACE,
                    func,
                    args,
                    DEFAULT_STEP_DRIVER_FUEL_PER_CALL,
                    DEFAULT_STEP_DRIVER_MAX_MEMORY_BYTES,
                )
                .unwrap_or_else(|e| panic!("WIT call `{func}` failed: {e}"))
        };
        let unwrap_ok_json = |val: ComponentVal| -> JsonValue {
            match val {
                ComponentVal::Result(Ok(inner)) => match *inner {
                    ComponentVal::String(s) => serde_json::from_str(&s).expect("parse JSON"),
                    other => panic!("expected Ok(string), got {other:?}"),
                },
                other => panic!("expected Ok, got {other:?}"),
            }
        };

        // Init with tape `map = 41`, `denom = 0` (so step 2 would refuse with div-by-zero).
        let init_payload = json!({
            "map": ["u64", "41"],
            "denom": ["u64", "0"],
        })
        .to_string();
        let state0 = unwrap_ok_json(call_raw(
            STEP_DRIVER_FN_INIT,
            &[ComponentVal::String(init_payload)],
        ));
        assert_eq!(state0["state"], json!(["ctor", "BudgetAndHygiene", "Step0"]));

        // H3a: `resume(state0, 0)` runs zero steps and returns status="budget".
        let res0 = unwrap_ok_json(call_raw(
            STEP_DRIVER_FN_RESUME,
            &[ComponentVal::String(state0.to_string()), ComponentVal::U64(0)],
        ));
        assert_eq!(res0["status"], "budget");
        assert_eq!(res0["steps_run"], 0);
        assert_eq!(res0["fired_rules"], json!([]));
        assert_eq!(res0["next_state"], state0);

        // H3b: `resume(state0, 1)` runs `first` and stops BEFORE speculative step 2 (`explode`),
        // returning status="budget" (NOT Err("refused:...")).
        let res1 = unwrap_ok_json(call_raw(
            STEP_DRIVER_FN_RESUME,
            &[ComponentVal::String(state0.to_string()), ComponentVal::U64(1)],
        ));
        assert_eq!(res1["status"], "budget");
        assert_eq!(res1["steps_run"], 1);
        assert_eq!(res1["fired_rules"], json!(["first"]));
        assert_eq!(
            res1["events"],
            json!([["ctor_struct", "ShadowEv", "Emitted", ["out", ["u64", "42"]]]])
        );
        assert_eq!(
            res1["next_state"]["state"],
            json!([
                "ctor_struct",
                "BudgetAndHygiene",
                "Step1",
                ["out", ["u64", "42"]]
            ])
        );

        // Confirm step 2 genuinely refuses when actually executed.
        let step2_raw = call_raw(
            STEP_DRIVER_FN_STEP,
            &[
                ComponentVal::String(res1["next_state"].to_string()),
                ComponentVal::String(json!({"kind": "auto"}).to_string()),
            ],
        );
        assert!(
            matches!(step2_raw, ComponentVal::Result(Err(_))),
            "expected step 2 (`out / 0`) to return Result::Err, got {step2_raw:?}"
        );

        // M1: deeply nested JSON object (> 256 levels) returns clean WIT Result::Err, not a trap.
        let mut deep = String::new();
        for _ in 0..300 {
            deep.push_str("{\"a\":");
        }
        deep.push_str("null");
        for _ in 0..300 {
            deep.push('}');
        }
        let deep_res = call_raw(STEP_DRIVER_FN_INIT, &[ComponentVal::String(deep)]);
        assert!(
            matches!(deep_res, ComponentVal::Result(Err(_))),
            "deeply nested JSON must return clean WIT Err, got {deep_res:?}"
        );
    }
}
