//! Unified Core Wasm 2.0 + WebAssembly Component Model `.wast` oracle powered by `wast 263` + `wasmtime 51`.
//!
//! Executes arbitrary Core and Component `.wast` scripts live on `wasmtime` (including multi-module
//! and multi-component `(register ...)`, `externref`/`funcref`, `tail-call`, `bulk-memory`,
//! `multi-value`, `"iface#func"` sub-instance exports, and per-component store poisoning on traps),
//! returning one canonical [`WastActionOutcome`] per executable script action (`invoke`,
//! `assert_return`, `assert_trap`).

use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, Mutex};

use wasmtime::component::types::{ComponentExtern, ComponentItem};
use wasmtime::component::{
    Component, ComponentExportIndex, Linker as CompLinker, LinkerInstance, Type as CompType,
    Val as CompVal,
};
use wasmtime::{Engine, ExternRef, Linker as CoreLinker, Module, Store, Val as CoreVal};
use wast::component::WastVal;
use wast::core::{AbstractHeapType, HeapType, WastArgCore};
use wast::parser::{self, ParseBuffer};
use wast::{QuoteWat, Wast, WastArg, WastDirective, WastExecute, WastInvoke, Wat};

use crate::HookError;
use crate::guest::{
    DEFAULT_FUEL_PER_CALL, DEFAULT_MAX_COMPONENT_INSTANCES, DEFAULT_MAX_TABLES, canonicalize_nan32,
    canonicalize_nan64,
};
use crate::wasm_limits::{GuestLimits, classify_wasmtime_error};
use crate::wasm_profile::WasmProfile;

// Core modules linked by a script share a store. Allow two tables per
// instance across the script, retaining the per-module table cap.
const SCRIPT_TABLES: usize = 2 * DEFAULT_MAX_COMPONENT_INSTANCES;

/// Fuel granted to every store before each executing directive (instantiation, `invoke`, or
/// assertion), so a non-terminating guest exhausts its fuel instead of hanging the oracle.
/// Exhaustion is a host limit ([`HookError::GuestResourceExhausted`]), never a WAST trap.
pub const WAST_ACTION_FUEL: u64 = 100 * DEFAULT_FUEL_PER_CALL;

struct OracleStoreState {
    limits: GuestLimits,
}

fn refuel<T>(store: &mut Store<T>) -> Result<(), HookError> {
    store
        .set_fuel(WAST_ACTION_FUEL)
        .map_err(|e| HookError::Host(format!("set oracle fuel: {e}")))
}

fn new_oracle_store(engine: &Engine, tables: usize) -> Result<Store<OracleStoreState>, HookError> {
    let limits = GuestLimits::script(tables);
    let mut store = Store::try_new(engine, OracleStoreState { limits })
        .map_err(|e| classify_wasmtime_error(&e))?;
    store.limiter(|state| &mut state.limits);
    refuel(&mut store)?;
    Ok(store)
}

fn check_module_tables(module: &Module) -> Result<(), HookError> {
    if module.resources_required().num_tables as usize > DEFAULT_MAX_TABLES {
        return Err(HookError::GuestResourceExhausted(
            "core module table limit exceeded".into(),
        ));
    }
    Ok(())
}

/// Canonical value produced by `wasmtime 51` for a Core Wasm or Component Model `.wast` action.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WastOracleVal {
    /// Core `i32` (raw 32-bit pattern).
    I32(u32),
    /// Core `i64` (raw 64-bit pattern).
    I64(u64),
    /// Core `f32` (raw IEEE-754 bit pattern).
    F32(u32),
    /// Core `f64` (raw IEEE-754 bit pattern).
    F64(u64),
    /// Core `funcref` (`false` = null, `true` = non-null).
    FuncRef(bool),
    /// Core `externref` (`None` = null, `Some(host_id)` = non-null).
    ExternRef(Option<u32>),
    /// Component `bool`.
    CBool(bool),
    /// Component `s8`.
    CS8(i8),
    /// Component `u8`.
    CU8(u8),
    /// Component `s16`.
    CS16(i16),
    /// Component `u16`.
    CU16(u16),
    /// Component `s32`.
    CS32(i32),
    /// Component `u32`.
    CU32(u32),
    /// Component `s64`.
    CS64(i64),
    /// Component `u64`.
    CU64(u64),
    /// Component `f32` bits; a NaN is always [`crate::guest::CANONICAL_NAN32_BITS`].
    CF32(u32),
    /// Component `f64` bits; a NaN is always [`crate::guest::CANONICAL_NAN64_BITS`].
    CF64(u64),
    /// Component `char` Unicode scalar value.
    CChar(u32),
    /// Component UTF-8 `string`.
    CString(String),
    /// Component `list<T>`.
    CList(Vec<Self>),
    /// Component `record { field: val, ... }`.
    CRecord(Vec<(String, Self)>),
    /// Component `tuple<...>`.
    CTuple(Vec<Self>),
    /// Component `variant` case + optional payload.
    CVariant(String, Option<Box<Self>>),
    /// Component `enum` case name.
    CEnum(String),
    /// Component `option<T>`.
    COption(Option<Box<Self>>),
    /// Component `result<T, E>`.
    CResult(Result<Option<Box<Self>>, Option<Box<Self>>>),
    /// Component `flags` set of active flag names.
    CFlags(Vec<String>),
}

/// Outcome of a single executable `.wast` action (`invoke`, `assert_return`, or `assert_trap`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WastActionOutcome {
    /// Action returned cleanly with these values.
    Return(Vec<WastOracleVal>),
    /// Action trapped cleanly (expected by `assert_trap`).
    Trap,
}

enum ActiveInst {
    Core(wasmtime::Instance),
    Component(usize),
}

struct CompSlot {
    component: Component,
    store: Arc<Mutex<Store<OracleStoreState>>>,
    inst: wasmtime::component::Instance,
}

/// Runs a Core Wasm or WebAssembly Component Model `.wast` script live on `wasmtime 51`,
/// returning one [`WastActionOutcome`] per `invoke`, `assert_return`, or `assert_trap` directive.
///
/// The engine uses [`WasmProfile::COMPONENT`], so the oracle accepts exactly the Wasm features
/// that [`crate::validate_core_module`] accepts.
///
/// # Errors
///
/// Returns [`HookError::GuestResourceExhausted`] on host limits, and [`HookError::Host`] for
/// invalid scripts, unsupported directives, and invocations whose arguments do not match the
/// callee signature. Only guest traps ([`HookError::GuestTrap`]) become
/// [`WastActionOutcome::Trap`].
#[expect(clippy::too_many_lines)]
pub fn run_wast_script_oracle(source: &str) -> Result<Vec<WastActionOutcome>, HookError> {
    let buf = ParseBuffer::new(source)
        .map_err(|e| HookError::Host(format!("wast lex error: {e}")))?;
    let wast = parser::parse::<Wast<'_>>(&buf)
        .map_err(|e| HookError::Host(format!("wast parse error: {e}")))?;

    let engine = WasmProfile::COMPONENT.engine()?;
    let mut core_store = new_oracle_store(&engine, SCRIPT_TABLES)?;
    let mut core_linker: CoreLinker<OracleStoreState> = CoreLinker::new(&engine);
    let mut registered_core: BTreeMap<String, wasmtime::Instance> = BTreeMap::new();
    let mut comp_linker: CompLinker<OracleStoreState> = CompLinker::new(&engine);

    let mut comp_slots: Vec<CompSlot> = Vec::new();
    let mut registered_comps: BTreeMap<String, usize> = BTreeMap::new();
    let mut active: Option<ActiveInst> = None;
    let mut named: HashMap<String, ActiveInst> = HashMap::new();
    let mut outcomes: Vec<WastActionOutcome> = Vec::new();

    for directive in wast.directives {
        match directive {
            WastDirective::Module(mut qwat) => {
                let is_comp = matches!(
                    qwat,
                    QuoteWat::Wat(Wat::Component(_)) | QuoteWat::QuoteComponent(..)
                );
                let id = qwat.name().map(|n| n.name().to_owned());
                let bytes = qwat
                    .encode()
                    .map_err(|e| HookError::Host(format!("wast encode error: {e}")))?;

                if is_comp {
                    let comp = Component::new(&engine, &bytes)
                        .map_err(|e| HookError::Host(format!("component compile: {e}")))?;
                    let mut store = new_oracle_store(&engine, DEFAULT_MAX_TABLES)?;
                    let inst = comp_linker
                        .instantiate(&mut store, &comp)
                        .map_err(|e| classify_wasmtime_error(&e))?;
                    let slot_idx = comp_slots.len();
                    comp_slots.push(CompSlot {
                        component: comp,
                        store: Arc::new(Mutex::new(store)),
                        inst,
                    });
                    if let Some(name) = id {
                        named.insert(name, ActiveInst::Component(slot_idx));
                    }
                    active = Some(ActiveInst::Component(slot_idx));
                } else {
                    let module = Module::new(&engine, &bytes)
                        .map_err(|e| HookError::Host(format!("core module compile: {e}")))?;
                    check_module_tables(&module)?;
                    // Wasmtime retains anonymous instances until the store is dropped.
                    if active.is_some()
                        && registered_core.is_empty()
                        && !named
                            .values()
                            .any(|inst| matches!(inst, ActiveInst::Core(_)))
                    {
                        core_store = new_oracle_store(&engine, SCRIPT_TABLES)?;
                    }
                    refuel(&mut core_store)?;
                    let inst = core_linker
                        .instantiate(&mut core_store, &module)
                        .map_err(|e| classify_wasmtime_error(&e))?;
                    if let Some(name) = id {
                        named.insert(name, ActiveInst::Core(inst));
                    }
                    active = Some(ActiveInst::Core(inst));
                }
            }
            WastDirective::Register { name, module, .. } => {
                let target = resolve_inst(active.as_ref(), &named, module.map(|id| id.name()))?;
                match target {
                    ActiveInst::Core(inst) => {
                        let inst = *inst;
                        if registered_core.insert(name.to_owned(), inst).is_some() {
                            core_linker = CoreLinker::new(&engine);
                            for (key, &instance) in &registered_core {
                                core_linker
                                    .instance(&mut core_store, key, instance)
                                    .map_err(|e| HookError::Host(format!("core register: {e}")))?;
                            }
                        } else {
                            core_linker
                                .instance(&mut core_store, name, inst)
                                .map_err(|e| HookError::Host(format!("core register: {e}")))?;
                        }
                    }
                    ActiveInst::Component(slot_idx) => {
                        let slot_idx = *slot_idx;
                        if registered_comps.insert(name.to_owned(), slot_idx).is_some() {
                            comp_linker = CompLinker::new(&engine);
                            for (reg_name, &reg_idx) in &registered_comps {
                                register_component(
                                    &engine,
                                    &mut comp_linker,
                                    reg_name,
                                    &comp_slots[reg_idx],
                                )?;
                            }
                        } else {
                            register_component(&engine, &mut comp_linker, name, &comp_slots[slot_idx])?;
                        }
                    }
                }
            }
            WastDirective::Invoke(inv) => {
                let outcome =
                    run_invoke(active.as_ref(), &named, &mut core_store, &comp_slots, &inv)?;
                outcomes.push(outcome);
            }
            WastDirective::AssertReturn { exec, .. } | WastDirective::AssertTrap { exec, .. } => {
                let outcome = run_execute(
                    &engine,
                    &core_linker,
                    &comp_linker,
                    active.as_ref(),
                    &named,
                    &mut core_store,
                    &comp_slots,
                    exec,
                )?;
                outcomes.push(outcome);
            }
            other => {
                return Err(HookError::Host(format!(
                    "unsupported WAST directive: {other:?}"
                )));
            }
        }
    }

    Ok(outcomes)
}

fn resolve_inst<'a>(
    active: Option<&'a ActiveInst>,
    named: &'a HashMap<String, ActiveInst>,
    id: Option<&str>,
) -> Result<&'a ActiveInst, HookError> {
    match id {
        Some(name) => named
            .get(name)
            .ok_or_else(|| HookError::Host(format!("unknown instance `${name}`"))),
        None => active.ok_or_else(|| {
            HookError::Host("no active module or component instance".to_owned())
        }),
    }
}

fn register_component(
    engine: &Engine,
    comp_linker: &mut CompLinker<OracleStoreState>,
    name: &str,
    slot: &CompSlot,
) -> Result<(), HookError> {
    let comp_ty = slot.component.component_type();
    let mut linker_inst = comp_linker
        .instance(name)
        .map_err(|e| HookError::Host(format!("linker instance `{name}`: {e}")))?;
    let mut guard = slot
        .store
        .try_lock()
        .map_err(|_| HookError::Host("registered component store locked".to_owned()))?;
    register_component_exports(
        engine,
        &mut guard,
        &slot.store,
        &slot.inst,
        None,
        comp_ty.exports(engine),
        &mut linker_inst,
    )
}

fn register_component_exports<'a>(
    engine: &'a Engine,
    store: &mut Store<OracleStoreState>,
    store_arc: &Arc<Mutex<Store<OracleStoreState>>>,
    inst: &wasmtime::component::Instance,
    parent_export: Option<&ComponentExportIndex>,
    exports: impl Iterator<Item = (&'a str, ComponentExtern<'a>)>,
    linker_inst: &mut LinkerInstance<'_, OracleStoreState>,
) -> Result<(), HookError> {
    for (export_name, ext) in exports {
        match ext.ty {
            ComponentItem::ComponentFunc(_) => {
                let export_idx = inst
                    .get_export_index(&mut *store, parent_export, export_name)
                    .ok_or_else(|| {
                        HookError::Host(format!("component export func `{export_name}` missing"))
                    })?;
                let func = inst
                    .get_func(&mut *store, export_idx)
                    .ok_or_else(|| {
                        HookError::Host(format!("component export `{export_name}` not a func"))
                    })?;
                let target_store = Arc::clone(store_arc);
                linker_inst
                    .func_new(export_name, move |_cx, _ty, params, results| {
                        let mut guard = target_store.try_lock().map_err(|_| {
                            wasmtime::format_err!("cannot reenter registered component instance")
                        })?;
                        guard.set_fuel(WAST_ACTION_FUEL)?;
                        func.call(&mut *guard, params, results)
                    })
                    .map_err(|e| HookError::Host(format!("link func `{export_name}`: {e}")))?;
            }
            ComponentItem::ComponentInstance(sub_ty) => {
                let export_idx = inst
                    .get_export_index(&mut *store, parent_export, export_name)
                    .ok_or_else(|| {
                        HookError::Host(format!(
                            "component export instance `{export_name}` missing"
                        ))
                    })?;
                let mut sub_linker = linker_inst
                    .instance(export_name)
                    .map_err(|e| HookError::Host(format!("sub instance `{export_name}`: {e}")))?;
                register_component_exports(
                    engine,
                    store,
                    store_arc,
                    inst,
                    Some(&export_idx),
                    sub_ty.exports(engine),
                    &mut sub_linker,
                )?;
            }
            ComponentItem::Module(_) => {
                let export_idx = inst
                    .get_export_index(&mut *store, parent_export, export_name)
                    .ok_or_else(|| {
                        HookError::Host(format!("component export module `{export_name}` missing"))
                    })?;
                let module = inst
                    .get_module(&mut *store, export_idx)
                    .ok_or_else(|| {
                        HookError::Host(format!("component export `{export_name}` not a module"))
                    })?;
                linker_inst
                    .module(export_name, &module)
                    .map_err(|e| HookError::Host(format!("link module `{export_name}`: {e}")))?;
            }
            ComponentItem::Resource(_) => {
                let export_idx = inst
                    .get_export_index(&mut *store, parent_export, export_name)
                    .ok_or_else(|| {
                        HookError::Host(format!(
                            "component export resource `{export_name}` missing"
                        ))
                    })?;
                let res_ty = inst
                    .get_resource(&mut *store, export_idx)
                    .ok_or_else(|| {
                        HookError::Host(format!(
                            "component export `{export_name}` not a resource"
                        ))
                    })?;
                linker_inst
                    .resource(export_name, res_ty, |_, _| Ok(()))
                    .map_err(|e| HookError::Host(format!("link resource `{export_name}`: {e}")))?;
            }
            ComponentItem::Type(_) | ComponentItem::Component(_) | ComponentItem::CoreFunc(_) => {}
        }
    }
    Ok(())
}

mod inline;

/// Maps a failed action to [`WastActionOutcome::Trap`] only when [`classify_wasmtime_error`]
/// reports a guest trap; host errors and resource limits stay oracle errors.
fn action_failure(err: &wasmtime::Error) -> Result<WastActionOutcome, HookError> {
    match classify_wasmtime_error(err) {
        HookError::GuestTrap(_) => Ok(WastActionOutcome::Trap),
        other => Err(other),
    }
}

/// Checks invocation arguments against the callee's parameter types before the call, so a
/// mistyped `.wast` argument is a [`HookError::Host`] instead of a Wasmtime error that could be
/// mistaken for a trap.
fn check_comp_args(
    name: &str,
    params: &[(String, CompType)],
    args: &[CompVal],
) -> Result<(), HookError> {
    if params.len() != args.len() {
        return Err(HookError::Host(format!(
            "invoke `{name}`: expected {} argument(s), got {}",
            params.len(),
            args.len()
        )));
    }
    for (idx, ((param, ty), arg)) in params.iter().zip(args).enumerate() {
        if !comp_val_has_type(arg, ty) {
            return Err(HookError::Host(format!(
                "invoke `{name}`: argument {idx} (`{param}`) does not have the parameter type \
                 {ty:?}"
            )));
        }
    }
    Ok(())
}

fn comp_opt_has_type(val: Option<&CompVal>, ty: Option<CompType>) -> bool {
    match (val, ty) {
        (None, None) => true,
        (Some(v), Some(t)) => comp_val_has_type(v, &t),
        _ => false,
    }
}

fn comp_val_has_type(val: &CompVal, ty: &CompType) -> bool {
    match (val, ty) {
        (CompVal::Bool(_), CompType::Bool)
        | (CompVal::S8(_), CompType::S8)
        | (CompVal::U8(_), CompType::U8)
        | (CompVal::S16(_), CompType::S16)
        | (CompVal::U16(_), CompType::U16)
        | (CompVal::S32(_), CompType::S32)
        | (CompVal::U32(_), CompType::U32)
        | (CompVal::S64(_), CompType::S64)
        | (CompVal::U64(_), CompType::U64)
        | (CompVal::Float32(_), CompType::Float32)
        | (CompVal::Float64(_), CompType::Float64)
        | (CompVal::Char(_), CompType::Char)
        | (CompVal::String(_), CompType::String) => true,
        (CompVal::List(xs), CompType::List(l)) => {
            let elem = l.ty();
            xs.iter().all(|x| comp_val_has_type(x, &elem))
        }
        (CompVal::Record(fs), CompType::Record(r)) => {
            let fields: Vec<_> = r.fields().collect();
            fs.len() == fields.len()
                && fs
                    .iter()
                    .zip(&fields)
                    .all(|((k, v), f)| k == f.name && comp_val_has_type(v, &f.ty))
        }
        (CompVal::Tuple(xs), CompType::Tuple(t)) => {
            let tys: Vec<_> = t.types().collect();
            xs.len() == tys.len() && xs.iter().zip(&tys).all(|(x, t)| comp_val_has_type(x, t))
        }
        (CompVal::Variant(case, payload), CompType::Variant(v)) => v
            .cases()
            .find(|c| c.name == case)
            .is_some_and(|c| comp_opt_has_type(payload.as_deref(), c.ty)),
        (CompVal::Enum(case), CompType::Enum(e)) => e.names().any(|n| n == case),
        (CompVal::Option(inner), CompType::Option(o)) => {
            inner.as_deref().is_none_or(|v| comp_val_has_type(v, &o.ty()))
        }
        (CompVal::Result(res), CompType::Result(r)) => match res {
            Ok(v) => comp_opt_has_type(v.as_deref(), r.ok()),
            Err(v) => comp_opt_has_type(v.as_deref(), r.err()),
        },
        (CompVal::Flags(fs), CompType::Flags(f)) => {
            fs.iter().all(|flag| f.names().any(|n| n == flag))
        }
        _ => false,
    }
}

#[expect(clippy::too_many_arguments)]
fn run_execute(
    engine: &Engine,
    core_linker: &CoreLinker<OracleStoreState>,
    comp_linker: &CompLinker<OracleStoreState>,
    active: Option<&ActiveInst>,
    named: &HashMap<String, ActiveInst>,
    core_store: &mut Store<OracleStoreState>,
    comp_slots: &[CompSlot],
    exec: WastExecute<'_>,
) -> Result<WastActionOutcome, HookError> {
    match exec {
        WastExecute::Invoke(inv) => run_invoke(active, named, core_store, comp_slots, &inv),
        WastExecute::Wat(mut wat) => {
            let is_comp = matches!(wat, Wat::Component(_));
            let bytes = wat
                .encode()
                .map_err(|e| HookError::Host(format!("wat encode: {e}")))?;
            if is_comp {
                let comp = Component::new(engine, &bytes)
                    .map_err(|e| HookError::Host(format!("component compile: {e}")))?;
                let mut store = new_oracle_store(engine, DEFAULT_MAX_TABLES)?;
                if let Err(err) = comp_linker.instantiate(&mut store, &comp) {
                    return action_failure(&err);
                }
            } else {
                let module = Module::new(engine, &bytes)
                    .map_err(|e| HookError::Host(format!("module compile: {e}")))?;
                check_module_tables(&module)?;
                refuel(core_store)?;
                if let Err(err) = inline::instantiate(engine, core_linker, core_store, &module) {
                    return action_failure(&err);
                }
            }
            Ok(WastActionOutcome::Return(Vec::new()))
        }
        WastExecute::Get { module, global, .. } => {
            let target = resolve_inst(active, named, module.map(|id| id.name()))?;
            match target {
                ActiveInst::Core(inst) => {
                    let g = inst
                        .get_global(&mut *core_store, global)
                        .ok_or_else(|| HookError::Host(format!("global `{global}` missing")))?;
                    let val = g.get(&mut *core_store);
                    Ok(WastActionOutcome::Return(vec![core_val_to_oracle(
                        &val,
                        core_store,
                    )?]))
                }
                ActiveInst::Component(_) => Err(HookError::Host(
                    "cannot `(get ...)` a global on a component".to_owned(),
                )),
            }
        }
    }
}

fn run_invoke(
    active: Option<&ActiveInst>,
    named: &HashMap<String, ActiveInst>,
    core_store: &mut Store<OracleStoreState>,
    comp_slots: &[CompSlot],
    inv: &WastInvoke<'_>,
) -> Result<WastActionOutcome, HookError> {
    let target = resolve_inst(active, named, inv.module.map(|id| id.name()))?;
    match target {
        ActiveInst::Core(inst) => {
            let func = inst
                .get_func(&mut *core_store, inv.name)
                .ok_or_else(|| {
                    HookError::Host(format!("core export func `{}` not found", inv.name))
                })?;
            let args: Vec<CoreVal> = inv
                .args
                .iter()
                .map(|arg| wast_arg_to_core(core_store, arg))
                .collect::<Result<_, _>>()?;
            let mut results = vec![CoreVal::I32(0); func.ty(&*core_store).results().len()];
            refuel(core_store)?;
            let call = func.call(&mut *core_store, &args, &mut results);
            if let Err(err) = call {
                return action_failure(&err);
            }
            let vals = results
                .iter()
                .map(|v| core_val_to_oracle(v, core_store))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(WastActionOutcome::Return(vals))
        }
        ActiveInst::Component(slot_idx) => {
            let slot = &comp_slots[*slot_idx];
            let mut store = slot
                .store
                .try_lock()
                .map_err(|_| HookError::Host("component store locked".to_owned()))?;
            let func = lookup_comp_func(&slot.inst, &mut store, inv.name)?;
            let args: Vec<CompVal> = inv
                .args
                .iter()
                .map(wast_arg_to_comp)
                .collect::<Result<_, _>>()?;
            let fn_ty = func.ty(&*store);
            let params: Vec<(String, CompType)> =
                fn_ty.params().map(|(n, t)| (n.to_owned(), t)).collect();
            check_comp_args(inv.name, &params, &args)?;
            let mut results = vec![CompVal::Bool(false); fn_ty.results().len()];
            refuel(&mut *store)?;
            let call = func.call(&mut *store, &args, &mut results);
            drop(store);
            if let Err(err) = call {
                return action_failure(&err);
            }
            let vals = results
                .iter()
                .map(comp_val_to_oracle)
                .collect::<Result<Vec<_>, _>>()?;
            Ok(WastActionOutcome::Return(vals))
        }
    }
}

fn lookup_comp_func(
    inst: &wasmtime::component::Instance,
    store: &mut Store<OracleStoreState>,
    name: &str,
) -> Result<wasmtime::component::Func, HookError> {
    if let Some(f) = inst.get_func(&mut *store, name) {
        return Ok(f);
    }
    if let Some((iface, func_name)) = name.split_once('#') {
        let iface_idx = inst
            .get_export_index(&mut *store, None, iface)
            .ok_or_else(|| {
                HookError::Host(format!("component export instance `{iface}` not found"))
            })?;
        let func_idx = inst
            .get_export_index(&mut *store, Some(&iface_idx), func_name)
            .ok_or_else(|| {
                HookError::Host(format!(
                    "component export func `{func_name}` in `{iface}` not found"
                ))
            })?;
        return inst.get_func(&mut *store, func_idx).ok_or_else(|| {
            HookError::Host(format!("export `{name}` is not a component function"))
        });
    }
    Err(HookError::Host(format!(
        "component export func `{name}` not found"
    )))
}

fn wast_arg_to_core(core_store: &mut Store<OracleStoreState>, arg: &WastArg<'_>) -> Result<CoreVal, HookError> {
    match arg {
        WastArg::Core(c) => match c {
            WastArgCore::I32(n) => Ok(CoreVal::I32(*n)),
            WastArgCore::I64(n) => Ok(CoreVal::I64(*n)),
            WastArgCore::F32(f) => Ok(CoreVal::F32(f.bits)),
            WastArgCore::F64(f) => Ok(CoreVal::F64(f.bits)),
            WastArgCore::RefNull(HeapType::Abstract {
                ty: AbstractHeapType::Func,
                ..
            }) => Ok(CoreVal::FuncRef(None)),
            WastArgCore::RefNull(HeapType::Abstract {
                ty: AbstractHeapType::Extern,
                ..
            }) => Ok(CoreVal::ExternRef(None)),
            WastArgCore::RefExtern(n) => {
                let eref = ExternRef::new(core_store, *n)
                    .map_err(|e| HookError::Host(format!("externref alloc: {e}")))?;
                Ok(CoreVal::ExternRef(Some(eref)))
            }
            other => Err(HookError::Host(format!(
                "unsupported core WAST arg: {other:?}"
            ))),
        },
        WastArg::Component(v) => Err(HookError::Host(format!(
            "unexpected component arg in core invoke: {v:?}"
        ))),
        _ => Err(HookError::Host("unsupported WAST arg".to_owned())),
    }
}

fn wast_arg_to_comp(arg: &WastArg<'_>) -> Result<CompVal, HookError> {
    match arg {
        WastArg::Component(v) => wast_val_to_comp(v),
        WastArg::Core(WastArgCore::F32(f)) => {
            Ok(CompVal::Float32(f32::from_bits(canonicalize_nan32(f.bits))))
        }
        WastArg::Core(WastArgCore::F64(f)) => {
            Ok(CompVal::Float64(f64::from_bits(canonicalize_nan64(f.bits))))
        }
        WastArg::Core(c) => Err(HookError::Host(format!(
            "unexpected core arg in component invoke: {c:?}"
        ))),
        _ => Err(HookError::Host("unsupported WAST arg".to_owned())),
    }
}

fn wast_val_to_comp(v: &WastVal<'_>) -> Result<CompVal, HookError> {
    Ok(match v {
        WastVal::Bool(b) => CompVal::Bool(*b),
        WastVal::U8(n) => CompVal::U8(*n),
        WastVal::S8(n) => CompVal::S8(*n),
        WastVal::U16(n) => CompVal::U16(*n),
        WastVal::S16(n) => CompVal::S16(*n),
        WastVal::U32(n) => CompVal::U32(*n),
        WastVal::S32(n) => CompVal::S32(*n),
        WastVal::U64(n) => CompVal::U64(*n),
        WastVal::S64(n) => CompVal::S64(*n),
        WastVal::F32(f) => CompVal::Float32(f32::from_bits(canonicalize_nan32(f.bits))),
        WastVal::F64(f) => CompVal::Float64(f64::from_bits(canonicalize_nan64(f.bits))),
        WastVal::Char(c) => CompVal::Char(*c),
        WastVal::String(s) => CompVal::String((*s).to_owned()),
        WastVal::List(xs) => {
            CompVal::List(xs.iter().map(wast_val_to_comp).collect::<Result<_, _>>()?)
        }
        WastVal::Record(fs) => CompVal::Record(
            fs.iter()
                .map(|(k, val)| Ok(((*k).to_owned(), wast_val_to_comp(val)?)))
                .collect::<Result<_, _>>()?,
        ),
        WastVal::Tuple(xs) => {
            CompVal::Tuple(xs.iter().map(wast_val_to_comp).collect::<Result<_, _>>()?)
        }
        WastVal::Variant(case, pay) => CompVal::Variant(
            (*case).to_owned(),
            pay.as_deref()
                .map(wast_val_to_comp)
                .transpose()?
                .map(Box::new),
        ),
        WastVal::Enum(case) => CompVal::Enum((*case).to_owned()),
        WastVal::Option(opt) => CompVal::Option(
            opt.as_deref()
                .map(wast_val_to_comp)
                .transpose()?
                .map(Box::new),
        ),
        WastVal::Result(res) => CompVal::Result(match res {
            Ok(val) => Ok(val
                .as_deref()
                .map(wast_val_to_comp)
                .transpose()?
                .map(Box::new)),
            Err(val) => Err(val
                .as_deref()
                .map(wast_val_to_comp)
                .transpose()?
                .map(Box::new)),
        }),
        WastVal::Flags(fs) => CompVal::Flags(fs.iter().map(|s| (*s).to_owned()).collect()),
        WastVal::Map(_) => {
            return Err(HookError::Host(
                "component map values are not supported".to_owned(),
            ));
        }
    })
}

fn core_val_to_oracle(
    v: &CoreVal,
    core_store: &Store<OracleStoreState>,
) -> Result<WastOracleVal, HookError> {
    Ok(match v {
        CoreVal::I32(n) => WastOracleVal::I32(n.cast_unsigned()),
        CoreVal::I64(n) => WastOracleVal::I64(n.cast_unsigned()),
        CoreVal::F32(b) => WastOracleVal::F32(*b),
        CoreVal::F64(b) => WastOracleVal::F64(*b),
        CoreVal::FuncRef(None) => WastOracleVal::FuncRef(false),
        CoreVal::FuncRef(Some(_)) => WastOracleVal::FuncRef(true),
        CoreVal::ExternRef(None) => WastOracleVal::ExternRef(None),
        CoreVal::ExternRef(Some(eref)) => {
            let id = eref
                .data(core_store)
                .map_err(|e| HookError::Host(format!("externref data: {e}")))?
                .and_then(|d| d.downcast_ref::<u32>())
                .copied()
                .unwrap_or(0);
            WastOracleVal::ExternRef(Some(id))
        }
        other => {
            return Err(HookError::Host(format!(
                "unsupported core return value: {other:?}"
            )));
        }
    })
}

fn comp_val_to_oracle(v: &CompVal) -> Result<WastOracleVal, HookError> {
    Ok(match v {
        CompVal::Bool(b) => WastOracleVal::CBool(*b),
        CompVal::S8(n) => WastOracleVal::CS8(*n),
        CompVal::U8(n) => WastOracleVal::CU8(*n),
        CompVal::S16(n) => WastOracleVal::CS16(*n),
        CompVal::U16(n) => WastOracleVal::CU16(*n),
        CompVal::S32(n) => WastOracleVal::CS32(*n),
        CompVal::U32(n) => WastOracleVal::CU32(*n),
        CompVal::S64(n) => WastOracleVal::CS64(*n),
        CompVal::U64(n) => WastOracleVal::CU64(*n),
        CompVal::Float32(f) => WastOracleVal::CF32(canonicalize_nan32(f.to_bits())),
        CompVal::Float64(f) => WastOracleVal::CF64(canonicalize_nan64(f.to_bits())),
        CompVal::Char(c) => WastOracleVal::CChar(u32::from(*c)),
        CompVal::String(s) => WastOracleVal::CString(s.clone()),
        CompVal::List(xs) => {
            WastOracleVal::CList(xs.iter().map(comp_val_to_oracle).collect::<Result<_, _>>()?)
        }
        CompVal::Record(fs) => WastOracleVal::CRecord(
            fs.iter()
                .map(|(k, val)| Ok((k.clone(), comp_val_to_oracle(val)?)))
                .collect::<Result<_, _>>()?,
        ),
        CompVal::Tuple(xs) => {
            WastOracleVal::CTuple(xs.iter().map(comp_val_to_oracle).collect::<Result<_, _>>()?)
        }
        CompVal::Variant(case, pay) => WastOracleVal::CVariant(
            case.clone(),
            pay.as_deref()
                .map(comp_val_to_oracle)
                .transpose()?
                .map(Box::new),
        ),
        CompVal::Enum(case) => WastOracleVal::CEnum(case.clone()),
        CompVal::Option(None) => WastOracleVal::COption(None),
        CompVal::Option(Some(inner)) => {
            WastOracleVal::COption(Some(Box::new(comp_val_to_oracle(inner)?)))
        }
        CompVal::Result(Ok(inner)) => WastOracleVal::CResult(Ok(inner
            .as_deref()
            .map(comp_val_to_oracle)
            .transpose()?
            .map(Box::new))),
        CompVal::Result(Err(inner)) => WastOracleVal::CResult(Err(inner
            .as_deref()
            .map(comp_val_to_oracle)
            .transpose()?
            .map(Box::new))),
        CompVal::Flags(fs) => WastOracleVal::CFlags(fs.clone()),
        other => {
            return Err(HookError::Host(format!(
                "unsupported component return value: {other:?}"
            )));
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::guest::DEFAULT_MAX_MEMORIES;

    #[test]
    fn inline_assertions_are_isolated_and_preserve_script_state() {
        let count = DEFAULT_MAX_COMPONENT_INSTANCES + 1;
        let inline = "(assert_return (module (memory 1)))\n".repeat(count);
        let script = format!(
            r#"(module (func (export "f") (result i32) i32.const 7))
            (register "m")
            {inline}
            (assert_trap (module (func $start unreachable) (start $start)) "unreachable")
            (invoke "f")"#
        );
        let mut expected = vec![WastActionOutcome::Return(vec![]); count];
        expected.push(WastActionOutcome::Trap);
        expected.push(WastActionOutcome::Return(vec![WastOracleVal::I32(7)]));
        assert_eq!(run_wast_script_oracle(&script).expect("isolated"), expected);
    }

    #[test]
    fn inline_function_imports_keep_provider_state_without_retaining_consumers() {
        let count = DEFAULT_MAX_COMPONENT_INSTANCES + 1;
        let inline =
            r#"(assert_return (module (import "m" "inc" (func $inc)) (start $inc)))"#.repeat(count);
        let script = format!(
            r#"(module (global $n (export "n") (mut i32) (i32.const 0))
            (func (export "inc") global.get $n i32.const 1 i32.add global.set $n))
            (register "m") {inline} (assert_return (get "n") (i32.const {count}))"#
        );
        let results = run_wast_script_oracle(&script).expect("linked inline");
        assert_eq!(results.len(), count + 1);
        assert_eq!(
            results[count],
            WastActionOutcome::Return(vec![WastOracleVal::I32(
                u32::try_from(count).expect("instance count")
            )])
        );
    }

    #[test]
    fn inline_import_writes_survive_start_traps_and_provider_calls() {
        let count = DEFAULT_MAX_COMPONENT_INSTANCES + 1;
        let inline = r#"(assert_trap (module
            (import "m" "n" (global $n (mut i32)))
            (import "m" "mem" (memory 1))
            (import "m" "tab" (table 1 funcref))
            (import "m" "inc" (func $inc))
            (func $start
                i32.const 0 global.get $n i32.store
                call $inc
                global.get $n i32.const 1 i32.add global.set $n
                unreachable)
            (start $start)) "unreachable")"#.repeat(count);
        let script = format!(
            r#"(module (global $n (export "n") (mut i32) (i32.const 0))
            (memory (export "mem") 1)
            (table (export "tab") 1 funcref)
            (func (export "inc") i32.const 0 i32.load i32.const 1 i32.add global.set $n))
            (register "m") {inline} (assert_return (get "n") (i32.const {}))"#,
            count * 2
        );
        let mut expected = vec![WastActionOutcome::Trap; count];
        expected.push(WastActionOutcome::Return(vec![WastOracleVal::I32(
            u32::try_from(count * 2).expect("counter"),
        )]));
        assert_eq!(run_wast_script_oracle(&script).expect("inline"), expected);
    }

    #[test]
    fn inline_store_bound_references_are_oracle_errors() {
        let script = r#"(module (table (export "t") 1 funcref)
            (func $f) (elem (i32.const 0) $f)) (register "m")
            (assert_trap (module (import "m" "t" (table 1 funcref))) "trap")"#;
        assert!(matches!(
            run_wast_script_oracle(script),
            Err(HookError::Host(msg)) if msg.contains("store-bound")
        ));
    }

    #[test]
    fn invalid_guest_realloc_result_is_a_semantic_trap() {
        let script = r#"
            (component
                (core module $m
                    (func (export "f") (param i32 i32))
                    (func (export "alloc") (param i32 i32 i32 i32) (result i32) i32.const -1)
                    (memory (export "mem") 0))
                (core instance $i (instantiate $m))
                (func (export "f") (param "a" (list u8))
                    (canon lift (core func $i "f")
                        (realloc (core func $i "alloc")) (memory (core memory $i "mem")))))
            (assert_trap (invoke "f" (list.const)) "beyond end of memory")"#;
        assert_eq!(
            run_wast_script_oracle(script).expect("adapter"),
            [WastActionOutcome::Trap]
        );
    }

    #[test]
    fn canonical_abi_violations_by_the_guest_are_traps() {
        let lift = |body: &str, result: &str| {
            format!(
                r#"(component
                    (type $r' (resource (rep i32)))
                    (export $r "r" (type $r'))
                    (core func $new (canon resource.new $r'))
                    (core module $m
                        (import "" "new" (func $new (param i32) (result i32)))
                        (memory (export "mem") 1)
                        (func (export "f") (result i32) {body}))
                    (core instance $i (instantiate $m
                        (with "" (instance (export "new" (func $new))))))
                    (type $e' (enum "a" "b"))
                    (export $e "e" (type $e'))
                    (func (export "f") (result {result})
                        (canon lift (core func $i "f") (memory (core memory $i "mem")))))
                (assert_trap (invoke "f") "")"#
            )
        };
        for (body, result) in [
            ("i32.const 0xd800", "char"),
            ("i32.const 0x110000", "char"),
            ("i32.const 2", "$e"),
            ("i32.const 9", "(own $r)"),
            ("i32.const 2", "string"),
            ("i32.const -4", "string"),
            ("(i32.store8 (i32.const 0) (i32.const 0xff)) (i32.store (i32.const 8) (i32.const 1)) i32.const 4", "string"),
            ("(i32.store8 (i32.const 4) (i32.const 7)) i32.const 4", "(result u8)"),
            ("(i32.store8 (i32.const 4) (i32.const 7)) i32.const 4", "(option u8)"),
            ("(i32.store (i32.const 0) (i32.const 1)) (i32.store (i32.const 4) (i32.const 1)) i32.const 0", "(list u32)"),
        ] {
            assert_eq!(
                run_wast_script_oracle(&lift(body, result)).unwrap_or_else(|e| panic!("{body} as {result}: {e}")),
                [WastActionOutcome::Trap],
                "{body} as {result}"
            );
        }
    }

    const U32_COMPONENT: &str = r#"
        (component
            (core module $m (func (export "f") (param i32)))
            (core instance $i (instantiate $m))
            (func (export "f") (param "a" u32) (canon lift (core func $i "f"))))"#;

    #[test]
    fn well_typed_component_invocations_run() {
        let script = format!(r#"{U32_COMPONENT} (assert_return (invoke "f" (u32.const 1)))"#);
        assert_eq!(
            run_wast_script_oracle(&script).expect("typed call"),
            [WastActionOutcome::Return(vec![])]
        );
    }

    #[test]
    fn mistyped_component_arguments_are_host_errors_not_traps() {
        for call in [
            r#"(assert_trap (invoke "f" (s64.const 1)) "type")"#,
            r#"(assert_trap (invoke "f") "arity")"#,
            r#"(assert_trap (invoke "f" (u32.const 1) (u32.const 2)) "arity")"#,
        ] {
            let result = run_wast_script_oracle(&format!("{U32_COMPONENT} {call}"));
            assert!(
                matches!(&result, Err(HookError::Host(msg)) if msg.contains("invoke `f`")),
                "{call}: {result:?}"
            );
        }
    }

    #[test]
    fn nested_component_argument_types_are_checked_structurally() {
        let ty = CompType::Bool;
        assert!(comp_val_has_type(&CompVal::Bool(true), &ty));
        assert!(!comp_val_has_type(&CompVal::U8(1), &ty));
        assert!(check_comp_args("g", &[("a".to_owned(), ty.clone())], &[]).is_err());
        assert!(
            check_comp_args("g", &[("a".to_owned(), ty)], &[CompVal::Bool(false)]).is_ok()
        );
    }

    #[test]
    fn unparsable_scripts_are_host_errors() {
        assert!(matches!(
            run_wast_script_oracle("(module"),
            Err(HookError::Host(_))
        ));
    }

    #[test]
    fn host_limits_are_never_wast_traps() {
        let memories = "(memory 0)".repeat(DEFAULT_MAX_MEMORIES + 1);
        for script in [
            &format!(r#"(assert_trap (module {memories}) "limit")"#),
            r#"(assert_trap (module (memory 1025)) "limit")"#,
            r#"(assert_trap (component (core module $m (memory 1025)) (core instance (instantiate $m))) "limit")"#,
            r#"(module (memory 1) (func (export "grow") i32.const 1025 memory.grow drop))
                (assert_trap (invoke "grow") "limit")"#,
        ] {
            let result = run_wast_script_oracle(script);
            assert!(
                matches!(result, Err(HookError::GuestResourceExhausted(_))),
                "{result:?}"
            );
        }
    }

    #[test]
    fn non_terminating_guests_exhaust_fuel_instead_of_hanging() {
        for script in [
            r#"(module (func (export "spin") (loop (br 0))))
               (invoke "spin")"#,
            r#"(module (func (export "spin") (loop (br 0))))
               (assert_trap (invoke "spin") "unreachable")"#,
            r"(module (func $spin (loop (br 0))) (start $spin))",
            r#"(assert_trap (module (func $spin (loop (br 0))) (start $spin)) "unreachable")"#,
            r#"(component
                 (core module $m (func (export "spin") (loop (br 0))))
                 (core instance $i (instantiate $m))
                 (func (export "spin") (canon lift (core func $i "spin"))))
               (invoke "spin")"#,
        ] {
            let result = run_wast_script_oracle(script);
            assert!(
                matches!(&result, Err(HookError::GuestResourceExhausted(msg)) if msg.contains("fuel")),
                "{result:?}"
            );
        }
    }

    #[test]
    fn fuel_is_granted_per_action_not_per_script() {
        let body = "(local $i i32) (local.set $i (i32.const 1000000)) \
                    (loop (local.set $i (i32.sub (local.get $i) (i32.const 1))) \
                    (br_if 0 (local.get $i)))";
        let script = format!(
            "(module (func (export \"burn\") {body}))\n{}",
            "(invoke \"burn\")\n".repeat(200)
        );
        let outcomes = run_wast_script_oracle(&script).expect("each action is within budget");
        assert_eq!(outcomes, vec![WastActionOutcome::Return(vec![]); 200]);
    }

    #[test]
    fn component_floats_cross_the_boundary_with_canonical_nans() {
        let script = r#"
            (component
                (core module $m
                    (func (export "nan32") (result f32) (f32.reinterpret_i32 (i32.const 0xffa12345)))
                    (func (export "nan64") (result f64) (f64.reinterpret_i64 (i64.const 0x7ff0000000000001)))
                    (func (export "id32") (param f32) (result f32) (local.get 0)))
                (core instance $i (instantiate $m))
                (func (export "nan32") (result f32) (canon lift (core func $i "nan32")))
                (func (export "nan64") (result f64) (canon lift (core func $i "nan64")))
                (func (export "id32") (param "x" f32) (result f32) (canon lift (core func $i "id32"))))
            (invoke "nan32")
            (invoke "nan64")
            (invoke "id32" (f32.const nan:0x123))
            (invoke "id32" (f32.const -1.5))"#;
        assert_eq!(
            run_wast_script_oracle(script).expect("component floats"),
            [
                WastActionOutcome::Return(vec![WastOracleVal::CF32(crate::guest::CANONICAL_NAN32_BITS)]),
                WastActionOutcome::Return(vec![WastOracleVal::CF64(crate::guest::CANONICAL_NAN64_BITS)]),
                WastActionOutcome::Return(vec![WastOracleVal::CF32(crate::guest::CANONICAL_NAN32_BITS)]),
                WastActionOutcome::Return(vec![WastOracleVal::CF32((-1.5f32).to_bits())]),
            ]
        );
    }

    #[test]
    fn independent_modules_do_not_accumulate_store_limits() {
        let script = "(module (memory 1) (func (export \"f\"))) (invoke \"f\")\n"
            .repeat(DEFAULT_MAX_MEMORIES + 1);
        let outcomes = run_wast_script_oracle(&script).expect("independent modules");
        assert_eq!(
            outcomes,
            vec![WastActionOutcome::Return(vec![]); DEFAULT_MAX_MEMORIES + 1]
        );
    }

    #[test]
    fn linked_modules_share_the_script_table_allowance() {
        let provider = r#"(module (func (export "f"))) (register "a")"#;
        let consumer = r#"(module (import "a" "f" (func)) (table 1 funcref))"#;
        let script = format!("{provider}{}", consumer.repeat(DEFAULT_MAX_TABLES + 1));
        run_wast_script_oracle(&script).expect("linked script");
        let tables = "(table 1 funcref)".repeat(DEFAULT_MAX_TABLES + 1);
        let err = run_wast_script_oracle(&format!("(module {tables})")).expect_err("module cap");
        assert!(err.to_string().contains("table limit"));
    }

    #[test]
    fn failed_growth_returns_minus_one_without_trapping() {
        let script = r#"
            (module (memory 1 1) (table 1 1 funcref)
              (func (export "grow") (result i32 i32)
                i32.const 1 memory.grow
                ref.null func i32.const 1 table.grow))
            (invoke "grow")"#;
        assert_eq!(
            run_wast_script_oracle(script).expect("grow"),
            [WastActionOutcome::Return(vec![
                WastOracleVal::I32(u32::MAX);
                2
            ])]
        );
    }

    #[test]
    fn replacing_the_active_module_preserves_reachable_instances() {
        for script in [
            r#"(module $m (func (export "f") (result i32) i32.const 7))
               (module)
               (invoke $m "f")"#,
            r#"(module (func (export "f") (result i32) i32.const 7))
               (register "m")
               (module (import "m" "f" (func (result i32))) (export "g" (func 0)))
               (invoke "g")"#,
        ] {
            assert_eq!(
                run_wast_script_oracle(script).expect("reachable module"),
                [WastActionOutcome::Return(vec![WastOracleVal::I32(7)])]
            );
        }
    }
}
