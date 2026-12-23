#![forbid(unsafe_code)]
//! WebAssembly Component Model binary decoder, instantiator, Kayo term emitter, and canonical
//! value projector for `wasm_driver`.

use super::wasm_driver::{
    CExportKind, CFuncType, CValType, CoreWorld, DecodedCoreModule, StoreFunc, decode_core_module,
    emit_bytes_expr, emit_func_type,
};
use kayo_hooks::WastOracleVal;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::sync::Arc;
use wasmparser::{
    CanonicalFunction, CanonicalOption, ComponentAlias, ComponentDefinedType, ComponentExternalKind,
    ComponentInstance, ComponentOuterAliasKind, ComponentType, ComponentTypeRef, ComponentValType,
    ExternalKind, Instance as CoreInstance, Parser, Payload, PrimitiveValType, TypeBounds,
};
use wast::component::WastVal;

// ---------------------------------------------------------------------------
// Component Model Canonical ABI Type & Value Model (matching `canon_abi.kayo`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum CAbiValType {
    Bool,
    S8,
    U8,
    S16,
    U16,
    S32,
    U32,
    S64,
    U64,
    F32,
    F64,
    Char,
    String,
    Record(Vec<(String, Self)>),
    Variant(Vec<(String, Option<Self>)>),
    List(Box<Self>),
    Tuple(Vec<Self>),
    Flags(Vec<String>),
    Enum(Vec<String>),
    Option(Box<Self>),
    Result {
        ok: Option<Box<Self>>,
        err: Option<Box<Self>>,
    },
    Own(u32),
    Borrow(u32),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum CAbiVal {
    Bool(bool),
    S8(i8),
    U8(u8),
    S16(i16),
    U16(u16),
    S32(i32),
    U32(u32),
    S64(i64),
    U64(u64),
    F32(u32),
    F64(u64),
    Char(u32),
    String(Vec<u8>),
    List(Vec<Self>),
    Record(Vec<(String, Self)>),
    Tuple(Vec<Self>),
    Variant(String, Option<Box<Self>>),
    Enum(String),
    Option(Option<Box<Self>>),
    ResultOk(Option<Box<Self>>),
    ResultErr(Option<Box<Self>>),
    Flags(Vec<String>),
}

#[derive(Debug, Clone, Copy, Default)]
pub(super) struct StoreCanonOpts {
    pub(super) mem_addr: Option<u32>,
    pub(super) realloc_func: Option<u32>,
    pub(super) post_return_func: Option<u32>,
}

#[derive(Debug, Clone)]
pub(super) struct StoreCompFunc {
    pub(super) comp_id: u32,
    pub(super) param_tys: Vec<CAbiValType>,
    pub(super) result_tys: Vec<CAbiValType>,
    pub(super) core_func: u32,
    pub(super) opts: StoreCanonOpts,
}

#[derive(Debug, Clone)]
pub(super) struct StoreResInfo {
    pub(super) owner_comp: u32,
    pub(super) dtor_func: Option<u32>,
}

#[derive(Debug, Clone)]
pub(super) enum ResolvedCompType {
    Val(CAbiValType),
    Func {
        params: Vec<CAbiValType>,
        results: Vec<CAbiValType>,
    },
    Resource(u32),
    Instance,
    Component,
}

#[derive(Debug, Clone)]
pub(super) struct CompTemplate {
    bytes: Vec<u8>,
    outer_scopes: Vec<CapturedScope>,
}

#[derive(Debug, Clone)]
pub(super) enum CompExportItem {
    Func(u32),
    Instance(BTreeMap<String, Self>),
    Type(ResolvedCompType),
    Module(Arc<DecodedCoreModule>),
    Component(CompTemplate),
}

#[derive(Debug, Clone, Default)]
pub(super) struct TopCompInst {
    pub(super) exports: BTreeMap<String, CompExportItem>,
}

#[derive(Debug, Clone)]
enum CoreExportItem {
    Func(u32),
    Table(u32),
    Memory(u32),
    Global(u32),
}

#[derive(Debug, Clone)]
enum CoreInstValue {
    ModuleInst(usize),
    FromExports(BTreeMap<String, CoreExportItem>),
}

#[derive(Debug, Clone)]
struct CapturedScope {
    core_modules: Vec<Arc<DecodedCoreModule>>,
    comp_types: Vec<ResolvedCompType>,
    components: Vec<CompTemplate>,
}

// ---------------------------------------------------------------------------
// Canonical ABI Flattening (for computing `FuncInst::CanonLower.ty`)
// ---------------------------------------------------------------------------

const fn join_core_val(lhs: CValType, rhs: CValType) -> CValType {
    match (lhs, rhs) {
        (CValType::I32, CValType::I32 | CValType::F32) | (CValType::F32, CValType::I32) => {
            CValType::I32
        }
        (CValType::F32, CValType::F32) => CValType::F32,
        (CValType::F64, CValType::F64) => CValType::F64,
        _ => CValType::I64,
    }
}

fn join_flat_lists(lhs: &[CValType], rhs: &[CValType]) -> Vec<CValType> {
    let len = lhs.len().max(rhs.len());
    let mut out = Vec::with_capacity(len);
    for idx in 0..len {
        match (lhs.get(idx), rhs.get(idx)) {
            (Some(&left), Some(&right)) => out.push(join_core_val(left, right)),
            (Some(&only), None) | (None, Some(&only)) => out.push(only),
            (None, None) => {}
        }
    }
    out
}

fn flatten_cabi_type(ty: &CAbiValType) -> Vec<CValType> {
    match ty {
        CAbiValType::Bool
        | CAbiValType::S8
        | CAbiValType::U8
        | CAbiValType::S16
        | CAbiValType::U16
        | CAbiValType::S32
        | CAbiValType::U32
        | CAbiValType::Char
        | CAbiValType::Enum(_)
        | CAbiValType::Own(_)
        | CAbiValType::Borrow(_) => vec![CValType::I32],
        CAbiValType::S64 | CAbiValType::U64 => vec![CValType::I64],
        CAbiValType::F32 => vec![CValType::F32],
        CAbiValType::F64 => vec![CValType::F64],
        CAbiValType::String | CAbiValType::List(_) => vec![CValType::I32, CValType::I32],
        CAbiValType::Record(fs) => fs.iter().flat_map(|(_, t)| flatten_cabi_type(t)).collect(),
        CAbiValType::Tuple(ts) => ts.iter().flat_map(flatten_cabi_type).collect(),
        CAbiValType::Flags(names) => {
            if names.is_empty() {
                Vec::new()
            } else {
                vec![CValType::I32; names.len().div_ceil(32)]
            }
        }
        CAbiValType::Option(inner) => {
            let mut v = vec![CValType::I32];
            v.extend(flatten_cabi_type(inner));
            v
        }
        CAbiValType::Result { ok, err } => {
            let fo = ok.as_deref().map(flatten_cabi_type).unwrap_or_default();
            let fe = err.as_deref().map(flatten_cabi_type).unwrap_or_default();
            let mut v = vec![CValType::I32];
            v.extend(join_flat_lists(&fo, &fe));
            v
        }
        CAbiValType::Variant(cases) => {
            let mut joined = Vec::new();
            for (_, pay) in cases {
                if let Some(t) = pay {
                    joined = join_flat_lists(&joined, &flatten_cabi_type(t));
                }
            }
            let mut v = vec![CValType::I32];
            v.extend(joined);
            v
        }
    }
}

fn lowered_core_func_type(param_tys: &[CAbiValType], result_tys: &[CAbiValType]) -> CFuncType {
    let flat_params: Vec<CValType> = param_tys.iter().flat_map(flatten_cabi_type).collect();
    let flat_results: Vec<CValType> = result_tys.iter().flat_map(flatten_cabi_type).collect();

    let mut core_params = if flat_params.len() <= 16 {
        flat_params
    } else {
        vec![CValType::I32]
    };
    let core_results = if flat_results.len() <= 1 {
        flat_results
    } else {
        core_params.push(CValType::I32);
        Vec::new()
    };
    CFuncType {
        params: core_params,
        results: core_results,
    }
}

// ---------------------------------------------------------------------------
// Component Model Binary Decoder & Instantiator
// ---------------------------------------------------------------------------

fn resolve_val_type(
    vt: ComponentValType,
    comp_types: &[ResolvedCompType],
) -> Result<CAbiValType, String> {
    match vt {
        ComponentValType::Primitive(p) => Ok(match p {
            PrimitiveValType::Bool => CAbiValType::Bool,
            PrimitiveValType::S8 => CAbiValType::S8,
            PrimitiveValType::U8 => CAbiValType::U8,
            PrimitiveValType::S16 => CAbiValType::S16,
            PrimitiveValType::U16 => CAbiValType::U16,
            PrimitiveValType::S32 => CAbiValType::S32,
            PrimitiveValType::U32 => CAbiValType::U32,
            PrimitiveValType::S64 => CAbiValType::S64,
            PrimitiveValType::U64 => CAbiValType::U64,
            PrimitiveValType::F32 => CAbiValType::F32,
            PrimitiveValType::F64 => CAbiValType::F64,
            PrimitiveValType::Char => CAbiValType::Char,
            PrimitiveValType::String => CAbiValType::String,
            PrimitiveValType::ErrorContext => {
                return Err("unsupported primitive type error-context".to_owned());
            }
        }),
        ComponentValType::Type(idx) => match comp_types.get(idx as usize) {
            Some(ResolvedCompType::Val(t)) => Ok(t.clone()),
            other => Err(format!(
                "component value type index {idx} did not resolve to value type (got {other:?})"
            )),
        },
    }
}

fn resolve_defined_type(
    dt: &ComponentDefinedType<'_>,
    comp_types: &[ResolvedCompType],
) -> Result<CAbiValType, String> {
    match dt {
        ComponentDefinedType::Primitive(p) => {
            resolve_val_type(ComponentValType::Primitive(*p), comp_types)
        }
        ComponentDefinedType::Record(fs) => {
            let mut out = Vec::with_capacity(fs.len());
            for (name, vt) in fs {
                out.push(((*name).to_owned(), resolve_val_type(*vt, comp_types)?));
            }
            Ok(CAbiValType::Record(out))
        }
        ComponentDefinedType::Variant(cases) => {
            let mut out = Vec::with_capacity(cases.len());
            for c in cases {
                let pay = c
                    .ty
                    .map(|vt| resolve_val_type(vt, comp_types))
                    .transpose()?;
                out.push((c.name.to_owned(), pay));
            }
            Ok(CAbiValType::Variant(out))
        }
        ComponentDefinedType::List(vt) => Ok(CAbiValType::List(Box::new(resolve_val_type(
            *vt, comp_types,
        )?))),
        ComponentDefinedType::Tuple(ts) => {
            let mut out = Vec::with_capacity(ts.len());
            for vt in ts {
                out.push(resolve_val_type(*vt, comp_types)?);
            }
            Ok(CAbiValType::Tuple(out))
        }
        ComponentDefinedType::Flags(names) => {
            Ok(CAbiValType::Flags(names.iter().map(|s| (*s).to_owned()).collect()))
        }
        ComponentDefinedType::Enum(cases) => {
            Ok(CAbiValType::Enum(cases.iter().map(|s| (*s).to_owned()).collect()))
        }
        ComponentDefinedType::Option(vt) => Ok(CAbiValType::Option(Box::new(resolve_val_type(
            *vt, comp_types,
        )?))),
        ComponentDefinedType::Result { ok, err } => Ok(CAbiValType::Result {
            ok: ok
                .map(|vt| resolve_val_type(vt, comp_types))
                .transpose()?
                .map(Box::new),
            err: err
                .map(|vt| resolve_val_type(vt, comp_types))
                .transpose()?
                .map(Box::new),
        }),
        ComponentDefinedType::Own(res_ty_idx) => match comp_types.get(*res_ty_idx as usize) {
            Some(ResolvedCompType::Resource(rid)) => Ok(CAbiValType::Own(*rid)),
            other => Err(format!(
                "`own` references non-resource type {res_ty_idx} ({other:?})"
            )),
        },
        ComponentDefinedType::Borrow(res_ty_idx) => match comp_types.get(*res_ty_idx as usize) {
            Some(ResolvedCompType::Resource(rid)) => Ok(CAbiValType::Borrow(*rid)),
            other => Err(format!(
                "`borrow` references non-resource type {res_ty_idx} ({other:?})"
            )),
        },
        other => Err(format!("unsupported component defined type: {other:?}")),
    }
}

fn parse_canon_opts(
    options: &[CanonicalOption],
    core_mems: &[u32],
    core_funcs: &[u32],
) -> Result<StoreCanonOpts, String> {
    let mut out = StoreCanonOpts::default();
    for opt in options {
        match *opt {
            CanonicalOption::UTF8 => {}
            CanonicalOption::Memory(idx) => {
                let addr = *core_mems
                    .get(idx as usize)
                    .ok_or_else(|| format!("canon option memory {idx} out of range"))?;
                out.mem_addr = Some(addr);
            }
            CanonicalOption::Realloc(idx) => {
                let addr = *core_funcs
                    .get(idx as usize)
                    .ok_or_else(|| format!("canon option realloc {idx} out of range"))?;
                out.realloc_func = Some(addr);
            }
            CanonicalOption::PostReturn(idx) => {
                let addr = *core_funcs
                    .get(idx as usize)
                    .ok_or_else(|| format!("canon option post-return {idx} out of range"))?;
                out.post_return_func = Some(addr);
            }
            other => return Err(format!("unsupported canonical option: {other:?}")),
        }
    }
    Ok(out)
}

fn lookup_core_export(
    world: &CoreWorld,
    inst: &CoreInstValue,
    name: &str,
) -> Result<CoreExportItem, String> {
    match inst {
        CoreInstValue::ModuleInst(midx) => {
            let m = &world.modules[*midx];
            let exp = m
                .exports
                .get(name)
                .ok_or_else(|| format!("core module export `{name}` not found"))?;
            Ok(match *exp {
                CExportKind::Func(i) => CoreExportItem::Func(m.func_addrs[i as usize]),
                CExportKind::Table(i) => CoreExportItem::Table(m.table_addrs[i as usize]),
                CExportKind::Memory(i) => CoreExportItem::Memory(m.mem_addrs[i as usize]),
                CExportKind::Global(i) => CoreExportItem::Global(m.global_addrs[i as usize]),
            })
        }
        CoreInstValue::FromExports(map) => map
            .get(name)
            .cloned()
            .ok_or_else(|| format!("core instance export `{name}` not found")),
    }
}

/// Instantiate a top-level WebAssembly component binary into `world`, linking top-level imports
/// against `world.registered_comps`.
pub(super) fn instantiate_top_component(
    world: &mut CoreWorld,
    bytes: &[u8],
    name: Option<&str>,
) -> Result<usize, String> {
    let mut top_args = BTreeMap::new();
    for (reg_name, &tc_idx) in &world.registered_comps {
        top_args.insert(
            reg_name.clone(),
            CompExportItem::Instance(world.top_comps[tc_idx].exports.clone()),
        );
    }
    let exports = instantiate_component_impl(world, bytes, &top_args, &[])?;
    let idx = world.top_comps.len();
    world.top_comps.push(TopCompInst { exports });
    if let Some(n) = name {
        world.named_comps.insert(n.to_owned(), idx);
    }
    Ok(idx)
}

#[expect(clippy::too_many_lines, clippy::large_stack_frames)]
fn instantiate_component_impl(
    world: &mut CoreWorld,
    bytes: &[u8],
    inst_args: &BTreeMap<String, CompExportItem>,
    outer_scopes: &[CapturedScope],
) -> Result<BTreeMap<String, CompExportItem>, String> {
    let comp_id = u32::try_from(world.comp_inst_count).unwrap_or(0);
    world.comp_inst_count += 1;

    let mut core_modules: Vec<Arc<DecodedCoreModule>> = Vec::new();
    let mut core_instances: Vec<CoreInstValue> = Vec::new();
    let mut core_funcs: Vec<u32> = Vec::new();
    let mut core_tables: Vec<u32> = Vec::new();
    let mut core_mems: Vec<u32> = Vec::new();
    let mut core_globals: Vec<u32> = Vec::new();

    let mut comp_types: Vec<ResolvedCompType> = Vec::new();
    let mut comp_funcs: Vec<u32> = Vec::new();
    let mut comp_instances: Vec<BTreeMap<String, CompExportItem>> = Vec::new();
    let mut components: Vec<CompTemplate> = Vec::new();
    let mut exports: BTreeMap<String, CompExportItem> = BTreeMap::new();

    let mut nested_depth = 0_usize;

    for payload in Parser::new(0).parse_all(bytes) {
        let payload = payload.map_err(|e| format!("component wasmparser error: {e}"))?;

        if nested_depth > 0 {
            match payload {
                Payload::ModuleSection { .. } | Payload::ComponentSection { .. } => {
                    nested_depth += 1;
                }
                Payload::End(_) => {
                    nested_depth -= 1;
                }
                _ => {}
            }
            continue;
        }

        match payload {
            Payload::Version { .. }
            | Payload::End(_)
            | Payload::CustomSection(_)
            | Payload::CoreTypeSection(_) => {}

            Payload::ModuleSection {
                unchecked_range, ..
            } => {
                let start = usize::try_from(unchecked_range.start)
                    .map_err(|_| "module range start overflow".to_owned())?;
                let end = usize::try_from(unchecked_range.end)
                    .map_err(|_| "module range end overflow".to_owned())?;
                let slice = bytes
                    .get(start..end)
                    .ok_or_else(|| "module range out of bounds".to_owned())?;
                core_modules.push(Arc::new(decode_core_module(slice)?));
                nested_depth = 1;
            }

            Payload::ComponentSection {
                unchecked_range, ..
            } => {
                let start = usize::try_from(unchecked_range.start)
                    .map_err(|_| "component range start overflow".to_owned())?;
                let end = usize::try_from(unchecked_range.end)
                    .map_err(|_| "component range end overflow".to_owned())?;
                let slice = bytes
                    .get(start..end)
                    .ok_or_else(|| "component range out of bounds".to_owned())?
                    .to_vec();
                let mut captured = outer_scopes.to_vec();
                captured.push(CapturedScope {
                    core_modules: core_modules.clone(),
                    comp_types: comp_types.clone(),
                    components: components.clone(),
                });
                components.push(CompTemplate {
                    bytes: slice,
                    outer_scopes: captured,
                });
                nested_depth = 1;
            }

            Payload::InstanceSection(reader) => {
                for inst in reader {
                    let inst = inst.map_err(|e| format!("core instance section: {e}"))?;
                    match inst {
                        CoreInstance::Instantiate { module_index, args } => {
                            let decoded = Arc::clone(
                                core_modules.get(module_index as usize).ok_or_else(|| {
                                    format!("core module index {module_index} out of range")
                                })?,
                            );
                            let mut arg_map: BTreeMap<String, CoreInstValue> = BTreeMap::new();
                            for a in args {
                                let ci = core_instances
                                    .get(a.index as usize)
                                    .ok_or_else(|| {
                                        format!("core instance arg {} out of range", a.index)
                                    })?
                                    .clone();
                                arg_map.insert(a.name.to_owned(), ci);
                            }
                            let midx = world.instantiate_module_with_resolver(
                                &decoded,
                                None,
                                |world_ref, mod_name, exp_name| {
                                    let prov = arg_map.get(mod_name).ok_or_else(|| {
                                        format!(
                                            "missing core instantiation arg `{mod_name}` for `{exp_name}`"
                                        )
                                    })?;
                                    match lookup_core_export(world_ref, prov, exp_name)? {
                                        CoreExportItem::Func(a) => Ok(CExportKind::Func(a)),
                                        CoreExportItem::Table(a) => Ok(CExportKind::Table(a)),
                                        CoreExportItem::Memory(a) => Ok(CExportKind::Memory(a)),
                                        CoreExportItem::Global(a) => Ok(CExportKind::Global(a)),
                                    }
                                },
                            )?;
                            core_instances.push(CoreInstValue::ModuleInst(midx));
                        }
                        CoreInstance::FromExports(exps) => {
                            let mut map = BTreeMap::new();
                            for e in exps {
                                let item = match e.kind {
                                    ExternalKind::Func => CoreExportItem::Func(
                                        *core_funcs.get(e.index as usize).ok_or_else(|| {
                                            format!("core func {} out of range", e.index)
                                        })?,
                                    ),
                                    ExternalKind::Table => CoreExportItem::Table(
                                        *core_tables.get(e.index as usize).ok_or_else(|| {
                                            format!("core table {} out of range", e.index)
                                        })?,
                                    ),
                                    ExternalKind::Memory => CoreExportItem::Memory(
                                        *core_mems.get(e.index as usize).ok_or_else(|| {
                                            format!("core mem {} out of range", e.index)
                                        })?,
                                    ),
                                    ExternalKind::Global => CoreExportItem::Global(
                                        *core_globals.get(e.index as usize).ok_or_else(|| {
                                            format!("core global {} out of range", e.index)
                                        })?,
                                    ),
                                    other => {
                                        return Err(format!(
                                            "unsupported core instance export kind: {other:?}"
                                        ));
                                    }
                                };
                                map.insert(e.name.to_owned(), item);
                            }
                            core_instances.push(CoreInstValue::FromExports(map));
                        }
                    }
                }
            }

            Payload::ComponentTypeSection(reader) => {
                for ty in reader {
                    let ty = ty.map_err(|e| format!("component type section: {e}"))?;
                    let resolved = match ty {
                        ComponentType::Defined(dt) => {
                            ResolvedCompType::Val(resolve_defined_type(&dt, &comp_types)?)
                        }
                        ComponentType::Func(ft) => {
                            let mut params = Vec::with_capacity(ft.params.len());
                            for (_, vt) in ft.params {
                                params.push(resolve_val_type(vt, &comp_types)?);
                            }
                            let results = match ft.result {
                                Some(vt) => vec![resolve_val_type(vt, &comp_types)?],
                                None => Vec::new(),
                            };
                            ResolvedCompType::Func { params, results }
                        }
                        ComponentType::Resource { dtor, .. } => {
                            let dtor_func = match dtor {
                                Some(idx) => Some(*core_funcs.get(idx as usize).ok_or_else(
                                    || format!("resource dtor core func {idx} out of range"),
                                )?),
                                None => None,
                            };
                            let res_id = u32::try_from(world.comp_res.len()).unwrap_or(0);
                            world.comp_res.push(StoreResInfo {
                                owner_comp: comp_id,
                                dtor_func,
                            });
                            ResolvedCompType::Resource(res_id)
                        }
                        ComponentType::Instance(_) => ResolvedCompType::Instance,
                        ComponentType::Component(_) => ResolvedCompType::Component,
                    };
                    comp_types.push(resolved);
                }
            }

            Payload::ComponentImportSection(reader) => {
                for imp in reader {
                    let imp = imp.map_err(|e| format!("component import section: {e}"))?;
                    let full_name = imp.name.full_name();
                    let provided = inst_args.get(full_name.as_ref());
                    match imp.ty {
                        ComponentTypeRef::Func(_) => {
                            let Some(CompExportItem::Func(faddr)) = provided else {
                                return Err(format!(
                                    "missing component func import `{full_name}`"
                                ));
                            };
                            comp_funcs.push(*faddr);
                        }
                        ComponentTypeRef::Instance(_) => {
                            let Some(CompExportItem::Instance(map)) = provided else {
                                return Err(format!(
                                    "missing component instance import `{full_name}`"
                                ));
                            };
                            comp_instances.push(map.clone());
                        }
                        ComponentTypeRef::Type(TypeBounds::SubResource) => {
                            let Some(CompExportItem::Type(rt)) = provided else {
                                return Err(format!(
                                    "missing component resource type import `{full_name}`"
                                ));
                            };
                            comp_types.push(rt.clone());
                        }
                        ComponentTypeRef::Type(TypeBounds::Eq(ty_idx)) => {
                            if let Some(CompExportItem::Type(rt)) = provided {
                                comp_types.push(rt.clone());
                            } else {
                                let rt = comp_types
                                    .get(ty_idx as usize)
                                    .ok_or_else(|| {
                                        format!("import type eq {ty_idx} out of range")
                                    })?
                                    .clone();
                                comp_types.push(rt);
                            }
                        }
                        ComponentTypeRef::Module(_) => {
                            let Some(CompExportItem::Module(m)) = provided else {
                                return Err(format!(
                                    "missing component core module import `{full_name}`"
                                ));
                            };
                            core_modules.push(Arc::clone(m));
                        }
                        ComponentTypeRef::Component(_) => {
                            let Some(CompExportItem::Component(c)) = provided else {
                                return Err(format!(
                                    "missing nested component import `{full_name}`"
                                ));
                            };
                            components.push(c.clone());
                        }
                        ComponentTypeRef::Value(_) => {
                            return Err(format!("unsupported component value import `{full_name}`"));
                        }
                    }
                }
            }

            Payload::ComponentAliasSection(reader) => {
                for alias in reader {
                    let alias = alias.map_err(|e| format!("component alias section: {e}"))?;
                    match alias {
                        ComponentAlias::CoreInstanceExport {
                            kind,
                            instance_index,
                            name,
                        } => {
                            let inst =
                                core_instances
                                    .get(instance_index as usize)
                                    .ok_or_else(|| {
                                        format!("alias core instance {instance_index} out of range")
                                    })?;
                            let item = lookup_core_export(world, inst, name)?;
                            match (kind, item) {
                                (ExternalKind::Func, CoreExportItem::Func(a)) => core_funcs.push(a),
                                (ExternalKind::Table, CoreExportItem::Table(a)) => {
                                    core_tables.push(a);
                                }
                                (ExternalKind::Memory, CoreExportItem::Memory(a)) => {
                                    core_mems.push(a);
                                }
                                (ExternalKind::Global, CoreExportItem::Global(a)) => {
                                    core_globals.push(a);
                                }
                                _ => {
                                    return Err(format!(
                                        "core alias kind mismatch for `{name}`"
                                    ));
                                }
                            }
                        }
                        ComponentAlias::InstanceExport {
                            kind,
                            instance_index,
                            name,
                        } => {
                            let inst =
                                comp_instances
                                    .get(instance_index as usize)
                                    .ok_or_else(|| {
                                        format!("alias comp instance {instance_index} out of range")
                                    })?;
                            let item = inst.get(name).ok_or_else(|| {
                                format!("component instance export `{name}` not found")
                            })?;
                            match (kind, item) {
                                (ComponentExternalKind::Func, CompExportItem::Func(a)) => {
                                    comp_funcs.push(*a);
                                }
                                (ComponentExternalKind::Instance, CompExportItem::Instance(m)) => {
                                    comp_instances.push(m.clone());
                                }
                                (ComponentExternalKind::Type, CompExportItem::Type(t)) => {
                                    comp_types.push(t.clone());
                                }
                                (ComponentExternalKind::Module, CompExportItem::Module(m)) => {
                                    core_modules.push(Arc::clone(m));
                                }
                                (
                                    ComponentExternalKind::Component,
                                    CompExportItem::Component(c),
                                ) => {
                                    components.push(c.clone());
                                }
                                _ => {
                                    return Err(format!(
                                        "component alias kind mismatch for `{name}`"
                                    ));
                                }
                            }
                        }
                        ComponentAlias::Outer { kind, count, index } => {
                            if count == 0 {
                                match kind {
                                    ComponentOuterAliasKind::CoreModule => {
                                        let m = core_modules
                                            .get(index as usize)
                                            .ok_or_else(|| {
                                                format!("outer 0 core module {index} out of range")
                                            })?
                                            .clone();
                                        core_modules.push(m);
                                    }
                                    ComponentOuterAliasKind::Type => {
                                        let t = comp_types
                                            .get(index as usize)
                                            .ok_or_else(|| {
                                                format!("outer 0 type {index} out of range")
                                            })?
                                            .clone();
                                        comp_types.push(t);
                                    }
                                    ComponentOuterAliasKind::Component => {
                                        let c = components
                                            .get(index as usize)
                                            .ok_or_else(|| {
                                                format!("outer 0 component {index} out of range")
                                            })?
                                            .clone();
                                        components.push(c);
                                    }
                                    ComponentOuterAliasKind::CoreType => {}
                                }
                            } else {
                                let depth = count as usize;
                                if depth > outer_scopes.len() {
                                    return Err(format!(
                                        "outer alias depth {depth} exceeds enclosing depth {}",
                                        outer_scopes.len()
                                    ));
                                }
                                let scope = &outer_scopes[outer_scopes.len() - depth];
                                match kind {
                                    ComponentOuterAliasKind::CoreModule => {
                                        let m = scope
                                            .core_modules
                                            .get(index as usize)
                                            .ok_or_else(|| {
                                                format!(
                                                    "outer {depth} core module {index} out of range"
                                                )
                                            })?
                                            .clone();
                                        core_modules.push(m);
                                    }
                                    ComponentOuterAliasKind::Type => {
                                        let t = scope
                                            .comp_types
                                            .get(index as usize)
                                            .ok_or_else(|| {
                                                format!("outer {depth} type {index} out of range")
                                            })?
                                            .clone();
                                        comp_types.push(t);
                                    }
                                    ComponentOuterAliasKind::Component => {
                                        let c = scope
                                            .components
                                            .get(index as usize)
                                            .ok_or_else(|| {
                                                format!(
                                                    "outer {depth} component {index} out of range"
                                                )
                                            })?
                                            .clone();
                                        components.push(c);
                                    }
                                    ComponentOuterAliasKind::CoreType => {}
                                }
                            }
                        }
                    }
                }
            }

            Payload::ComponentCanonicalSection(reader) => {
                for canon in reader {
                    let canon = canon.map_err(|e| format!("component canonical section: {e}"))?;
                    match canon {
                        CanonicalFunction::Lift {
                            core_func_index,
                            type_index,
                            options,
                        } => {
                            let core_func = *core_funcs.get(core_func_index as usize).ok_or_else(
                                || format!("canon lift core func {core_func_index} out of range"),
                            )?;
                            let (param_tys, result_tys) =
                                match comp_types.get(type_index as usize) {
                                    Some(ResolvedCompType::Func { params, results }) => {
                                        (params.clone(), results.clone())
                                    }
                                    other => {
                                        return Err(format!(
                                            "canon lift type {type_index} is not a func type ({other:?})"
                                        ));
                                    }
                                };
                            let opts = parse_canon_opts(&options, &core_mems, &core_funcs)?;
                            let cf_addr = u32::try_from(world.comp_funcs.len()).unwrap_or(0);
                            world.comp_funcs.push(StoreCompFunc {
                                comp_id,
                                param_tys,
                                result_tys,
                                core_func,
                                opts,
                            });
                            comp_funcs.push(cf_addr);
                        }
                        CanonicalFunction::Lower {
                            func_index,
                            options,
                        } => {
                            let target_comp_func =
                                *comp_funcs.get(func_index as usize).ok_or_else(|| {
                                    format!("canon lower comp func {func_index} out of range")
                                })?;
                            let opts = parse_canon_opts(&options, &core_mems, &core_funcs)?;
                            let target = &world.comp_funcs[target_comp_func as usize];
                            let ty = lowered_core_func_type(&target.param_tys, &target.result_tys);
                            let addr = u32::try_from(world.funcs.len()).unwrap_or(0);
                            world.funcs.push(StoreFunc::CanonLower {
                                comp_id,
                                target_comp_func,
                                opts,
                                ty,
                            });
                            core_funcs.push(addr);
                        }
                        CanonicalFunction::ResourceNew { resource } => {
                            let res_id = match comp_types.get(resource as usize) {
                                Some(ResolvedCompType::Resource(id)) => *id,
                                other => {
                                    return Err(format!(
                                        "resource.new type {resource} is not a resource ({other:?})"
                                    ));
                                }
                            };
                            let addr = u32::try_from(world.funcs.len()).unwrap_or(0);
                            world.funcs.push(StoreFunc::CanonResourceNew {
                                comp_id,
                                res_id,
                                ty: CFuncType {
                                    params: vec![CValType::I32],
                                    results: vec![CValType::I32],
                                },
                            });
                            core_funcs.push(addr);
                        }
                        CanonicalFunction::ResourceDrop { resource } => {
                            let res_id = match comp_types.get(resource as usize) {
                                Some(ResolvedCompType::Resource(id)) => *id,
                                other => {
                                    return Err(format!(
                                        "resource.drop type {resource} is not a resource ({other:?})"
                                    ));
                                }
                            };
                            let addr = u32::try_from(world.funcs.len()).unwrap_or(0);
                            world.funcs.push(StoreFunc::CanonResourceDrop {
                                comp_id,
                                res_id,
                                ty: CFuncType {
                                    params: vec![CValType::I32],
                                    results: Vec::new(),
                                },
                            });
                            core_funcs.push(addr);
                        }
                        CanonicalFunction::ResourceRep { resource } => {
                            let res_id = match comp_types.get(resource as usize) {
                                Some(ResolvedCompType::Resource(id)) => *id,
                                other => {
                                    return Err(format!(
                                        "resource.rep type {resource} is not a resource ({other:?})"
                                    ));
                                }
                            };
                            let addr = u32::try_from(world.funcs.len()).unwrap_or(0);
                            world.funcs.push(StoreFunc::CanonResourceRep {
                                comp_id,
                                res_id,
                                ty: CFuncType {
                                    params: vec![CValType::I32],
                                    results: vec![CValType::I32],
                                },
                            });
                            core_funcs.push(addr);
                        }
                        other => return Err(format!("unsupported canonical function: {other:?}")),
                    }
                }
            }

            Payload::ComponentInstanceSection(reader) => {
                for inst in reader {
                    let inst = inst.map_err(|e| format!("component instance section: {e}"))?;
                    match inst {
                        ComponentInstance::Instantiate {
                            component_index,
                            args,
                        } => {
                            let tmpl = components
                                .get(component_index as usize)
                                .ok_or_else(|| {
                                    format!("component index {component_index} out of range")
                                })?
                                .clone();
                            let mut child_args = BTreeMap::new();
                            for a in args {
                                let item = match a.kind {
                                    ComponentExternalKind::Func => CompExportItem::Func(
                                        *comp_funcs.get(a.index as usize).ok_or_else(|| {
                                            format!("inst arg func {} out of range", a.index)
                                        })?,
                                    ),
                                    ComponentExternalKind::Instance => CompExportItem::Instance(
                                        comp_instances
                                            .get(a.index as usize)
                                            .ok_or_else(|| {
                                                format!(
                                                    "inst arg instance {} out of range",
                                                    a.index
                                                )
                                            })?
                                            .clone(),
                                    ),
                                    ComponentExternalKind::Type => CompExportItem::Type(
                                        comp_types
                                            .get(a.index as usize)
                                            .ok_or_else(|| {
                                                format!("inst arg type {} out of range", a.index)
                                            })?
                                            .clone(),
                                    ),
                                    ComponentExternalKind::Module => CompExportItem::Module(
                                        Arc::clone(
                                            core_modules
                                                .get(a.index as usize)
                                                .ok_or_else(|| {
                                                    format!("inst arg module {} out of range", a.index)
                                                })?,
                                        ),
                                    ),
                                    ComponentExternalKind::Component => CompExportItem::Component(
                                        components
                                            .get(a.index as usize)
                                            .ok_or_else(|| {
                                                format!(
                                                    "inst arg component {} out of range",
                                                    a.index
                                                )
                                            })?
                                            .clone(),
                                    ),
                                    ComponentExternalKind::Value => {
                                        return Err(
                                            "unsupported component value instantiation arg"
                                                .to_owned(),
                                        );
                                    }
                                };
                                child_args.insert(a.name.to_owned(), item);
                            }
                            let child_exports = instantiate_component_impl(
                                world,
                                &tmpl.bytes,
                                &child_args,
                                &tmpl.outer_scopes,
                            )?;
                            comp_instances.push(child_exports);
                        }
                        ComponentInstance::FromExports(exps) => {
                            let mut map = BTreeMap::new();
                            for e in exps {
                                let item = match e.kind {
                                    ComponentExternalKind::Func => CompExportItem::Func(
                                        *comp_funcs.get(e.index as usize).ok_or_else(|| {
                                            format!("comp inst exp func {} out of range", e.index)
                                        })?,
                                    ),
                                    ComponentExternalKind::Instance => CompExportItem::Instance(
                                        comp_instances
                                            .get(e.index as usize)
                                            .ok_or_else(|| {
                                                format!(
                                                    "comp inst exp instance {} out of range",
                                                    e.index
                                                )
                                            })?
                                            .clone(),
                                    ),
                                    ComponentExternalKind::Type => CompExportItem::Type(
                                        comp_types
                                            .get(e.index as usize)
                                            .ok_or_else(|| {
                                                format!("comp inst exp type {} out of range", e.index)
                                            })?
                                            .clone(),
                                    ),
                                    ComponentExternalKind::Module => CompExportItem::Module(
                                        Arc::clone(
                                            core_modules
                                                .get(e.index as usize)
                                                .ok_or_else(|| {
                                                    format!(
                                                        "comp inst exp module {} out of range",
                                                        e.index
                                                    )
                                                })?,
                                        ),
                                    ),
                                    ComponentExternalKind::Component => CompExportItem::Component(
                                        components
                                            .get(e.index as usize)
                                            .ok_or_else(|| {
                                                format!(
                                                    "comp inst exp component {} out of range",
                                                    e.index
                                                )
                                            })?
                                            .clone(),
                                    ),
                                    ComponentExternalKind::Value => {
                                        return Err(
                                            "unsupported component value in from-exports".to_owned()
                                        );
                                    }
                                };
                                map.insert(e.name.full_name().into_owned(), item);
                            }
                            comp_instances.push(map);
                        }
                    }
                }
            }

            Payload::ComponentExportSection(reader) => {
                for exp in reader {
                    let exp = exp.map_err(|e| format!("component export section: {e}"))?;
                    let ename = exp.name.full_name().into_owned();
                    // Per Component Model binary spec, EVERY export also appends to its index space!
                    let item = match exp.kind {
                        ComponentExternalKind::Func => {
                            let f = *comp_funcs.get(exp.index as usize).ok_or_else(|| {
                                format!("export comp func {} out of range", exp.index)
                            })?;
                            comp_funcs.push(f);
                            CompExportItem::Func(f)
                        }
                        ComponentExternalKind::Instance => {
                            let m = comp_instances
                                .get(exp.index as usize)
                                .ok_or_else(|| {
                                    format!("export comp instance {} out of range", exp.index)
                                })?
                                .clone();
                            comp_instances.push(m.clone());
                            CompExportItem::Instance(m)
                        }
                        ComponentExternalKind::Type => {
                            let t = comp_types
                                .get(exp.index as usize)
                                .ok_or_else(|| {
                                    format!("export comp type {} out of range", exp.index)
                                })?
                                .clone();
                            comp_types.push(t.clone());
                            CompExportItem::Type(t)
                        }
                        ComponentExternalKind::Module => {
                            let m = Arc::clone(
                                core_modules.get(exp.index as usize).ok_or_else(|| {
                                    format!("export core module {} out of range", exp.index)
                                })?,
                            );
                            core_modules.push(Arc::clone(&m));
                            CompExportItem::Module(m)
                        }
                        ComponentExternalKind::Component => {
                            let c = components
                                .get(exp.index as usize)
                                .ok_or_else(|| {
                                    format!("export component {} out of range", exp.index)
                                })?
                                .clone();
                            components.push(c.clone());
                            CompExportItem::Component(c)
                        }
                        ComponentExternalKind::Value => {
                            return Err(format!("unsupported component value export `{ename}`"));
                        }
                    };
                    exports.insert(ename, item);
                }
            }

            other => {
                return Err(format!("unsupported component binary payload: {other:?}"));
            }
        }
    }

    Ok(exports)
}

/// Look up an exported component function by name (`"func"` or `"iface#func"`).
pub(super) fn lookup_comp_export_func(
    inst: &TopCompInst,
    name: &str,
) -> Result<u32, String> {
    if let Some(CompExportItem::Func(addr)) = inst.exports.get(name) {
        return Ok(*addr);
    }
    if let Some((iface, func_name)) = name.split_once('#')
        && let Some(CompExportItem::Instance(sub)) = inst.exports.get(iface)
        && let Some(CompExportItem::Func(addr)) = sub.get(func_name)
    {
        return Ok(*addr);
    }
    Err(format!("component export func `{name}` not found"))
}

// ---------------------------------------------------------------------------
// `wast::component::WastVal` -> `CAbiVal`
// ---------------------------------------------------------------------------

pub(super) fn wast_val_to_cabi(v: &WastVal<'_>) -> Result<CAbiVal, String> {
    Ok(match v {
        WastVal::Bool(b) => CAbiVal::Bool(*b),
        WastVal::S8(n) => CAbiVal::S8(*n),
        WastVal::U8(n) => CAbiVal::U8(*n),
        WastVal::S16(n) => CAbiVal::S16(*n),
        WastVal::U16(n) => CAbiVal::U16(*n),
        WastVal::S32(n) => CAbiVal::S32(*n),
        WastVal::U32(n) => CAbiVal::U32(*n),
        WastVal::S64(n) => CAbiVal::S64(*n),
        WastVal::U64(n) => CAbiVal::U64(*n),
        WastVal::F32(f) => CAbiVal::F32(f.bits),
        WastVal::F64(f) => CAbiVal::F64(f.bits),
        WastVal::Char(c) => CAbiVal::Char(u32::from(*c)),
        WastVal::String(s) => CAbiVal::String(s.as_bytes().to_vec()),
        WastVal::List(xs) => {
            CAbiVal::List(xs.iter().map(wast_val_to_cabi).collect::<Result<_, _>>()?)
        }
        WastVal::Record(fs) => CAbiVal::Record(
            fs.iter()
                .map(|(k, val)| Ok::<_, String>(((*k).to_owned(), wast_val_to_cabi(val)?)))
                .collect::<Result<_, _>>()?,
        ),
        WastVal::Tuple(xs) => {
            CAbiVal::Tuple(xs.iter().map(wast_val_to_cabi).collect::<Result<_, _>>()?)
        }
        WastVal::Variant(case, pay) => CAbiVal::Variant(
            (*case).to_owned(),
            pay.as_deref()
                .map(wast_val_to_cabi)
                .transpose()?
                .map(Box::new),
        ),
        WastVal::Enum(case) => CAbiVal::Enum((*case).to_owned()),
        WastVal::Option(opt) => CAbiVal::Option(
            opt.as_deref()
                .map(wast_val_to_cabi)
                .transpose()?
                .map(Box::new),
        ),
        WastVal::Result(res) => match res {
            Ok(val) => CAbiVal::ResultOk(
                val.as_deref()
                    .map(wast_val_to_cabi)
                    .transpose()?
                    .map(Box::new),
            ),
            Err(val) => CAbiVal::ResultErr(
                val.as_deref()
                    .map(wast_val_to_cabi)
                    .transpose()?
                    .map(Box::new),
            ),
        },
        WastVal::Flags(fs) => CAbiVal::Flags(fs.iter().map(|s| (*s).to_owned()).collect()),
        WastVal::Map(_) => return Err("unsupported component map value".to_owned()),
    })
}

// ---------------------------------------------------------------------------
// Kayo Term Emitters for Component Store, Types, and Values
// ---------------------------------------------------------------------------

/// Renders `s` as a Kayo string literal, escaping quotes, backslashes, and control whitespace.
pub(crate) fn emit_kayo_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub(super) fn emit_canon_opts(opts: &StoreCanonOpts) -> String {
    let m = match opts.mem_addr {
        Some(a) => format!("Option::Some({a})"),
        None => "Option::None".to_owned(),
    };
    let r = match opts.realloc_func {
        Some(a) => format!("Option::Some({a})"),
        None => "Option::None".to_owned(),
    };
    let p = match opts.post_return_func {
        Some(a) => format!("Option::Some({a})"),
        None => "Option::None".to_owned(),
    };
    format!("new CanonOpts {{ mem_addr: {m}, realloc_func: {r}, post_return_func: {p} }}")
}

pub(super) fn emit_cabi_val_type(ty: &CAbiValType) -> String {
    match ty {
        CAbiValType::Bool => "CompValType::Bool".to_owned(),
        CAbiValType::S8 => "CompValType::S8".to_owned(),
        CAbiValType::U8 => "CompValType::U8".to_owned(),
        CAbiValType::S16 => "CompValType::S16".to_owned(),
        CAbiValType::U16 => "CompValType::U16".to_owned(),
        CAbiValType::S32 => "CompValType::S32".to_owned(),
        CAbiValType::U32 => "CompValType::U32".to_owned(),
        CAbiValType::S64 => "CompValType::S64".to_owned(),
        CAbiValType::U64 => "CompValType::U64".to_owned(),
        CAbiValType::F32 => "CompValType::F32".to_owned(),
        CAbiValType::F64 => "CompValType::F64".to_owned(),
        CAbiValType::Char => "CompValType::Char".to_owned(),
        CAbiValType::String => "CompValType::String".to_owned(),
        CAbiValType::Record(fs) => {
            let names: Vec<String> = fs.iter().map(|(n, _)| emit_kayo_str(n)).collect();
            let tys: Vec<String> = fs.iter().map(|(_, t)| emit_cabi_val_type(t)).collect();
            format!(
                "CompValType::Record {{ names: [{}], tys: [{}] }}",
                names.join(", "),
                tys.join(", ")
            )
        }
        CAbiValType::Variant(cases) => {
            let names: Vec<String> = cases.iter().map(|(n, _)| emit_kayo_str(n)).collect();
            let has_p: Vec<&str> = cases
                .iter()
                .map(|(_, t)| if t.is_some() { "true" } else { "false" })
                .collect();
            let tys: Vec<String> = cases
                .iter()
                .map(|(_, t)| match t {
                    Some(pt) => emit_cabi_val_type(pt),
                    None => "CompValType::Bool".to_owned(),
                })
                .collect();
            format!(
                "CompValType::Variant {{ names: [{}], has_payload: [{}], tys: [{}] }}",
                names.join(", "),
                has_p.join(", "),
                tys.join(", ")
            )
        }
        CAbiValType::List(inner) => format!("CompValType::List([{}])", emit_cabi_val_type(inner)),
        CAbiValType::Tuple(ts) => {
            let xs: Vec<String> = ts.iter().map(emit_cabi_val_type).collect();
            format!("CompValType::Tuple([{}])", xs.join(", "))
        }
        CAbiValType::Flags(names) => {
            let xs: Vec<String> = names.iter().map(|n| emit_kayo_str(n)).collect();
            format!("CompValType::Flags([{}])", xs.join(", "))
        }
        CAbiValType::Enum(names) => {
            let xs: Vec<String> = names.iter().map(|n| emit_kayo_str(n)).collect();
            format!("CompValType::Enum([{}])", xs.join(", "))
        }
        CAbiValType::Option(inner) => {
            format!("CompValType::Option([{}])", emit_cabi_val_type(inner))
        }
        CAbiValType::Result { ok, err } => {
            let ok_s = ok
                .as_deref()
                .map(emit_cabi_val_type)
                .unwrap_or_default();
            let err_s = err
                .as_deref()
                .map(emit_cabi_val_type)
                .unwrap_or_default();
            format!("CompValType::Result {{ ok: [{ok_s}], err: [{err_s}] }}")
        }
        CAbiValType::Own(id) => format!("CompValType::Own({id})"),
        CAbiValType::Borrow(id) => format!("CompValType::Borrow({id})"),
    }
}

pub(super) fn emit_cabi_val(v: &CAbiVal) -> String {
    match v {
        CAbiVal::Bool(b) => format!("CompVal::Bool({b})"),
        CAbiVal::S8(n) => format!("CompVal::S8({n})"),
        CAbiVal::U8(n) => format!("CompVal::U8({n})"),
        CAbiVal::S16(n) => format!("CompVal::S16({n})"),
        CAbiVal::U16(n) => format!("CompVal::U16({n})"),
        CAbiVal::S32(n) => format!("CompVal::S32({n})"),
        CAbiVal::U32(n) => format!("CompVal::U32({n})"),
        CAbiVal::S64(n) => {
            if *n == i64::MIN {
                "CompVal::S64(-9223372036854775807 - 1)".to_owned()
            } else {
                format!("CompVal::S64({n})")
            }
        }
        CAbiVal::U64(n) => format!("CompVal::U64({n})"),
        CAbiVal::F32(b) => format!("CompVal::F32({b})"),
        CAbiVal::F64(b) => format!("CompVal::F64({b})"),
        CAbiVal::Char(c) => format!("CompVal::Char({c})"),
        CAbiVal::String(bs) => format!("CompVal::String({})", emit_bytes_expr(bs)),
        CAbiVal::List(xs) => {
            let ps: Vec<String> = xs.iter().map(emit_cabi_val).collect();
            format!("CompVal::List([{}])", ps.join(", "))
        }
        CAbiVal::Record(fs) => {
            let names: Vec<String> = fs.iter().map(|(n, _)| emit_kayo_str(n)).collect();
            let vals: Vec<String> = fs.iter().map(|(_, val)| emit_cabi_val(val)).collect();
            format!(
                "CompVal::Record {{ names: [{}], vals: [{}] }}",
                names.join(", "),
                vals.join(", ")
            )
        }
        CAbiVal::Tuple(xs) => {
            let ps: Vec<String> = xs.iter().map(emit_cabi_val).collect();
            format!("CompVal::Tuple([{}])", ps.join(", "))
        }
        CAbiVal::Variant(case, pay) => {
            let ps = pay.as_deref().map(emit_cabi_val).unwrap_or_default();
            format!(
                "CompVal::Variant {{ case_name: {}, payload: [{ps}] }}",
                emit_kayo_str(case)
            )
        }
        CAbiVal::Enum(case) => format!("CompVal::Enum({})", emit_kayo_str(case)),
        CAbiVal::Option(opt) => {
            let ps = opt.as_deref().map(emit_cabi_val).unwrap_or_default();
            format!("CompVal::Option([{ps}])")
        }
        CAbiVal::ResultOk(pay) => {
            let ps = pay.as_deref().map(emit_cabi_val).unwrap_or_default();
            format!("CompVal::ResultOk([{ps}])")
        }
        CAbiVal::ResultErr(pay) => {
            let ps = pay.as_deref().map(emit_cabi_val).unwrap_or_default();
            format!("CompVal::ResultErr([{ps}])")
        }
        CAbiVal::Flags(fs) => {
            let ps: Vec<String> = fs.iter().map(|n| emit_kayo_str(n)).collect();
            format!("CompVal::Flags([{}])", ps.join(", "))
        }
    }
}

pub(super) fn emit_component_store_setup(out: &mut String, world: &CoreWorld) {
    // comp_insts
    out.push_str("    let comp_insts_0 = Map::empty();\n");
    for cid in 0..world.comp_inst_count {
        let next = cid + 1;
        let _ = writeln!(
            out,
            "    let comp_insts_{next} = Map::insert(comp_insts_{cid}, {cid}, new CompInst {{ handles: Map::empty(), next_slot: 1, free_slots: [], borrowed: 0, may_enter: true, may_leave: true }});"
        );
    }
    let _ = writeln!(
        out,
        "    let comp_insts = comp_insts_{};",
        world.comp_inst_count
    );

    // comp_funcs
    out.push_str("    let comp_funcs_0 = Map::empty();\n");
    for (addr, cf) in world.comp_funcs.iter().enumerate() {
        let ptys: Vec<String> = cf.param_tys.iter().map(emit_cabi_val_type).collect();
        let rtys: Vec<String> = cf.result_tys.iter().map(emit_cabi_val_type).collect();
        let next = addr + 1;
        let _ = writeln!(
            out,
            "    let comp_funcs_{next} = Map::insert(comp_funcs_{addr}, {addr}, new CompFuncInst {{ comp_id: {}, param_tys: [{}], result_tys: [{}], core_func: {}, opts: {} }});",
            cf.comp_id,
            ptys.join(", "),
            rtys.join(", "),
            cf.core_func,
            emit_canon_opts(&cf.opts),
        );
    }
    let _ = writeln!(
        out,
        "    let comp_funcs = comp_funcs_{};",
        world.comp_funcs.len()
    );

    // comp_res
    out.push_str("    let comp_res_0 = Map::empty();\n");
    for (rid, r) in world.comp_res.iter().enumerate() {
        let dt = match r.dtor_func {
            Some(a) => format!("Option::Some({a})"),
            None => "Option::None".to_owned(),
        };
        let next = rid + 1;
        let _ = writeln!(
            out,
            "    let comp_res_{next} = Map::insert(comp_res_{rid}, {rid}, new ResInfo {{ owner_comp: {}, dtor_func: {dt} }});",
            r.owner_comp,
        );
    }
    let _ = writeln!(out, "    let comp_res = comp_res_{};", world.comp_res.len());
}

pub(super) fn emit_store_func(f: &StoreFunc) -> String {
    match f {
        StoreFunc::Wasm {
            ty,
            module_idx,
            locals,
            body,
        } => {
            let locs: Vec<&str> = locals.iter().map(|t| t.kayo_name()).collect();
            let bs: Vec<String> = body.iter().map(super::wasm_driver::emit_instr).collect();
            format!(
                "FuncInst::Wasm {{ ty: {}, module_idx: {module_idx}, locals: [{}], body: [{}] }}",
                emit_func_type(ty),
                locs.join(", "),
                bs.join(", "),
            )
        }
        StoreFunc::CanonLower {
            comp_id,
            target_comp_func,
            opts,
            ty,
        } => format!(
            "FuncInst::CanonLower {{ comp_id: {comp_id}, target_comp_func: {target_comp_func}, opts: {}, ty: {} }}",
            emit_canon_opts(opts),
            emit_func_type(ty),
        ),
        StoreFunc::CanonResourceNew {
            comp_id,
            res_id,
            ty,
        } => format!(
            "FuncInst::CanonResourceNew {{ comp_id: {comp_id}, res_id: {res_id}, ty: {} }}",
            emit_func_type(ty),
        ),
        StoreFunc::CanonResourceDrop {
            comp_id,
            res_id,
            ty,
        } => format!(
            "FuncInst::CanonResourceDrop {{ comp_id: {comp_id}, res_id: {res_id}, ty: {} }}",
            emit_func_type(ty),
        ),
        StoreFunc::CanonResourceRep {
            comp_id,
            res_id,
            ty,
        } => format!(
            "FuncInst::CanonResourceRep {{ comp_id: {comp_id}, res_id: {res_id}, ty: {} }}",
            emit_func_type(ty),
        ),
    }
}

// ---------------------------------------------------------------------------
// Oracle Formatting & Canonical `CompVal` Projection
// ---------------------------------------------------------------------------

pub(super) fn format_comp_oracle_val(v: &WastOracleVal) -> Option<String> {
    Some(match v {
        WastOracleVal::CBool(b) => format!("cbool({b})"),
        WastOracleVal::CS8(n) => format!("cs8({n})"),
        WastOracleVal::CU8(n) => format!("cu8({n})"),
        WastOracleVal::CS16(n) => format!("cs16({n})"),
        WastOracleVal::CU16(n) => format!("cu16({n})"),
        WastOracleVal::CS32(n) => format!("cs32({n})"),
        WastOracleVal::CU32(n) => format!("cu32({n})"),
        WastOracleVal::CS64(n) => format!("cs64({n})"),
        WastOracleVal::CU64(n) => format!("cu64({n})"),
        WastOracleVal::CF32(b) => format!("cf32({b})"),
        WastOracleVal::CF64(b) => format!("cf64({b})"),
        WastOracleVal::CChar(c) => format!("cchar({c})"),
        WastOracleVal::CString(s) => format!("cstr({s:?})"),
        WastOracleVal::CList(xs) => {
            let ps: Vec<String> = xs
                .iter()
                .map(|x| format_comp_oracle_val(x).unwrap_or_default())
                .collect();
            format!("clist([{}])", ps.join(", "))
        }
        WastOracleVal::CRecord(fs) => {
            let ps: Vec<String> = fs
                .iter()
                .map(|(k, x)| {
                    format!(
                        "{k:?}:{}",
                        format_comp_oracle_val(x).unwrap_or_default()
                    )
                })
                .collect();
            format!("crecord({{{}}})", ps.join(", "))
        }
        WastOracleVal::CTuple(xs) => {
            let ps: Vec<String> = xs
                .iter()
                .map(|x| format_comp_oracle_val(x).unwrap_or_default())
                .collect();
            format!("ctuple([{}])", ps.join(", "))
        }
        WastOracleVal::CVariant(case, pay) => match pay {
            Some(p) => format!(
                "cvariant({case:?}, {})",
                format_comp_oracle_val(p).unwrap_or_default()
            ),
            None => format!("cvariant({case:?})"),
        },
        WastOracleVal::CEnum(case) => format!("cenum({case:?})"),
        WastOracleVal::COption(None) => "coption(none)".to_owned(),
        WastOracleVal::COption(Some(p)) => {
            format!("coption(some({}))", format_comp_oracle_val(p).unwrap_or_default())
        }
        WastOracleVal::CResult(Ok(None)) => "cresult(ok)".to_owned(),
        WastOracleVal::CResult(Ok(Some(p))) => format!(
            "cresult(ok({}))",
            format_comp_oracle_val(p).unwrap_or_default()
        ),
        WastOracleVal::CResult(Err(None)) => "cresult(err)".to_owned(),
        WastOracleVal::CResult(Err(Some(p))) => format!(
            "cresult(err({}))",
            format_comp_oracle_val(p).unwrap_or_default()
        ),
        WastOracleVal::CFlags(fs) => {
            let ps: Vec<String> = fs.iter().map(|s| format!("{s:?}")).collect();
            format!("cflags([{}])", ps.join(", "))
        }
        _ => return None,
    })
}

/// String-literal-aware top-level comma splitter.
pub(super) fn split_top_level_commas_aware(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0_usize;
    let mut start = 0_usize;
    let mut in_str = false;
    let mut escaped = false;
    for (i, ch) in s.char_indices() {
        if in_str {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        match ch {
            '"' => in_str = true,
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    if start < s.len() {
        out.push(&s[start..]);
    }
    out
}

fn parse_debug_str(piece: &str) -> Option<String> {
    let inner = piece.strip_prefix("str(\"")?.strip_suffix("\")")?;
    let mut out = String::new();
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        if ch != '\\' {
            out.push(ch);
            continue;
        }
        match chars.next()? {
            '\\' => out.push('\\'),
            '"' => out.push('"'),
            '\'' => out.push('\''),
            'n' => out.push('\n'),
            'r' => out.push('\r'),
            't' => out.push('\t'),
            '0' => out.push('\0'),
            'u' => {
                if chars.next()? != '{' {
                    return None;
                }
                let mut hex = String::new();
                for c in chars.by_ref() {
                    if c == '}' {
                        break;
                    }
                    hex.push(c);
                }
                let code = u32::from_str_radix(&hex, 16).ok()?;
                out.push(char::from_u32(code)?);
            }
            other => {
                out.push('\\');
                out.push(other);
            }
        }
    }
    Some(out)
}

#[expect(clippy::too_many_lines)]
pub(super) fn project_comp_val(piece: &str) -> Option<String> {
    let piece = piece.trim();
    if let Some(b) = piece
        .strip_prefix("ctor(CompVal::Bool(bool(")
        .and_then(|s| s.strip_suffix(")))"))
    {
        return Some(format!("cbool({b})"));
    }
    if let Some(n) = piece
        .strip_prefix("ctor(CompVal::S8(int(")
        .and_then(|s| s.strip_suffix(")))"))
    {
        return Some(format!("cs8({n})"));
    }
    if let Some(n) = piece
        .strip_prefix("ctor(CompVal::U8(int(")
        .and_then(|s| s.strip_suffix(")))"))
    {
        return Some(format!("cu8({n})"));
    }
    if let Some(n) = piece
        .strip_prefix("ctor(CompVal::S16(int(")
        .and_then(|s| s.strip_suffix(")))"))
    {
        return Some(format!("cs16({n})"));
    }
    if let Some(n) = piece
        .strip_prefix("ctor(CompVal::U16(int(")
        .and_then(|s| s.strip_suffix(")))"))
    {
        return Some(format!("cu16({n})"));
    }
    if let Some(n) = piece
        .strip_prefix("ctor(CompVal::S32(int(")
        .and_then(|s| s.strip_suffix(")))"))
    {
        return Some(format!("cs32({n})"));
    }
    if let Some(n) = piece
        .strip_prefix("ctor(CompVal::U32(int(")
        .and_then(|s| s.strip_suffix(")))"))
    {
        return Some(format!("cu32({n})"));
    }
    if let Some(n) = piece
        .strip_prefix("ctor(CompVal::S64(int(")
        .and_then(|s| s.strip_suffix(")))"))
    {
        return Some(format!("cs64({n})"));
    }
    if let Some(n) = piece
        .strip_prefix("ctor(CompVal::U64(int(")
        .and_then(|s| s.strip_suffix(")))"))
    {
        return Some(format!("cu64({n})"));
    }
    if let Some(n) = piece
        .strip_prefix("ctor(CompVal::F32(int(")
        .and_then(|s| s.strip_suffix(")))"))
    {
        return Some(format!("cf32({n})"));
    }
    if let Some(n) = piece
        .strip_prefix("ctor(CompVal::F64(int(")
        .and_then(|s| s.strip_suffix(")))"))
    {
        return Some(format!("cf64({n})"));
    }
    if let Some(n) = piece
        .strip_prefix("ctor(CompVal::Char(int(")
        .and_then(|s| s.strip_suffix(")))"))
    {
        return Some(format!("cchar({n})"));
    }
    if let Some(bs_str) = piece
        .strip_prefix("ctor(CompVal::String(bytes([")
        .and_then(|s| s.strip_suffix("])))"))
    {
        let mut raw = Vec::new();
        if !bs_str.trim().is_empty() {
            for b in bs_str.split(',') {
                raw.push(b.trim().parse::<u8>().ok()?);
            }
        }
        let s = String::from_utf8(raw).ok()?;
        return Some(format!("cstr({s:?})"));
    }
    if let Some(inner) = piece
        .strip_prefix("ctor(CompVal::List(list([")
        .and_then(|s| s.strip_suffix("])))"))
    {
        if inner.trim().is_empty() {
            return Some("clist([])".to_owned());
        }
        let mut ps = Vec::new();
        for p in split_top_level_commas_aware(inner) {
            ps.push(project_comp_val(p)?);
        }
        return Some(format!("clist([{}])", ps.join(", ")));
    }
    if let Some(inner) = piece
        .strip_prefix("ctor(CompVal::Tuple(list([")
        .and_then(|s| s.strip_suffix("])))"))
    {
        if inner.trim().is_empty() {
            return Some("ctuple([])".to_owned());
        }
        let mut ps = Vec::new();
        for p in split_top_level_commas_aware(inner) {
            ps.push(project_comp_val(p)?);
        }
        return Some(format!("ctuple([{}])", ps.join(", ")));
    }
    if let Some(inner) = piece
        .strip_prefix("ctor(CompVal::Enum(")
        .and_then(|s| s.strip_suffix("))"))
    {
        let s = parse_debug_str(inner)?;
        return Some(format!("cenum({s:?})"));
    }
    if let Some(inner) = piece
        .strip_prefix("ctor(CompVal::Flags(list([")
        .and_then(|s| s.strip_suffix("])))"))
    {
        if inner.trim().is_empty() {
            return Some("cflags([])".to_owned());
        }
        let mut ps = Vec::new();
        for p in split_top_level_commas_aware(inner) {
            let s = parse_debug_str(p.trim())?;
            ps.push(format!("{s:?}"));
        }
        return Some(format!("cflags([{}])", ps.join(", ")));
    }
    if let Some(inner) = piece
        .strip_prefix("ctor(CompVal::Option(list([")
        .and_then(|s| s.strip_suffix("])))"))
    {
        if inner.trim().is_empty() {
            return Some("coption(none)".to_owned());
        }
        return Some(format!("coption(some({}))", project_comp_val(inner)?));
    }
    if let Some(inner) = piece
        .strip_prefix("ctor(CompVal::ResultOk(list([")
        .and_then(|s| s.strip_suffix("])))"))
    {
        if inner.trim().is_empty() {
            return Some("cresult(ok)".to_owned());
        }
        return Some(format!("cresult(ok({}))", project_comp_val(inner)?));
    }
    if let Some(inner) = piece
        .strip_prefix("ctor(CompVal::ResultErr(list([")
        .and_then(|s| s.strip_suffix("])))"))
    {
        if inner.trim().is_empty() {
            return Some("cresult(err)".to_owned());
        }
        return Some(format!("cresult(err({}))", project_comp_val(inner)?));
    }
    if let Some(fields_str) = piece
        .strip_prefix("ctor_struct(CompVal::Record{")
        .and_then(|s| s.strip_suffix("})"))
    {
        let parts = split_top_level_commas_aware(fields_str);
        if parts.len() != 2 {
            return None;
        }
        let names_inner = parts[0]
            .trim()
            .strip_prefix("names: list([")?
            .strip_suffix("])")?;
        let vals_inner = parts[1]
            .trim()
            .strip_prefix("vals: list([")?
            .strip_suffix("])")?;
        let names: Vec<String> = if names_inner.trim().is_empty() {
            Vec::new()
        } else {
            split_top_level_commas_aware(names_inner)
                .into_iter()
                .map(|p| parse_debug_str(p.trim()))
                .collect::<Option<_>>()?
        };
        let vals: Vec<String> = if vals_inner.trim().is_empty() {
            Vec::new()
        } else {
            split_top_level_commas_aware(vals_inner)
                .into_iter()
                .map(project_comp_val)
                .collect::<Option<_>>()?
        };
        let pairs: Vec<String> = names
            .into_iter()
            .zip(vals)
            .map(|(k, v)| format!("{k:?}:{v}"))
            .collect();
        return Some(format!("crecord({{{}}})", pairs.join(", ")));
    }
    if let Some(fields_str) = piece
        .strip_prefix("ctor_struct(CompVal::Variant{")
        .and_then(|s| s.strip_suffix("})"))
    {
        let parts = split_top_level_commas_aware(fields_str);
        if parts.len() != 2 {
            return None;
        }
        let cname_str = parts[0].trim().strip_prefix("case_name: ")?;
        let cname = parse_debug_str(cname_str)?;
        let pay_inner = parts[1]
            .trim()
            .strip_prefix("payload: list([")?
            .strip_suffix("])")?;
        if pay_inner.trim().is_empty() {
            return Some(format!("cvariant({cname:?})"));
        }
        return Some(format!(
            "cvariant({cname:?}, {})",
            project_comp_val(pay_inner)?
        ));
    }
    None
}
