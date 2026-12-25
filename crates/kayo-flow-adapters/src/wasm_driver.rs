#![forbid(unsafe_code)]
//! Unified WebAssembly 2.0 Core + Component Model `.wast` vector driver & live `wasmtime 51`
//! reference oracle adapter.
//!
//! Parses real upstream WebAssembly `.wast` scripts via `wast 263`, encodes modules/components to
//! canonical binary bytes via `QuoteWat::encode()`, decodes them with `wasmparser 0.263`, and
//! compares `wasm.kayo` (`Wasm::run`) directly against live `wasmtime 51`
//! (`kayo_hooks::run_wast_script_oracle`).

use super::wasm_component::{
    CAbiVal, StoreCanonOpts, StoreCompFunc, StoreResInfo, TopCompInst, emit_cabi_val,
    emit_component_store_setup, emit_store_func, format_comp_oracle_val,
    instantiate_top_component, lookup_comp_export_func, project_comp_val,
    split_top_level_commas_aware, wast_val_to_cabi,
};
use super::{from_json, to_json, unknown_action};
use kayo_lang_core::lang::span::LangError;
use kayo_lang_flow::lang::core_eval::NormativeLimits;
use kayo_lang_flow::lang::flow::{PreparedVector, VectorProjection};
use kayo_lang_verify::lang::adapter_proto::{
    ActionPayload, EchoPayload, StepAdapter, StepEffect, StepOutcome,
};
use kayo_lang_verify::lang::compare::CanonicalOutcome;
use kayo_hooks::{WastActionOutcome, WastOracleVal, run_wast_script_oracle};
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use wasmparser::{
    BlockType as WpBlockType, ConstExpr as WpConstExpr, DataKind, ElementItems, ElementKind,
    ExternalKind, MemArgTarget, Operator, Parser, Payload, RefType as WpRefType, TypeRef, ValType as WpValType,
};
use wast::component::WastVal;
use wast::core::{AbstractHeapType, HeapType, NanPattern, WastArgCore, WastRetCore};
use wast::parser::{self, ParseBuffer};
use wast::{QuoteWat, Wast, WastArg, WastDirective, WastExecute, WastInvoke, WastRet, Wat};

/// Operator name in `wasm.kayo`; always an entry of [`OP_NAMES`].
type OpName = &'static str;

const OP_NAMES: [&str; 99] = [
    "CvtOp::F32ConvertI32S",
    "CvtOp::F32ConvertI32U",
    "CvtOp::F32ConvertI64S",
    "CvtOp::F32ConvertI64U",
    "CvtOp::F32DemoteF64",
    "CvtOp::F32ReinterpretI32",
    "CvtOp::F64ConvertI32S",
    "CvtOp::F64ConvertI32U",
    "CvtOp::F64ConvertI64S",
    "CvtOp::F64ConvertI64U",
    "CvtOp::F64PromoteF32",
    "CvtOp::F64ReinterpretI64",
    "CvtOp::I32ReinterpretF32",
    "CvtOp::I32TruncF32S",
    "CvtOp::I32TruncF32U",
    "CvtOp::I32TruncF64S",
    "CvtOp::I32TruncF64U",
    "CvtOp::I32WrapI64",
    "CvtOp::I64ExtendI32S",
    "CvtOp::I64ExtendI32U",
    "CvtOp::I64ReinterpretF64",
    "CvtOp::I64TruncF32S",
    "CvtOp::I64TruncF32U",
    "CvtOp::I64TruncF64S",
    "CvtOp::I64TruncF64U",
    "FBinOp::Add",
    "FBinOp::Copysign",
    "FBinOp::Div",
    "FBinOp::Max",
    "FBinOp::Min",
    "FBinOp::Mul",
    "FBinOp::Sub",
    "FRelOp::Eq",
    "FRelOp::Ge",
    "FRelOp::Gt",
    "FRelOp::Le",
    "FRelOp::Lt",
    "FRelOp::Ne",
    "FUnOp::Abs",
    "FUnOp::Ceil",
    "FUnOp::Floor",
    "FUnOp::Nearest",
    "FUnOp::Neg",
    "FUnOp::Sqrt",
    "FUnOp::Trunc",
    "IBinOp::Add",
    "IBinOp::And",
    "IBinOp::DivS",
    "IBinOp::DivU",
    "IBinOp::Mul",
    "IBinOp::Or",
    "IBinOp::RemS",
    "IBinOp::RemU",
    "IBinOp::Rotl",
    "IBinOp::Rotr",
    "IBinOp::Shl",
    "IBinOp::ShrS",
    "IBinOp::ShrU",
    "IBinOp::Sub",
    "IBinOp::Xor",
    "IRelOp::Eq",
    "IRelOp::GeS",
    "IRelOp::GeU",
    "IRelOp::GtS",
    "IRelOp::GtU",
    "IRelOp::LeS",
    "IRelOp::LeU",
    "IRelOp::LtS",
    "IRelOp::LtU",
    "IRelOp::Ne",
    "IUnOp::Clz",
    "IUnOp::Ctz",
    "IUnOp::Extend16S",
    "IUnOp::Extend32S",
    "IUnOp::Extend8S",
    "IUnOp::Popcnt",
    "LoadKind::F32",
    "LoadKind::F64",
    "LoadKind::I32",
    "LoadKind::I32Load16S",
    "LoadKind::I32Load16U",
    "LoadKind::I32Load8S",
    "LoadKind::I32Load8U",
    "LoadKind::I64",
    "LoadKind::I64Load16S",
    "LoadKind::I64Load16U",
    "LoadKind::I64Load32S",
    "LoadKind::I64Load32U",
    "LoadKind::I64Load8S",
    "LoadKind::I64Load8U",
    "StoreKind::F32",
    "StoreKind::F64",
    "StoreKind::I32",
    "StoreKind::I32Store16",
    "StoreKind::I32Store8",
    "StoreKind::I64",
    "StoreKind::I64Store16",
    "StoreKind::I64Store32",
    "StoreKind::I64Store8",
];

fn op_name<'de, D: Deserializer<'de>>(deserializer: D) -> Result<OpName, D::Error> {
    let name = String::deserialize(deserializer)?;
    OP_NAMES
        .into_iter()
        .find(|known| *known == name)
        .ok_or_else(|| D::Error::custom(format!("unknown Wasm operator `{name}`")))
}

mod hex_bytes {
    use serde::{Deserialize as _, Deserializer, Serializer, de::Error as _};
    use std::fmt::Write as _;

    pub(super) fn serialize<S: Serializer>(bytes: &[u8], serializer: S) -> Result<S::Ok, S::Error> {
        let mut out = String::with_capacity(bytes.len() * 2);
        for b in bytes {
            let _ = write!(out, "{b:02x}");
        }
        serializer.serialize_str(&out)
    }

    pub(super) fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<Vec<u8>, D::Error> {
        let text = String::deserialize(deserializer)?;
        let digit = |c: u8| {
            char::from(c)
                .to_digit(16)
                .and_then(|d| u8::try_from(d).ok())
                .ok_or_else(|| D::Error::custom("byte string is not hex"))
        };
        let (pairs, rest) = text.as_bytes().as_chunks::<2>();
        if !rest.is_empty() {
            return Err(D::Error::custom("byte string has an odd number of hex digits"));
        }
        pairs
            .iter()
            .map(|&[hi, lo]| Ok(digit(hi)? << 4 | digit(lo)?))
            .collect()
    }
}

// ---------------------------------------------------------------------------
// Decoded Core Wasm 2.0 binary model (from `wasmparser`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) enum CValType {
    I32,
    I64,
    F32,
    F64,
    FuncRef,
    ExternRef,
}

impl CValType {
    pub(super) fn kayo_name(self) -> &'static str {
        match self {
            Self::I32 => "ValType::I32",
            Self::I64 => "ValType::I64",
            Self::F32 => "ValType::F32",
            Self::F64 => "ValType::F64",
            Self::FuncRef => "ValType::FuncRef",
            Self::ExternRef => "ValType::ExternRef",
        }
    }

    fn default_val(self) -> CVal {
        match self {
            Self::I32 => CVal::I32(0),
            Self::I64 => CVal::I64(0),
            Self::F32 => CVal::F32(0),
            Self::F64 => CVal::F64(0),
            Self::FuncRef => CVal::FuncRef(None),
            Self::ExternRef => CVal::ExternRef(None),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) enum CVal {
    I32(u32),
    I64(u64),
    F32(u32),
    F64(u64),
    FuncRef(Option<u32>),
    ExternRef(Option<u32>),
}

impl CVal {
    fn to_kayo(self) -> String {
        match self {
            Self::I32(v) => format!("Val::I32({v})"),
            Self::I64(v) => format!("Val::I64({v})"),
            Self::F32(v) => format!("Val::F32({v})"),
            Self::F64(v) => format!("Val::F64({v})"),
            Self::FuncRef(None) => "Val::FuncRef(Option::None)".to_owned(),
            Self::FuncRef(Some(a)) => format!("Val::FuncRef(Option::Some({a}))"),
            Self::ExternRef(None) => "Val::ExternRef(Option::None)".to_owned(),
            Self::ExternRef(Some(id)) => format!("Val::ExternRef(Option::Some({id}))"),
        }
    }

    fn ty(self) -> CValType {
        match self {
            Self::I32(_) => CValType::I32,
            Self::I64(_) => CValType::I64,
            Self::F32(_) => CValType::F32,
            Self::F64(_) => CValType::F64,
            Self::FuncRef(_) => CValType::FuncRef,
            Self::ExternRef(_) => CValType::ExternRef,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct CFuncType {
    pub(super) params: Vec<CValType>,
    pub(super) results: Vec<CValType>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
enum CImportKind {
    Func(CFuncType),
    Table(CTableDecl),
    Memory(CMemDecl),
    Global { mutable: bool, ty: CValType },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct CImport {
    module: String,
    name: String,
    kind: CImportKind,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct CTableDecl {
    elem_ty: CValType,
    min: u32,
    max: Option<u32>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct CMemDecl {
    min_pages: u64,
    max_pages: Option<u64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
enum ConstOp {
    I32Const(i32),
    I64Const(i64),
    F32Const(u32),
    F64Const(u64),
    GlobalGet(u32),
    RefNull(CValType),
    RefFunc(u32),
    I32Add,
    I32Sub,
    I32Mul,
    I64Add,
    I64Sub,
    I64Mul,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct CGlobalDecl {
    mutable: bool,
    init: Vec<ConstOp>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
enum CElemMode {
    Passive,
    Declared,
    Active { table_idx: u32, offset: Vec<ConstOp> },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct CElemDecl {
    elem_ty: CValType,
    mode: CElemMode,
    items: Vec<Vec<ConstOp>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
enum CDataMode {
    Passive,
    Active { mem_idx: u32, offset: Vec<ConstOp> },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct CDataDecl {
    mode: CDataMode,
    #[serde(with = "hex_bytes")]
    bytes: Vec<u8>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct CFuncBody {
    type_idx: u32,
    locals: Vec<CValType>,
    body: Vec<CInstr>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) enum CInstr {
    Unreachable,
    Nop,
    Block {
        param_arity: u32,
        result_arity: u32,
        body: Vec<Self>,
    },
    Loop {
        param_arity: u32,
        result_arity: u32,
        body: Vec<Self>,
    },
    If {
        param_arity: u32,
        result_arity: u32,
        then_body: Vec<Self>,
        else_body: Vec<Self>,
    },
    Br(u32),
    BrIf(u32),
    BrTable {
        labels: Vec<u32>,
        default_label: u32,
    },
    Return,
    Call(u32),
    CallIndirect {
        type_idx: u32,
        table_idx: u32,
    },
    ReturnCall(u32),
    ReturnCallIndirect {
        type_idx: u32,
        table_idx: u32,
    },
    Drop,
    Select,
    LocalGet(u32),
    LocalSet(u32),
    LocalTee(u32),
    GlobalGet(u32),
    GlobalSet(u32),
    TableGet(u32),
    TableSet(u32),
    TableSize(u32),
    TableGrow(u32),
    TableFill(u32),
    TableCopy {
        dst: u32,
        src: u32,
    },
    TableInit {
        table: u32,
        elem: u32,
    },
    ElemDrop(u32),
    RefNull(CValType),
    RefIsNull,
    RefFunc(u32),
    Load {
        #[serde(deserialize_with = "op_name")]
        kind: OpName,
        align: u32,
        offset: u64,
    },
    Store {
        #[serde(deserialize_with = "op_name")]
        kind: OpName,
        align: u32,
        offset: u64,
    },
    MemorySize,
    MemoryGrow,
    MemoryFill,
    MemoryCopy,
    MemoryInit(u32),
    DataDrop(u32),
    Const(CVal),
    I32Eqz,
    I64Eqz,
    I32UnOp(#[serde(deserialize_with = "op_name")] OpName),
    I64UnOp(#[serde(deserialize_with = "op_name")] OpName),
    I32BinOp(#[serde(deserialize_with = "op_name")] OpName),
    I64BinOp(#[serde(deserialize_with = "op_name")] OpName),
    I32RelOp(#[serde(deserialize_with = "op_name")] OpName),
    I64RelOp(#[serde(deserialize_with = "op_name")] OpName),
    F32UnOp(#[serde(deserialize_with = "op_name")] OpName),
    F64UnOp(#[serde(deserialize_with = "op_name")] OpName),
    F32BinOp(#[serde(deserialize_with = "op_name")] OpName),
    F64BinOp(#[serde(deserialize_with = "op_name")] OpName),
    F32RelOp(#[serde(deserialize_with = "op_name")] OpName),
    F64RelOp(#[serde(deserialize_with = "op_name")] OpName),
    Cvt(#[serde(deserialize_with = "op_name")] OpName),
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) enum CExportKind {
    Func(u32),
    Table(u32),
    Memory(u32),
    Global(u32),
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct DecodedCoreModule {
    types: Vec<CFuncType>,
    imports: Vec<CImport>,
    func_type_indices: Vec<u32>,
    tables: Vec<CTableDecl>,
    mems: Vec<CMemDecl>,
    globals: Vec<CGlobalDecl>,
    exports: BTreeMap<String, CExportKind>,
    start: Option<u32>,
    elems: Vec<CElemDecl>,
    datas: Vec<CDataDecl>,
    funcs: Vec<CFuncBody>,
}

fn wp_val_type(vt: WpValType) -> Result<CValType, String> {
    match vt {
        WpValType::I32 => Ok(CValType::I32),
        WpValType::I64 => Ok(CValType::I64),
        WpValType::F32 => Ok(CValType::F32),
        WpValType::F64 => Ok(CValType::F64),
        WpValType::Ref(r) => wp_ref_type(r),
        other @ WpValType::V128 => Err(format!("unsupported core valtype: {other:?}")),
    }
}

fn wp_ref_type(rt: WpRefType) -> Result<CValType, String> {
    if rt.is_func_ref() {
        Ok(CValType::FuncRef)
    } else if rt.is_extern_ref() {
        Ok(CValType::ExternRef)
    } else {
        Err(format!("unsupported core ref type: {rt:?}"))
    }
}

fn decode_const_expr(ce: &WpConstExpr<'_>) -> Result<Vec<ConstOp>, String> {
    let mut ops = Vec::new();
    let mut reader = ce.get_operators_reader();
    while !reader.eof() {
        let op = reader.read().map_err(|e| format!("const expr read: {e}"))?;
        match op {
            Operator::I32Const { value } => ops.push(ConstOp::I32Const(value)),
            Operator::I64Const { value } => ops.push(ConstOp::I64Const(value)),
            Operator::F32Const { value } => ops.push(ConstOp::F32Const(value.bits())),
            Operator::F64Const { value } => ops.push(ConstOp::F64Const(value.bits())),
            Operator::GlobalGet { global_index } => ops.push(ConstOp::GlobalGet(global_index)),
            Operator::RefNull { hty } => {
                let ty = match hty {
                    wasmparser::HeapType::Abstract {
                        ty: wasmparser::AbstractHeapType::Extern,
                        ..
                    } => CValType::ExternRef,
                    _ => CValType::FuncRef,
                };
                ops.push(ConstOp::RefNull(ty));
            }
            Operator::RefFunc { function_index } => ops.push(ConstOp::RefFunc(function_index)),
            Operator::I32Add => ops.push(ConstOp::I32Add),
            Operator::I32Sub => ops.push(ConstOp::I32Sub),
            Operator::I32Mul => ops.push(ConstOp::I32Mul),
            Operator::I64Add => ops.push(ConstOp::I64Add),
            Operator::I64Sub => ops.push(ConstOp::I64Sub),
            Operator::I64Mul => ops.push(ConstOp::I64Mul),
            Operator::End => break,
            other => return Err(format!("unsupported const expr operator: {other:?}")),
        }
    }
    Ok(ops)
}

fn resolve_block_arity(bt: WpBlockType, types: &[CFuncType]) -> Result<(u32, u32), String> {
    match bt {
        WpBlockType::Empty => Ok((0, 0)),
        WpBlockType::Type(_) => Ok((0, 1)),
        WpBlockType::FuncType(idx) => {
            let ft = types
                .get(idx as usize)
                .ok_or_else(|| format!("block type index {idx} out of range"))?;
            Ok((
                u32::try_from(ft.params.len()).unwrap_or(0),
                u32::try_from(ft.results.len()).unwrap_or(0),
            ))
        }
    }
}

enum OpenBlock {
    Function(Vec<CInstr>),
    Block {
        param_arity: u32,
        result_arity: u32,
        body: Vec<CInstr>,
    },
    Loop {
        param_arity: u32,
        result_arity: u32,
        body: Vec<CInstr>,
    },
    If {
        param_arity: u32,
        result_arity: u32,
        then_body: Vec<CInstr>,
        else_body: Vec<CInstr>,
        in_else: bool,
    },
}

impl OpenBlock {
    fn push(&mut self, instr: CInstr) {
        match self {
            Self::Function(v) | Self::Block { body: v, .. } | Self::Loop { body: v, .. } => {
                v.push(instr);
            }
            Self::If {
                then_body,
                else_body,
                in_else,
                ..
            } => {
                if *in_else {
                    else_body.push(instr);
                } else {
                    then_body.push(instr);
                }
            }
        }
    }
}

/// Checks the memory index of an instruction: `wasm.kayo` instructions always use memory 0.
fn memory0(index: u32) -> Result<(), String> {
    if index == 0 {
        Ok(())
    } else {
        Err(format!("unsupported instruction on memory {index}; only memory 0 is supported"))
    }
}

fn memarg0(memarg: wasmparser::MemArg) -> Result<(u32, u64), String> {
    match memarg.target {
        MemArgTarget::Memory(index) => memory0(index)?,
        MemArgTarget::Array(ty) => return Err(format!("unsupported access to an array of type {ty}")),
    }
    Ok((u32::from(memarg.align), memarg.offset))
}

fn load(kind: OpName, memarg: wasmparser::MemArg) -> Result<CInstr, String> {
    let (align, offset) = memarg0(memarg)?;
    Ok(CInstr::Load { kind, align, offset })
}

fn store(kind: OpName, memarg: wasmparser::MemArg) -> Result<CInstr, String> {
    let (align, offset) = memarg0(memarg)?;
    Ok(CInstr::Store { kind, align, offset })
}

#[expect(clippy::too_many_lines)]
fn decode_func_body(
    body: &wasmparser::FunctionBody<'_>,
    type_idx: u32,
    types: &[CFuncType],
) -> Result<CFuncBody, String> {
    let mut locals = Vec::new();
    let local_reader = body
        .get_locals_reader()
        .map_err(|e| format!("locals reader: {e}"))?;
    for pair in local_reader {
        let (count, vt) = pair.map_err(|e| format!("local decl: {e}"))?;
        let cvt = wp_val_type(vt)?;
        for _ in 0..count {
            locals.push(cvt);
        }
    }

    let mut stack = vec![OpenBlock::Function(Vec::new())];
    let mut reader = body
        .get_operators_reader()
        .map_err(|e| format!("operators reader: {e}"))?;

    while !reader.eof() {
        let op = reader.read().map_err(|e| format!("operator read: {e}"))?;
        let instr = match op {
            Operator::Block { blockty } => {
                let (param_arity, result_arity) = resolve_block_arity(blockty, types)?;
                stack.push(OpenBlock::Block {
                    param_arity,
                    result_arity,
                    body: Vec::new(),
                });
                continue;
            }
            Operator::Loop { blockty } => {
                let (param_arity, result_arity) = resolve_block_arity(blockty, types)?;
                stack.push(OpenBlock::Loop {
                    param_arity,
                    result_arity,
                    body: Vec::new(),
                });
                continue;
            }
            Operator::If { blockty } => {
                let (param_arity, result_arity) = resolve_block_arity(blockty, types)?;
                stack.push(OpenBlock::If {
                    param_arity,
                    result_arity,
                    then_body: Vec::new(),
                    else_body: Vec::new(),
                    in_else: false,
                });
                continue;
            }
            Operator::Else => {
                if let Some(OpenBlock::If { in_else, .. }) = stack.last_mut() {
                    *in_else = true;
                } else {
                    return Err("`else` without matching `if`".to_owned());
                }
                continue;
            }
            Operator::End => {
                let popped = stack.pop().ok_or_else(|| "unbalanced `end`".to_owned())?;
                match popped {
                    OpenBlock::Function(instrs) => {
                        return Ok(CFuncBody {
                            type_idx,
                            locals,
                            body: instrs,
                        });
                    }
                    OpenBlock::Block {
                        param_arity,
                        result_arity,
                        body,
                    } => CInstr::Block {
                        param_arity,
                        result_arity,
                        body,
                    },
                    OpenBlock::Loop {
                        param_arity,
                        result_arity,
                        body,
                    } => CInstr::Loop {
                        param_arity,
                        result_arity,
                        body,
                    },
                    OpenBlock::If {
                        param_arity,
                        result_arity,
                        then_body,
                        else_body,
                        ..
                    } => CInstr::If {
                        param_arity,
                        result_arity,
                        then_body,
                        else_body,
                    },
                }
            }
            Operator::Unreachable => CInstr::Unreachable,
            Operator::Nop => CInstr::Nop,
            Operator::Br { relative_depth } => CInstr::Br(relative_depth),
            Operator::BrIf { relative_depth } => CInstr::BrIf(relative_depth),
            Operator::BrTable { targets } => {
                let mut labels = Vec::new();
                for t in targets.targets() {
                    labels.push(t.map_err(|e| format!("br_table target: {e}"))?);
                }
                CInstr::BrTable {
                    labels,
                    default_label: targets.default(),
                }
            }
            Operator::Return => CInstr::Return,
            Operator::Call { function_index } => CInstr::Call(function_index),
            Operator::CallIndirect {
                type_index,
                table_index,
                ..
            } => CInstr::CallIndirect {
                type_idx: type_index,
                table_idx: table_index,
            },
            Operator::ReturnCall { function_index } => CInstr::ReturnCall(function_index),
            Operator::ReturnCallIndirect {
                type_index,
                table_index,
            } => CInstr::ReturnCallIndirect {
                type_idx: type_index,
                table_idx: table_index,
            },
            Operator::Drop => CInstr::Drop,
            Operator::Select | Operator::TypedSelect { .. } => CInstr::Select,
            Operator::LocalGet { local_index } => CInstr::LocalGet(local_index),
            Operator::LocalSet { local_index } => CInstr::LocalSet(local_index),
            Operator::LocalTee { local_index } => CInstr::LocalTee(local_index),
            Operator::GlobalGet { global_index } => CInstr::GlobalGet(global_index),
            Operator::GlobalSet { global_index } => CInstr::GlobalSet(global_index),
            Operator::TableGet { table } => CInstr::TableGet(table),
            Operator::TableSet { table } => CInstr::TableSet(table),
            Operator::TableSize { table } => CInstr::TableSize(table),
            Operator::TableGrow { table } => CInstr::TableGrow(table),
            Operator::TableFill { table } => CInstr::TableFill(table),
            Operator::TableCopy {
                dst_table,
                src_table,
            } => CInstr::TableCopy {
                dst: dst_table,
                src: src_table,
            },
            Operator::TableInit { elem_index, table } => CInstr::TableInit {
                table,
                elem: elem_index,
            },
            Operator::ElemDrop { elem_index } => CInstr::ElemDrop(elem_index),
            Operator::RefNull { hty } => {
                let ty = match hty {
                    wasmparser::HeapType::Abstract {
                        ty: wasmparser::AbstractHeapType::Extern,
                        ..
                    } => CValType::ExternRef,
                    _ => CValType::FuncRef,
                };
                CInstr::RefNull(ty)
            }
            Operator::RefIsNull => CInstr::RefIsNull,
            Operator::RefFunc { function_index } => CInstr::RefFunc(function_index),
            Operator::I32Load { memarg } => load("LoadKind::I32", memarg)?,
            Operator::I64Load { memarg } => load("LoadKind::I64", memarg)?,
            Operator::F32Load { memarg } => load("LoadKind::F32", memarg)?,
            Operator::F64Load { memarg } => load("LoadKind::F64", memarg)?,
            Operator::I32Load8S { memarg } => load("LoadKind::I32Load8S", memarg)?,
            Operator::I32Load8U { memarg } => load("LoadKind::I32Load8U", memarg)?,
            Operator::I32Load16S { memarg } => load("LoadKind::I32Load16S", memarg)?,
            Operator::I32Load16U { memarg } => load("LoadKind::I32Load16U", memarg)?,
            Operator::I64Load8S { memarg } => load("LoadKind::I64Load8S", memarg)?,
            Operator::I64Load8U { memarg } => load("LoadKind::I64Load8U", memarg)?,
            Operator::I64Load16S { memarg } => load("LoadKind::I64Load16S", memarg)?,
            Operator::I64Load16U { memarg } => load("LoadKind::I64Load16U", memarg)?,
            Operator::I64Load32S { memarg } => load("LoadKind::I64Load32S", memarg)?,
            Operator::I64Load32U { memarg } => load("LoadKind::I64Load32U", memarg)?,
            Operator::I32Store { memarg } => store("StoreKind::I32", memarg)?,
            Operator::I64Store { memarg } => store("StoreKind::I64", memarg)?,
            Operator::F32Store { memarg } => store("StoreKind::F32", memarg)?,
            Operator::F64Store { memarg } => store("StoreKind::F64", memarg)?,
            Operator::I32Store8 { memarg } => store("StoreKind::I32Store8", memarg)?,
            Operator::I32Store16 { memarg } => store("StoreKind::I32Store16", memarg)?,
            Operator::I64Store8 { memarg } => store("StoreKind::I64Store8", memarg)?,
            Operator::I64Store16 { memarg } => store("StoreKind::I64Store16", memarg)?,
            Operator::I64Store32 { memarg } => store("StoreKind::I64Store32", memarg)?,
            Operator::MemorySize { mem } => {
                memory0(mem)?;
                CInstr::MemorySize
            }
            Operator::MemoryGrow { mem } => {
                memory0(mem)?;
                CInstr::MemoryGrow
            }
            Operator::MemoryFill { mem } => {
                memory0(mem)?;
                CInstr::MemoryFill
            }
            Operator::MemoryCopy { dst_mem, src_mem } => {
                memory0(dst_mem)?;
                memory0(src_mem)?;
                CInstr::MemoryCopy
            }
            Operator::MemoryInit { data_index, mem } => {
                memory0(mem)?;
                CInstr::MemoryInit(data_index)
            }
            Operator::DataDrop { data_index } => CInstr::DataDrop(data_index),
            Operator::I32Const { value } => CInstr::Const(CVal::I32(value.cast_unsigned())),
            Operator::I64Const { value } => CInstr::Const(CVal::I64(value.cast_unsigned())),
            Operator::F32Const { value } => CInstr::Const(CVal::F32(value.bits())),
            Operator::F64Const { value } => CInstr::Const(CVal::F64(value.bits())),
            Operator::I32Eqz => CInstr::I32Eqz,
            Operator::I64Eqz => CInstr::I64Eqz,
            Operator::I32Clz => CInstr::I32UnOp("IUnOp::Clz"),
            Operator::I32Ctz => CInstr::I32UnOp("IUnOp::Ctz"),
            Operator::I32Popcnt => CInstr::I32UnOp("IUnOp::Popcnt"),
            Operator::I32Extend8S => CInstr::I32UnOp("IUnOp::Extend8S"),
            Operator::I32Extend16S => CInstr::I32UnOp("IUnOp::Extend16S"),
            Operator::I64Clz => CInstr::I64UnOp("IUnOp::Clz"),
            Operator::I64Ctz => CInstr::I64UnOp("IUnOp::Ctz"),
            Operator::I64Popcnt => CInstr::I64UnOp("IUnOp::Popcnt"),
            Operator::I64Extend8S => CInstr::I64UnOp("IUnOp::Extend8S"),
            Operator::I64Extend16S => CInstr::I64UnOp("IUnOp::Extend16S"),
            Operator::I64Extend32S => CInstr::I64UnOp("IUnOp::Extend32S"),
            Operator::I32Add => CInstr::I32BinOp("IBinOp::Add"),
            Operator::I32Sub => CInstr::I32BinOp("IBinOp::Sub"),
            Operator::I32Mul => CInstr::I32BinOp("IBinOp::Mul"),
            Operator::I32DivU => CInstr::I32BinOp("IBinOp::DivU"),
            Operator::I32DivS => CInstr::I32BinOp("IBinOp::DivS"),
            Operator::I32RemU => CInstr::I32BinOp("IBinOp::RemU"),
            Operator::I32RemS => CInstr::I32BinOp("IBinOp::RemS"),
            Operator::I32And => CInstr::I32BinOp("IBinOp::And"),
            Operator::I32Or => CInstr::I32BinOp("IBinOp::Or"),
            Operator::I32Xor => CInstr::I32BinOp("IBinOp::Xor"),
            Operator::I32Shl => CInstr::I32BinOp("IBinOp::Shl"),
            Operator::I32ShrU => CInstr::I32BinOp("IBinOp::ShrU"),
            Operator::I32ShrS => CInstr::I32BinOp("IBinOp::ShrS"),
            Operator::I32Rotl => CInstr::I32BinOp("IBinOp::Rotl"),
            Operator::I32Rotr => CInstr::I32BinOp("IBinOp::Rotr"),
            Operator::I64Add => CInstr::I64BinOp("IBinOp::Add"),
            Operator::I64Sub => CInstr::I64BinOp("IBinOp::Sub"),
            Operator::I64Mul => CInstr::I64BinOp("IBinOp::Mul"),
            Operator::I64DivU => CInstr::I64BinOp("IBinOp::DivU"),
            Operator::I64DivS => CInstr::I64BinOp("IBinOp::DivS"),
            Operator::I64RemU => CInstr::I64BinOp("IBinOp::RemU"),
            Operator::I64RemS => CInstr::I64BinOp("IBinOp::RemS"),
            Operator::I64And => CInstr::I64BinOp("IBinOp::And"),
            Operator::I64Or => CInstr::I64BinOp("IBinOp::Or"),
            Operator::I64Xor => CInstr::I64BinOp("IBinOp::Xor"),
            Operator::I64Shl => CInstr::I64BinOp("IBinOp::Shl"),
            Operator::I64ShrU => CInstr::I64BinOp("IBinOp::ShrU"),
            Operator::I64ShrS => CInstr::I64BinOp("IBinOp::ShrS"),
            Operator::I64Rotl => CInstr::I64BinOp("IBinOp::Rotl"),
            Operator::I64Rotr => CInstr::I64BinOp("IBinOp::Rotr"),
            Operator::I32Eq => CInstr::I32RelOp("IRelOp::Eq"),
            Operator::I32Ne => CInstr::I32RelOp("IRelOp::Ne"),
            Operator::I32LtU => CInstr::I32RelOp("IRelOp::LtU"),
            Operator::I32LtS => CInstr::I32RelOp("IRelOp::LtS"),
            Operator::I32GtU => CInstr::I32RelOp("IRelOp::GtU"),
            Operator::I32GtS => CInstr::I32RelOp("IRelOp::GtS"),
            Operator::I32LeU => CInstr::I32RelOp("IRelOp::LeU"),
            Operator::I32LeS => CInstr::I32RelOp("IRelOp::LeS"),
            Operator::I32GeU => CInstr::I32RelOp("IRelOp::GeU"),
            Operator::I32GeS => CInstr::I32RelOp("IRelOp::GeS"),
            Operator::I64Eq => CInstr::I64RelOp("IRelOp::Eq"),
            Operator::I64Ne => CInstr::I64RelOp("IRelOp::Ne"),
            Operator::I64LtU => CInstr::I64RelOp("IRelOp::LtU"),
            Operator::I64LtS => CInstr::I64RelOp("IRelOp::LtS"),
            Operator::I64GtU => CInstr::I64RelOp("IRelOp::GtU"),
            Operator::I64GtS => CInstr::I64RelOp("IRelOp::GtS"),
            Operator::I64LeU => CInstr::I64RelOp("IRelOp::LeU"),
            Operator::I64LeS => CInstr::I64RelOp("IRelOp::LeS"),
            Operator::I64GeU => CInstr::I64RelOp("IRelOp::GeU"),
            Operator::I64GeS => CInstr::I64RelOp("IRelOp::GeS"),
            Operator::F32Abs => CInstr::F32UnOp("FUnOp::Abs"),
            Operator::F32Neg => CInstr::F32UnOp("FUnOp::Neg"),
            Operator::F32Ceil => CInstr::F32UnOp("FUnOp::Ceil"),
            Operator::F32Floor => CInstr::F32UnOp("FUnOp::Floor"),
            Operator::F32Trunc => CInstr::F32UnOp("FUnOp::Trunc"),
            Operator::F32Nearest => CInstr::F32UnOp("FUnOp::Nearest"),
            Operator::F32Sqrt => CInstr::F32UnOp("FUnOp::Sqrt"),
            Operator::F64Abs => CInstr::F64UnOp("FUnOp::Abs"),
            Operator::F64Neg => CInstr::F64UnOp("FUnOp::Neg"),
            Operator::F64Ceil => CInstr::F64UnOp("FUnOp::Ceil"),
            Operator::F64Floor => CInstr::F64UnOp("FUnOp::Floor"),
            Operator::F64Trunc => CInstr::F64UnOp("FUnOp::Trunc"),
            Operator::F64Nearest => CInstr::F64UnOp("FUnOp::Nearest"),
            Operator::F64Sqrt => CInstr::F64UnOp("FUnOp::Sqrt"),
            Operator::F32Add => CInstr::F32BinOp("FBinOp::Add"),
            Operator::F32Sub => CInstr::F32BinOp("FBinOp::Sub"),
            Operator::F32Mul => CInstr::F32BinOp("FBinOp::Mul"),
            Operator::F32Div => CInstr::F32BinOp("FBinOp::Div"),
            Operator::F32Min => CInstr::F32BinOp("FBinOp::Min"),
            Operator::F32Max => CInstr::F32BinOp("FBinOp::Max"),
            Operator::F32Copysign => CInstr::F32BinOp("FBinOp::Copysign"),
            Operator::F64Add => CInstr::F64BinOp("FBinOp::Add"),
            Operator::F64Sub => CInstr::F64BinOp("FBinOp::Sub"),
            Operator::F64Mul => CInstr::F64BinOp("FBinOp::Mul"),
            Operator::F64Div => CInstr::F64BinOp("FBinOp::Div"),
            Operator::F64Min => CInstr::F64BinOp("FBinOp::Min"),
            Operator::F64Max => CInstr::F64BinOp("FBinOp::Max"),
            Operator::F64Copysign => CInstr::F64BinOp("FBinOp::Copysign"),
            Operator::F32Eq => CInstr::F32RelOp("FRelOp::Eq"),
            Operator::F32Ne => CInstr::F32RelOp("FRelOp::Ne"),
            Operator::F32Lt => CInstr::F32RelOp("FRelOp::Lt"),
            Operator::F32Gt => CInstr::F32RelOp("FRelOp::Gt"),
            Operator::F32Le => CInstr::F32RelOp("FRelOp::Le"),
            Operator::F32Ge => CInstr::F32RelOp("FRelOp::Ge"),
            Operator::F64Eq => CInstr::F64RelOp("FRelOp::Eq"),
            Operator::F64Ne => CInstr::F64RelOp("FRelOp::Ne"),
            Operator::F64Lt => CInstr::F64RelOp("FRelOp::Lt"),
            Operator::F64Gt => CInstr::F64RelOp("FRelOp::Gt"),
            Operator::F64Le => CInstr::F64RelOp("FRelOp::Le"),
            Operator::F64Ge => CInstr::F64RelOp("FRelOp::Ge"),
            Operator::I32WrapI64 => CInstr::Cvt("CvtOp::I32WrapI64"),
            Operator::I64ExtendI32S => CInstr::Cvt("CvtOp::I64ExtendI32S"),
            Operator::I64ExtendI32U => CInstr::Cvt("CvtOp::I64ExtendI32U"),
            Operator::F32DemoteF64 => CInstr::Cvt("CvtOp::F32DemoteF64"),
            Operator::F64PromoteF32 => CInstr::Cvt("CvtOp::F64PromoteF32"),
            Operator::F32ConvertI32S => CInstr::Cvt("CvtOp::F32ConvertI32S"),
            Operator::F32ConvertI32U => CInstr::Cvt("CvtOp::F32ConvertI32U"),
            Operator::F32ConvertI64S => CInstr::Cvt("CvtOp::F32ConvertI64S"),
            Operator::F32ConvertI64U => CInstr::Cvt("CvtOp::F32ConvertI64U"),
            Operator::F64ConvertI32S => CInstr::Cvt("CvtOp::F64ConvertI32S"),
            Operator::F64ConvertI32U => CInstr::Cvt("CvtOp::F64ConvertI32U"),
            Operator::F64ConvertI64S => CInstr::Cvt("CvtOp::F64ConvertI64S"),
            Operator::F64ConvertI64U => CInstr::Cvt("CvtOp::F64ConvertI64U"),
            Operator::I32TruncF32S => CInstr::Cvt("CvtOp::I32TruncF32S"),
            Operator::I32TruncF32U => CInstr::Cvt("CvtOp::I32TruncF32U"),
            Operator::I32TruncF64S => CInstr::Cvt("CvtOp::I32TruncF64S"),
            Operator::I32TruncF64U => CInstr::Cvt("CvtOp::I32TruncF64U"),
            Operator::I64TruncF32S => CInstr::Cvt("CvtOp::I64TruncF32S"),
            Operator::I64TruncF32U => CInstr::Cvt("CvtOp::I64TruncF32U"),
            Operator::I64TruncF64S => CInstr::Cvt("CvtOp::I64TruncF64S"),
            Operator::I64TruncF64U => CInstr::Cvt("CvtOp::I64TruncF64U"),
            Operator::I32ReinterpretF32 => CInstr::Cvt("CvtOp::I32ReinterpretF32"),
            Operator::I64ReinterpretF64 => CInstr::Cvt("CvtOp::I64ReinterpretF64"),
            Operator::F32ReinterpretI32 => CInstr::Cvt("CvtOp::F32ReinterpretI32"),
            Operator::F64ReinterpretI64 => CInstr::Cvt("CvtOp::F64ReinterpretI64"),
            other => return Err(format!("unsupported core Wasm operator: {other:?}")),
        };
        if let Some(top) = stack.last_mut() {
            top.push(instr);
        }
    }
    Err("function body ended without `end`".to_owned())
}

/// Largest linear memory, in bytes, that the driver materialises for one memory and for all
/// memories of one script world; equals the oracle's per-store memory ceiling.
pub(super) const MAX_DRIVER_MEMORY_BYTES: usize = kayo_hooks::guest::DEFAULT_MAX_MEMORY_BYTES;
/// Largest initial table size, in elements, that the driver materialises.
pub(super) const MAX_DRIVER_TABLE_ELEMENTS: usize = kayo_hooks::guest::DEFAULT_MAX_TABLE_ELEMENTS;
const WASM_PAGE_BYTES: usize = 65_536;

fn check_memory_type(mt: &wasmparser::MemoryType) -> Result<(), String> {
    if mt.memory64 {
        return Err("memory64 memories are not supported".to_owned());
    }
    if mt.shared {
        return Err("shared memories are not supported".to_owned());
    }
    if mt.page_size_log2.is_some() {
        return Err("custom page sizes are not supported".to_owned());
    }
    Ok(())
}

fn check_table_type(tt: &wasmparser::TableType) -> Result<(), String> {
    if tt.table64 {
        return Err("table64 tables are not supported".to_owned());
    }
    if tt.shared {
        return Err("shared tables are not supported".to_owned());
    }
    Ok(())
}

fn table_limit(limit: u64) -> Result<u32, String> {
    u32::try_from(limit).map_err(|_| format!("table limit {limit} exceeds u32"))
}

/// Allocates `len` zeroed bytes after checking `len` against `cap` and the allocator.
fn zeroed_bytes(len: usize, cap: usize, what: &str) -> Result<Vec<u8>, String> {
    if len > cap {
        return Err(format!("{what} of {len} bytes exceeds the {cap}-byte driver limit"));
    }
    let mut data = Vec::new();
    data.try_reserve_exact(len)
        .map_err(|e| format!("{what} of {len} bytes: {e}"))?;
    data.resize(len, 0);
    Ok(data)
}

/// Fills a table of `len` elements after checking `len` against the driver table limit.
fn filled_table(len: usize, val: CVal) -> Result<Vec<CVal>, String> {
    if len > MAX_DRIVER_TABLE_ELEMENTS {
        return Err(format!(
            "table of {len} elements exceeds the {MAX_DRIVER_TABLE_ELEMENTS}-element driver limit"
        ));
    }
    let mut elems = Vec::new();
    elems
        .try_reserve_exact(len)
        .map_err(|e| format!("table of {len} elements: {e}"))?;
    elems.resize(len, val);
    Ok(elems)
}

/// Decodes a core module after validating it against [`kayo_hooks::WasmProfile::CORE`], so the
/// driver accepts exactly the modules the `wasmtime` oracle accepts.
#[expect(clippy::too_many_lines, clippy::large_stack_frames, reason = "decodes all Wasm core sections in one pass")]
pub(super) fn decode_core_module(bytes: &[u8]) -> Result<DecodedCoreModule, String> {
    kayo_hooks::validate_core_module(bytes)
        .map_err(|e| format!("invalid core module: {e}"))?;
    let mut m = DecodedCoreModule::default();
    let mut func_body_idx = 0_usize;

    for payload in Parser::new(0).parse_all(bytes) {
        let payload = payload.map_err(|e| format!("wasmparser error: {e}"))?;
        match payload {
            Payload::TypeSection(reader) => {
                for rec_group in reader {
                    let rec_group = rec_group.map_err(|e| format!("type section: {e}"))?;
                    for sub_ty in rec_group.into_types() {
                        if let wasmparser::CompositeInnerType::Func(ft) = sub_ty.composite_type.inner
                        {
                            let params = ft
                                .params()
                                .iter()
                                .copied()
                                .map(wp_val_type)
                                .collect::<Result<_, _>>()?;
                            let results = ft
                                .results()
                                .iter()
                                .copied()
                                .map(wp_val_type)
                                .collect::<Result<_, _>>()?;
                            m.types.push(CFuncType { params, results });
                        } else {
                            return Err("unsupported non-func composite type in core module".to_owned());
                        }
                    }
                }
            }
            Payload::ImportSection(reader) => {
                for imp in reader.into_imports() {
                    let imp = imp.map_err(|e| format!("import section: {e}"))?;
                    let kind = match imp.ty {
                        TypeRef::Func(type_idx) => CImportKind::Func(
                            m.types
                                .get(type_idx as usize)
                                .cloned()
                                .ok_or_else(|| format!("import type index {type_idx} out of range"))?,
                        ),
                        TypeRef::Table(tt) => {
                            check_table_type(&tt)?;
                            CImportKind::Table(CTableDecl {
                                elem_ty: wp_ref_type(tt.element_type)?,
                                min: table_limit(tt.initial)?,
                                max: tt.maximum.map(table_limit).transpose()?,
                            })
                        }
                        TypeRef::Memory(mt) => {
                            check_memory_type(&mt)?;
                            CImportKind::Memory(CMemDecl {
                                min_pages: mt.initial,
                                max_pages: mt.maximum,
                            })
                        }
                        TypeRef::Global(gt) => CImportKind::Global {
                            mutable: gt.mutable,
                            ty: wp_val_type(gt.content_type)?,
                        },
                        other => return Err(format!("unsupported core import kind: {other:?}")),
                    };
                    m.imports.push(CImport {
                        module: imp.module.to_owned(),
                        name: imp.name.to_owned(),
                        kind,
                    });
                }
            }
            Payload::FunctionSection(reader) => {
                for ti in reader {
                    m.func_type_indices
                        .push(ti.map_err(|e| format!("func section: {e}"))?);
                }
            }
            Payload::TableSection(reader) => {
                for tbl in reader {
                    let tbl = tbl.map_err(|e| format!("table section: {e}"))?;
                    check_table_type(&tbl.ty)?;
                    let elem_ty = wp_ref_type(tbl.ty.element_type)?;
                    let min = u32::try_from(tbl.ty.initial)
                        .ok()
                        .filter(|&n| n as usize <= MAX_DRIVER_TABLE_ELEMENTS)
                        .ok_or_else(|| {
                            format!(
                                "table of {} elements exceeds the \
                                 {MAX_DRIVER_TABLE_ELEMENTS}-element driver limit",
                                tbl.ty.initial
                            )
                        })?;
                    let max = tbl.ty.maximum.map(table_limit).transpose()?;
                    m.tables.push(CTableDecl { elem_ty, min, max });
                }
            }
            Payload::MemorySection(reader) => {
                for mem in reader {
                    let mem = mem.map_err(|e| format!("memory section: {e}"))?;
                    check_memory_type(&mem)?;
                    let max_pages = (MAX_DRIVER_MEMORY_BYTES / WASM_PAGE_BYTES) as u64;
                    if mem.initial > max_pages {
                        return Err(format!(
                            "memory of {} pages exceeds the {max_pages}-page driver limit",
                            mem.initial
                        ));
                    }
                    m.mems.push(CMemDecl {
                        min_pages: mem.initial,
                        max_pages: mem.maximum,
                    });
                }
            }
            Payload::GlobalSection(reader) => {
                for glob in reader {
                    let glob = glob.map_err(|e| format!("global section: {e}"))?;
                    let init = decode_const_expr(&glob.init_expr)?;
                    m.globals.push(CGlobalDecl {
                        mutable: glob.ty.mutable,
                        init,
                    });
                }
            }
            Payload::ExportSection(reader) => {
                for exp in reader {
                    let exp = exp.map_err(|e| format!("export section: {e}"))?;
                    let kind = match exp.kind {
                        ExternalKind::Func => CExportKind::Func(exp.index),
                        ExternalKind::Table => CExportKind::Table(exp.index),
                        ExternalKind::Memory => CExportKind::Memory(exp.index),
                        ExternalKind::Global => CExportKind::Global(exp.index),
                        other => return Err(format!("unsupported export kind: {other:?}")),
                    };
                    m.exports.insert(exp.name.to_owned(), kind);
                }
            }
            Payload::StartSection { func, .. } => {
                m.start = Some(func);
            }
            Payload::ElementSection(reader) => {
                for elem in reader {
                    let elem = elem.map_err(|e| format!("element section: {e}"))?;
                    let mode = match elem.kind {
                        ElementKind::Passive => CElemMode::Passive,
                        ElementKind::Declared => CElemMode::Declared,
                        ElementKind::Active {
                            table_index,
                            offset_expr,
                        } => CElemMode::Active {
                            table_idx: table_index.unwrap_or(0),
                            offset: decode_const_expr(&offset_expr)?,
                        },
                    };
                    let (elem_ty, items) = match elem.items {
                        ElementItems::Functions(r) => {
                            let mut xs = Vec::new();
                            for fidx in r {
                                let idx = fidx.map_err(|e| format!("elem func: {e}"))?;
                                xs.push(vec![ConstOp::RefFunc(idx)]);
                            }
                            (CValType::FuncRef, xs)
                        }
                        ElementItems::Expressions(rt, r) => {
                            let ty = wp_ref_type(rt)?;
                            let mut xs = Vec::new();
                            for expr in r {
                                let ce = expr.map_err(|e| format!("elem expr: {e}"))?;
                                xs.push(decode_const_expr(&ce)?);
                            }
                            (ty, xs)
                        }
                    };
                    m.elems.push(CElemDecl {
                        elem_ty,
                        mode,
                        items,
                    });
                }
            }
            Payload::DataSection(reader) => {
                for data in reader {
                    let data = data.map_err(|e| format!("data section: {e}"))?;
                    let mode = match data.kind {
                        DataKind::Passive => CDataMode::Passive,
                        DataKind::Active {
                            memory_index,
                            offset_expr,
                        } => CDataMode::Active {
                            mem_idx: memory_index,
                            offset: decode_const_expr(&offset_expr)?,
                        },
                    };
                    m.datas.push(CDataDecl {
                        mode,
                        bytes: data.data.to_vec(),
                    });
                }
            }
            Payload::CodeSectionEntry(body) => {
                let ti = *m
                    .func_type_indices
                    .get(func_body_idx)
                    .ok_or_else(|| format!("missing type index for func body {func_body_idx}"))?;
                func_body_idx += 1;
                m.funcs.push(decode_func_body(&body, ti, &m.types)?);
            }
            _ => {}
        }
    }
    Ok(m)
}

// ---------------------------------------------------------------------------
// Instantiated Core Wasm Store (supports multi-module `(register ...)` linking)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) enum StoreFunc {
    Wasm {
        ty: CFuncType,
        module_idx: u32,
        locals: Vec<CValType>,
        body: Vec<CInstr>,
    },
    #[serde(skip)]
    CanonLower {
        comp_id: u32,
        target_comp_func: u32,
        opts: StoreCanonOpts,
        ty: CFuncType,
    },
    #[serde(skip)]
    CanonResourceNew {
        comp_id: u32,
        res_id: u32,
        ty: CFuncType,
    },
    #[serde(skip)]
    CanonResourceDrop {
        comp_id: u32,
        res_id: u32,
        ty: CFuncType,
    },
    #[serde(skip)]
    CanonResourceRep {
        comp_id: u32,
        res_id: u32,
        ty: CFuncType,
    },
}

impl StoreFunc {
    fn ty(&self) -> &CFuncType {
        match self {
            Self::Wasm { ty, .. }
            | Self::CanonLower { ty, .. }
            | Self::CanonResourceNew { ty, .. }
            | Self::CanonResourceDrop { ty, .. }
            | Self::CanonResourceRep { ty, .. } => ty,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct StoreTable {
    elem_ty: CValType,
    max_size: Option<u32>,
    elems: Vec<CVal>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct StoreMem {
    max_pages: Option<u64>,
    pages: u64,
    #[serde(with = "hex_bytes")]
    data: Vec<u8>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct StoreGlobal {
    mutable: bool,
    value: CVal,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct StoreElem {
    elem_ty: CValType,
    elems: Vec<CVal>,
    dropped: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct StoreData {
    #[serde(with = "hex_bytes")]
    bytes: Vec<u8>,
    dropped: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct StoreModule {
    types: Vec<CFuncType>,
    pub(super) func_addrs: Vec<u32>,
    pub(super) table_addrs: Vec<u32>,
    pub(super) mem_addrs: Vec<u32>,
    pub(super) global_addrs: Vec<u32>,
    elem_addrs: Vec<u32>,
    data_addrs: Vec<u32>,
    pub(super) exports: BTreeMap<String, CExportKind>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
enum ActiveTarget {
    Core(usize),
    Component(usize),
}

/// How the table and memory sizes in a [`CoreWorld`] relate to the sizes at the next import.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
enum ImportSizes {
    #[default]
    Exact,
    /// Guest code that the driver does not run may have grown a table or a memory.
    MayHaveGrown,
    /// The oracle linked every import of the script.
    LinkedByOracle,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct CoreWorld {
    pub(super) funcs: Vec<StoreFunc>,
    tables: Vec<StoreTable>,
    mems: Vec<StoreMem>,
    globals: Vec<StoreGlobal>,
    elems: Vec<StoreElem>,
    datas: Vec<StoreData>,
    pub(super) modules: Vec<StoreModule>,
    named_mods: BTreeMap<String, usize>,
    registered: BTreeMap<String, usize>,
    active_target: Option<ActiveTarget>,
    /// Start functions that must execute on initial store creation (in instantiation order).
    init_calls: Vec<(u32, u32)>,
    #[serde(skip)]
    import_sizes: ImportSizes,
    /// WebAssembly Component Model store tables.
    #[serde(skip)]
    pub(super) comp_inst_count: usize,
    #[serde(skip)]
    pub(super) comp_funcs: Vec<StoreCompFunc>,
    #[serde(skip)]
    pub(super) comp_res: Vec<StoreResInfo>,
    #[serde(skip)]
    pub(super) top_comps: Vec<TopCompInst>,
    #[serde(skip)]
    pub(super) named_comps: BTreeMap<String, usize>,
    #[serde(skip)]
    pub(super) registered_comps: BTreeMap<String, usize>,
}

fn registered_import_resolver(
    world: &CoreWorld,
    mod_name: &str,
    exp_name: &str,
) -> Result<CExportKind, String> {
    let &prov_idx = world
        .registered
        .get(mod_name)
        .ok_or_else(|| format!("unregistered imported core module `{mod_name}`"))?;
    let prov = &world.modules[prov_idx];
    let exp = prov
        .exports
        .get(exp_name)
        .ok_or_else(|| format!("missing export `{mod_name}.{exp_name}`"))?;
    Ok(match *exp {
        CExportKind::Func(fi) => CExportKind::Func(prov.func_addrs[fi as usize]),
        CExportKind::Table(ti) => CExportKind::Table(prov.table_addrs[ti as usize]),
        CExportKind::Memory(mi) => CExportKind::Memory(prov.mem_addrs[mi as usize]),
        CExportKind::Global(gi) => CExportKind::Global(prov.global_addrs[gi as usize]),
    })
}

/// Returns an active segment offset, rejecting anything but `i32` instead of reading it as 0.
fn active_offset(val: CVal, what: &str, idx: usize) -> Result<u32, String> {
    match val {
        CVal::I32(n) => Ok(n),
        other => Err(format!("active {what} segment {idx} has a non-i32 offset {other:?}")),
    }
}

/// Describes an out-of-bounds active segment. It is a reportable trap only while no imported object
/// has changed, because a refused step keeps the old state.
fn segment_out_of_bounds(wrote_import: bool, segment: &str) -> String {
    if wrote_import {
        format!(
            "active {segment} after writes to an imported object; \
             the adapter cannot report the partial state"
        )
    } else {
        format!("{INSTANTIATION_TRAP} active {segment}")
    }
}

/// Instructions that perform `table.init`/`memory.init` of a whole segment and then drop it.
fn segment_init_instrs(offset: u32, len: u32, init: String, drop_instr: String) -> [String; 5] {
    [
        format!("Instr::Const({})", CVal::I32(offset).to_kayo()),
        format!("Instr::Const({})", CVal::I32(0).to_kayo()),
        format!("Instr::Const({})", CVal::I32(len).to_kayo()),
        init,
        drop_instr,
    ]
}

impl CoreWorld {
    fn eval_const(
        &self,
        ops: &[ConstOp],
        func_addrs: &[u32],
        global_addrs: &[u32],
    ) -> Result<CVal, String> {
        let mut stack: Vec<CVal> = Vec::new();
        for op in ops {
            match *op {
                ConstOp::I32Const(v) => stack.push(CVal::I32(v.cast_unsigned())),
                ConstOp::I64Const(v) => stack.push(CVal::I64(v.cast_unsigned())),
                ConstOp::F32Const(b) => stack.push(CVal::F32(b)),
                ConstOp::F64Const(b) => stack.push(CVal::F64(b)),
                ConstOp::GlobalGet(gi) => {
                    let gaddr = *global_addrs
                        .get(gi as usize)
                        .ok_or_else(|| format!("const global.get {gi} out of range"))?;
                    stack.push(self.globals[gaddr as usize].value);
                }
                ConstOp::RefNull(ty) => stack.push(ty.default_val()),
                ConstOp::RefFunc(fi) => {
                    let faddr = *func_addrs
                        .get(fi as usize)
                        .ok_or_else(|| format!("const ref.func {fi} out of range"))?;
                    stack.push(CVal::FuncRef(Some(faddr)));
                }
                ConstOp::I32Add => {
                    if let (Some(CVal::I32(b)), Some(CVal::I32(a))) = (stack.pop(), stack.pop()) {
                        stack.push(CVal::I32(a.wrapping_add(b)));
                    }
                }
                ConstOp::I32Sub => {
                    if let (Some(CVal::I32(b)), Some(CVal::I32(a))) = (stack.pop(), stack.pop()) {
                        stack.push(CVal::I32(a.wrapping_sub(b)));
                    }
                }
                ConstOp::I32Mul => {
                    if let (Some(CVal::I32(b)), Some(CVal::I32(a))) = (stack.pop(), stack.pop()) {
                        stack.push(CVal::I32(a.wrapping_mul(b)));
                    }
                }
                ConstOp::I64Add => {
                    if let (Some(CVal::I64(b)), Some(CVal::I64(a))) = (stack.pop(), stack.pop()) {
                        stack.push(CVal::I64(a.wrapping_add(b)));
                    }
                }
                ConstOp::I64Sub => {
                    if let (Some(CVal::I64(b)), Some(CVal::I64(a))) = (stack.pop(), stack.pop()) {
                        stack.push(CVal::I64(a.wrapping_sub(b)));
                    }
                }
                ConstOp::I64Mul => {
                    if let (Some(CVal::I64(b)), Some(CVal::I64(a))) = (stack.pop(), stack.pop()) {
                        stack.push(CVal::I64(a.wrapping_mul(b)));
                    }
                }
            }
        }
        stack
            .pop()
            .ok_or_else(|| "empty constant expression".to_owned())
    }

    fn instantiate_module(
        &mut self,
        m: &DecodedCoreModule,
        name: Option<&str>,
    ) -> Result<usize, String> {
        let midx = self.instantiate_module_with_resolver(m, name, registered_import_resolver)?;
        self.active_target = Some(ActiveTarget::Core(midx));
        Ok(midx)
    }

    /// Instantiates `m` with its active segments applied immediately and its start function
    /// queued in `init_calls`.
    ///
    /// # Errors
    ///
    /// Fails when an import does not resolve, an allocation exceeds the driver limits, an
    /// active segment offset is not an `i32`, or an active segment is out of bounds; the
    /// Wasm specification makes the last case an instantiation trap, which a top-level module
    /// cannot survive.
    pub(super) fn instantiate_module_with_resolver<F>(
        &mut self,
        m: &DecodedCoreModule,
        name: Option<&str>,
        resolve_import: F,
    ) -> Result<usize, String>
    where
        F: FnMut(&Self, &str, &str) -> Result<CExportKind, String>,
    {
        self.instantiate_core(m, name, resolve_import, false)
            .map(|(idx, _)| idx)
    }

    /// Allocates `m` with its active segments left passive and returns the instructions that
    /// initialise them in order and then call the start function, as the Wasm specification
    /// defines instantiation; running them as an action makes segment and start traps observable.
    fn instantiate_core_deferred(
        &mut self,
        m: &DecodedCoreModule,
    ) -> Result<(usize, Vec<String>), String> {
        self.instantiate_core(m, None, registered_import_resolver, true)
    }

    fn note_guest_code(&mut self) {
        if self.import_sizes == ImportSizes::Exact {
            self.import_sizes = ImportSizes::MayHaveGrown;
        }
    }

    /// Checks that the object at the resolved address matches the declared import type.
    fn check_import(&self, imp: &CImport, resolved: CExportKind) -> Result<(), String> {
        let incompatible = || {
            format!(
                "incompatible import type for `{}.{}`: {:?} was declared",
                imp.module, imp.name, imp.kind
            )
        };
        let same = |matches: bool| if matches { Ok(()) } else { Err(incompatible()) };
        let limits = |min: u64, max: Option<u64>, size: u64, actual_max: Option<u64>| {
            same(max.is_none_or(|max| actual_max.is_some_and(|actual| actual <= max)))?;
            if size >= min {
                return Ok(());
            }
            same(actual_max.is_none_or(|actual| actual >= min))?;
            match self.import_sizes {
                ImportSizes::LinkedByOracle => Ok(()),
                ImportSizes::Exact if self.init_calls.is_empty() => Err(incompatible()),
                ImportSizes::Exact | ImportSizes::MayHaveGrown => Err(format!(
                    "cannot decide import `{}.{}`: it may have grown from {size} to {min}",
                    imp.module, imp.name
                )),
            }
        };
        match (&imp.kind, resolved) {
            (CImportKind::Func(ty), CExportKind::Func(addr)) => {
                same(self.funcs[addr as usize].ty() == ty)
            }
            (CImportKind::Table(decl), CExportKind::Table(addr)) => {
                let table = &self.tables[addr as usize];
                same(table.elem_ty == decl.elem_ty)?;
                limits(
                    decl.min.into(),
                    decl.max.map(u64::from),
                    table.elems.len() as u64,
                    table.max_size.map(u64::from),
                )
            }
            (CImportKind::Memory(decl), CExportKind::Memory(addr)) => {
                let mem = &self.mems[addr as usize];
                limits(decl.min_pages, decl.max_pages, mem.pages, mem.max_pages)
            }
            (CImportKind::Global { mutable, ty }, CExportKind::Global(addr)) => {
                let global = &self.globals[addr as usize];
                same(global.mutable == *mutable && global.value.ty() == *ty)
            }
            _ => Err(format!("import kind mismatch for `{}.{}`", imp.module, imp.name)),
        }
    }

    fn memory_bytes_in_use(&self) -> usize {
        self.mems.iter().map(|mem| mem.data.len()).sum()
    }

    #[expect(clippy::too_many_lines)]
    fn instantiate_core<F>(
        &mut self,
        m: &DecodedCoreModule,
        name: Option<&str>,
        mut resolve_import: F,
        deferred: bool,
    ) -> Result<(usize, Vec<String>), String>
    where
        F: FnMut(&Self, &str, &str) -> Result<CExportKind, String>,
    {
        let mut init = Vec::new();
        let mod_idx = self.modules.len();
        let mod_idx_u32 = u32::try_from(mod_idx).unwrap_or(0);

        let mut func_addrs = Vec::new();
        let mut table_addrs = Vec::new();
        let mut mem_addrs = Vec::new();
        let mut global_addrs = Vec::new();

        // 1. Resolve imports via caller-supplied resolver (returns direct store addresses!)
        for imp in &m.imports {
            let resolved = resolve_import(self, &imp.module, &imp.name)?;
            self.check_import(imp, resolved)?;
            match resolved {
                CExportKind::Func(addr) => func_addrs.push(addr),
                CExportKind::Table(addr) => table_addrs.push(addr),
                CExportKind::Memory(addr) => mem_addrs.push(addr),
                CExportKind::Global(addr) => global_addrs.push(addr),
            }
        }
        let imported_tables = table_addrs.len();
        let imported_mems = mem_addrs.len();
        let mut wrote_import = false;

        // 2. Allocate defined functions
        for fb in &m.funcs {
            let addr = u32::try_from(self.funcs.len()).unwrap_or(0);
            let ty = m
                .types
                .get(fb.type_idx as usize)
                .cloned()
                .ok_or_else(|| format!("func type idx {} out of range", fb.type_idx))?;
            self.funcs.push(StoreFunc::Wasm {
                ty,
                module_idx: mod_idx_u32,
                locals: fb.locals.clone(),
                body: fb.body.clone(),
            });
            func_addrs.push(addr);
        }

        // 3. Allocate defined tables
        for td in &m.tables {
            let addr = u32::try_from(self.tables.len()).unwrap_or(0);
            let elems = filled_table(td.min as usize, td.elem_ty.default_val())?;
            self.tables.push(StoreTable {
                elem_ty: td.elem_ty,
                max_size: td.max,
                elems,
            });
            table_addrs.push(addr);
        }

        // 4. Allocate defined memories under the per-world memory ceiling
        for md in &m.mems {
            let addr = u32::try_from(self.mems.len()).unwrap_or(0);
            let byte_len = usize::try_from(md.min_pages)
                .ok()
                .and_then(|pages| pages.checked_mul(WASM_PAGE_BYTES))
                .ok_or_else(|| format!("memory of {} pages overflows usize", md.min_pages))?;
            let remaining = MAX_DRIVER_MEMORY_BYTES.saturating_sub(self.memory_bytes_in_use());
            let data = zeroed_bytes(byte_len, remaining, "linear memory")?;
            self.mems.push(StoreMem {
                max_pages: md.max_pages,
                pages: md.min_pages,
                data,
            });
            mem_addrs.push(addr);
        }

        // 5. Allocate defined globals (evaluating extended-const init exprs)
        for gd in &m.globals {
            let val = self.eval_const(&gd.init, &func_addrs, &global_addrs)?;
            let addr = u32::try_from(self.globals.len()).unwrap_or(0);
            self.globals.push(StoreGlobal {
                mutable: gd.mutable,
                value: val,
            });
            global_addrs.push(addr);
        }

        // 6. Allocate element segments & apply active segments (marking active/declared dropped)
        let mut elem_addrs = Vec::new();
        for (seg_idx, ed) in m.elems.iter().enumerate() {
            let mut vals = Vec::with_capacity(ed.items.len());
            for item_ops in &ed.items {
                vals.push(self.eval_const(item_ops, &func_addrs, &global_addrs)?);
            }
            let addr = u32::try_from(self.elems.len()).unwrap_or(0);
            match &ed.mode {
                CElemMode::Passive => {
                    self.elems.push(StoreElem {
                        elem_ty: ed.elem_ty,
                        elems: vals,
                        dropped: false,
                    });
                }
                CElemMode::Declared => {
                    self.elems.push(StoreElem {
                        elem_ty: ed.elem_ty,
                        elems: Vec::new(),
                        dropped: true,
                    });
                }
                CElemMode::Active { table_idx, offset } => {
                    let off = active_offset(
                        self.eval_const(offset, &func_addrs, &global_addrs)?,
                        "element",
                        seg_idx,
                    )?;
                    let taddr = *table_addrs
                        .get(*table_idx as usize)
                        .ok_or_else(|| format!("active elem table {table_idx} out of range"))?;
                    if deferred {
                        let len = u32::try_from(vals.len())
                            .map_err(|_| format!("element segment {seg_idx} exceeds u32"))?;
                        let seg = u32::try_from(seg_idx).unwrap_or(u32::MAX);
                        init.extend(segment_init_instrs(
                            off,
                            len,
                            format!("Instr::TableInit {{ table: {table_idx}, elem: {seg} }}"),
                            format!("Instr::ElemDrop({seg})"),
                        ));
                        self.elems.push(StoreElem {
                            elem_ty: ed.elem_ty,
                            elems: vals,
                            dropped: false,
                        });
                    } else {
                        let tbl = &mut self.tables[taddr as usize];
                        let start = off as usize;
                        let end = start
                            .checked_add(vals.len())
                            .filter(|&end| end <= tbl.elems.len())
                            .ok_or_else(|| {
                                segment_out_of_bounds(wrote_import, &format!(
                                    "element segment {seg_idx} [{start}, +{}) is out of bounds \
                                     of table {table_idx} (size {})",
                                    vals.len(),
                                    tbl.elems.len()
                                ))
                            })?;
                        tbl.elems[start..end].copy_from_slice(&vals);
                        wrote_import |= !vals.is_empty() && (*table_idx as usize) < imported_tables;
                        self.elems.push(StoreElem {
                            elem_ty: ed.elem_ty,
                            elems: Vec::new(),
                            dropped: true,
                        });
                    }
                }
            }
            elem_addrs.push(addr);
        }

        // 7. Allocate data segments; apply active ones in order (or defer them)
        let mut data_addrs = Vec::new();
        for (seg_idx, dd) in m.datas.iter().enumerate() {
            let addr = u32::try_from(self.datas.len()).unwrap_or(0);
            match &dd.mode {
                CDataMode::Passive => {
                    self.datas.push(StoreData {
                        bytes: dd.bytes.clone(),
                        dropped: false,
                    });
                }
                CDataMode::Active { mem_idx, offset } => {
                    let off = active_offset(
                        self.eval_const(offset, &func_addrs, &global_addrs)?,
                        "data",
                        seg_idx,
                    )?;
                    let maddr = *mem_addrs
                        .get(*mem_idx as usize)
                        .ok_or_else(|| format!("active data mem {mem_idx} out of range"))?;
                    if deferred {
                        if *mem_idx != 0 {
                            return Err(format!(
                                "active data segment {seg_idx} targets memory {mem_idx}; \
                                 deferred instantiation only initialises memory 0"
                            ));
                        }
                        let len = u32::try_from(dd.bytes.len())
                            .map_err(|_| format!("data segment {seg_idx} exceeds u32"))?;
                        let seg = u32::try_from(seg_idx).unwrap_or(u32::MAX);
                        init.extend(segment_init_instrs(
                            off,
                            len,
                            format!("Instr::MemoryInit({seg})"),
                            format!("Instr::DataDrop({seg})"),
                        ));
                        self.datas.push(StoreData {
                            bytes: dd.bytes.clone(),
                            dropped: false,
                        });
                    } else {
                        let mem = &mut self.mems[maddr as usize];
                        let start = off as usize;
                        let end = start
                            .checked_add(dd.bytes.len())
                            .filter(|&end| end <= mem.data.len())
                            .ok_or_else(|| {
                                segment_out_of_bounds(wrote_import, &format!(
                                    "data segment {seg_idx} [{start}, +{}) is out of bounds \
                                     of memory {mem_idx} (size {})",
                                    dd.bytes.len(),
                                    mem.data.len()
                                ))
                            })?;
                        mem.data[start..end].copy_from_slice(&dd.bytes);
                        wrote_import |= !dd.bytes.is_empty() && (*mem_idx as usize) < imported_mems;
                        self.datas.push(StoreData {
                            bytes: Vec::new(),
                            dropped: true,
                        });
                    }
                }
            }
            data_addrs.push(addr);
        }

        self.modules.push(StoreModule {
            types: m.types.clone(),
            func_addrs,
            table_addrs,
            mem_addrs,
            global_addrs,
            elem_addrs,
            data_addrs,
            exports: m.exports.clone(),
        });
        if let Some(n) = name {
            self.named_mods.insert(n.to_owned(), mod_idx);
        }
        if let Some(start_f) = m.start {
            if deferred {
                init.push(format!("Instr::Call({start_f})"));
            } else {
                self.init_calls.push((mod_idx_u32, start_f));
            }
        }
        Ok((mod_idx, init))
    }

    fn is_stateful(&self) -> bool {
        !self.mems.is_empty()
            || !self.tables.is_empty()
            || self.globals.iter().any(|g| g.mutable)
            || !self.elems.is_empty()
            || !self.datas.is_empty()
            || !self.init_calls.is_empty()
            || self.modules.len() > 1
            || self.comp_inst_count > 0
    }
}

// ---------------------------------------------------------------------------
// Emit `CoreWorld` + actions as runnable `wasm.kayo` `test` blocks
// ---------------------------------------------------------------------------

pub(super) fn emit_func_type(ft: &CFuncType) -> String {
    let ps: Vec<&str> = ft.params.iter().map(|t| t.kayo_name()).collect();
    let rs: Vec<&str> = ft.results.iter().map(|t| t.kayo_name()).collect();
    format!(
        "new FuncType {{ params: [{}], results: [{}] }}",
        ps.join(", "),
        rs.join(", ")
    )
}

#[expect(clippy::too_many_lines)]
pub(super) fn emit_instr(ins: &CInstr) -> String {
    match ins {
        CInstr::Unreachable => "Instr::Unreachable".to_owned(),
        CInstr::Nop => "Instr::Nop".to_owned(),
        CInstr::Block {
            param_arity,
            result_arity,
            body,
        } => {
            let bs: Vec<String> = body.iter().map(emit_instr).collect();
            format!(
                "Instr::Block {{ bt: new BlockType {{ param_arity: {param_arity}, result_arity: {result_arity} }}, body: [{}] }}",
                bs.join(", ")
            )
        }
        CInstr::Loop {
            param_arity,
            result_arity,
            body,
        } => {
            let bs: Vec<String> = body.iter().map(emit_instr).collect();
            format!(
                "Instr::Loop {{ bt: new BlockType {{ param_arity: {param_arity}, result_arity: {result_arity} }}, body: [{}] }}",
                bs.join(", ")
            )
        }
        CInstr::If {
            param_arity,
            result_arity,
            then_body,
            else_body,
        } => {
            let ts: Vec<String> = then_body.iter().map(emit_instr).collect();
            let es: Vec<String> = else_body.iter().map(emit_instr).collect();
            format!(
                "Instr::If {{ bt: new BlockType {{ param_arity: {param_arity}, result_arity: {result_arity} }}, then_body: [{}], else_body: [{}] }}",
                ts.join(", "),
                es.join(", ")
            )
        }
        CInstr::Br(d) => format!("Instr::Br({d})"),
        CInstr::BrIf(d) => format!("Instr::BrIf({d})"),
        CInstr::BrTable {
            labels,
            default_label,
        } => {
            let ls: Vec<String> = labels.iter().map(ToString::to_string).collect();
            format!(
                "Instr::BrTable {{ labels: [{}], default_label: {default_label} }}",
                ls.join(", ")
            )
        }
        CInstr::Return => "Instr::Return".to_owned(),
        CInstr::Call(f) => format!("Instr::Call({f})"),
        CInstr::CallIndirect {
            type_idx,
            table_idx,
        } => format!("Instr::CallIndirect {{ type_idx: {type_idx}, table_idx: {table_idx} }}"),
        CInstr::ReturnCall(f) => format!("Instr::ReturnCall({f})"),
        CInstr::ReturnCallIndirect {
            type_idx,
            table_idx,
        } => {
            format!("Instr::ReturnCallIndirect {{ type_idx: {type_idx}, table_idx: {table_idx} }}")
        }
        CInstr::Drop => "Instr::Drop".to_owned(),
        CInstr::Select => "Instr::Select".to_owned(),
        CInstr::LocalGet(i) => format!("Instr::LocalGet({i})"),
        CInstr::LocalSet(i) => format!("Instr::LocalSet({i})"),
        CInstr::LocalTee(i) => format!("Instr::LocalTee({i})"),
        CInstr::GlobalGet(i) => format!("Instr::GlobalGet({i})"),
        CInstr::GlobalSet(i) => format!("Instr::GlobalSet({i})"),
        CInstr::TableGet(t) => format!("Instr::TableGet({t})"),
        CInstr::TableSet(t) => format!("Instr::TableSet({t})"),
        CInstr::TableSize(t) => format!("Instr::TableSize({t})"),
        CInstr::TableGrow(t) => format!("Instr::TableGrow({t})"),
        CInstr::TableFill(t) => format!("Instr::TableFill({t})"),
        CInstr::TableCopy { dst, src } => {
            format!("Instr::TableCopy {{ dst: {dst}, src: {src} }}")
        }
        CInstr::TableInit { table, elem } => {
            format!("Instr::TableInit {{ table: {table}, elem: {elem} }}")
        }
        CInstr::ElemDrop(e) => format!("Instr::ElemDrop({e})"),
        CInstr::RefNull(ty) => format!("Instr::RefNull({})", ty.kayo_name()),
        CInstr::RefIsNull => "Instr::RefIsNull".to_owned(),
        CInstr::RefFunc(f) => format!("Instr::RefFunc({f})"),
        CInstr::Load {
            kind,
            align,
            offset,
        } => format!(
            "Instr::Load {{ kind: {kind}, memarg: new MemArg {{ align: {align}, offset: {offset} }} }}"
        ),
        CInstr::Store {
            kind,
            align,
            offset,
        } => format!(
            "Instr::Store {{ kind: {kind}, memarg: new MemArg {{ align: {align}, offset: {offset} }} }}"
        ),
        CInstr::MemorySize => "Instr::MemorySize".to_owned(),
        CInstr::MemoryGrow => "Instr::MemoryGrow".to_owned(),
        CInstr::MemoryFill => "Instr::MemoryFill".to_owned(),
        CInstr::MemoryCopy => "Instr::MemoryCopy".to_owned(),
        CInstr::MemoryInit(d) => format!("Instr::MemoryInit({d})"),
        CInstr::DataDrop(d) => format!("Instr::DataDrop({d})"),
        CInstr::Const(v) => format!("Instr::Const({})", v.to_kayo()),
        CInstr::I32Eqz => "Instr::I32Eqz".to_owned(),
        CInstr::I64Eqz => "Instr::I64Eqz".to_owned(),
        CInstr::I32UnOp(o) => format!("Instr::I32UnOp({o})"),
        CInstr::I64UnOp(o) => format!("Instr::I64UnOp({o})"),
        CInstr::I32BinOp(o) => format!("Instr::I32BinOp({o})"),
        CInstr::I64BinOp(o) => format!("Instr::I64BinOp({o})"),
        CInstr::I32RelOp(o) => format!("Instr::I32RelOp({o})"),
        CInstr::I64RelOp(o) => format!("Instr::I64RelOp({o})"),
        CInstr::F32UnOp(o) => format!("Instr::F32UnOp({o})"),
        CInstr::F64UnOp(o) => format!("Instr::F64UnOp({o})"),
        CInstr::F32BinOp(o) => format!("Instr::F32BinOp({o})"),
        CInstr::F64BinOp(o) => format!("Instr::F64BinOp({o})"),
        CInstr::F32RelOp(o) => format!("Instr::F32RelOp({o})"),
        CInstr::F64RelOp(o) => format!("Instr::F64RelOp({o})"),
        CInstr::Cvt(o) => format!("Instr::Cvt({o})"),
    }
}

/// Emit compact `Bytes` expression representing `bytes` (run-length collapsing runs of zero bytes).
pub(super) fn emit_bytes_expr(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "Bytes::empty()".to_owned();
    }
    let mut parts = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == 0 {
            let start = i;
            while i < bytes.len() && bytes[i] == 0 {
                i += 1;
            }
            parts.push(format!("Bytes::zeros({})", i - start));
        } else {
            parts.push(format!("Bytes::from_u8({})", bytes[i]));
            i += 1;
        }
    }
    parts.join(" ++ ")
}

fn emit_world_store_setup(out: &mut String, world: &CoreWorld) {
    // funcs
    out.push_str("    let funcs_0 = Map::empty();\n");
    for (addr, f) in world.funcs.iter().enumerate() {
        let next = addr + 1;
        let _ = writeln!(
            out,
            "    let funcs_{next} = Map::insert(funcs_{addr}, {addr}, {});",
            emit_store_func(f),
        );
    }
    let _ = writeln!(out, "    let funcs = funcs_{};", world.funcs.len());

    // tables
    out.push_str("    let tables_0 = Map::empty();\n");
    for (addr, t) in world.tables.iter().enumerate() {
        let mx = match t.max_size {
            Some(m) => format!("Option::Some({m})"),
            None => "Option::None".to_owned(),
        };
        let es: Vec<String> = t.elems.iter().map(|v| v.to_kayo()).collect();
        let next = addr + 1;
        let _ = writeln!(
            out,
            "    let tables_{next} = Map::insert(tables_{addr}, {addr}, new TableInst {{ elem_ty: {}, max_size: {mx}, elems: [{}] }});",
            t.elem_ty.kayo_name(),
            es.join(", "),
        );
    }
    let _ = writeln!(out, "    let tables = tables_{};", world.tables.len());

    // mems
    out.push_str("    let mems_0 = Map::empty();\n");
    for (addr, mem) in world.mems.iter().enumerate() {
        let mx = match mem.max_pages {
            Some(m) => format!("Option::Some({m})"),
            None => "Option::None".to_owned(),
        };
        let data_expr = emit_bytes_expr(&mem.data);
        let next = addr + 1;
        let _ = writeln!(
            out,
            "    let mems_{next} = Map::insert(mems_{addr}, {addr}, new MemInst {{ max_pages: {mx}, pages: {}, data: {data_expr} }});",
            mem.pages,
        );
    }
    let _ = writeln!(out, "    let mems = mems_{};", world.mems.len());

    // globals
    out.push_str("    let globals_0 = Map::empty();\n");
    for (addr, g) in world.globals.iter().enumerate() {
        let next = addr + 1;
        let _ = writeln!(
            out,
            "    let globals_{next} = Map::insert(globals_{addr}, {addr}, new GlobalInst {{ mutable: {}, value: {} }});",
            g.mutable,
            g.value.to_kayo(),
        );
    }
    let _ = writeln!(out, "    let globals = globals_{};", world.globals.len());

    // elems
    out.push_str("    let elems_0 = Map::empty();\n");
    for (addr, e) in world.elems.iter().enumerate() {
        let es: Vec<String> = e.elems.iter().map(|v| v.to_kayo()).collect();
        let next = addr + 1;
        let _ = writeln!(
            out,
            "    let elems_{next} = Map::insert(elems_{addr}, {addr}, new ElemInst {{ elem_ty: {}, elems: [{}], dropped: {} }});",
            e.elem_ty.kayo_name(),
            es.join(", "),
            e.dropped,
        );
    }
    let _ = writeln!(out, "    let elems = elems_{};", world.elems.len());

    // datas
    out.push_str("    let datas_0 = Map::empty();\n");
    for (addr, d) in world.datas.iter().enumerate() {
        let next = addr + 1;
        let _ = writeln!(
            out,
            "    let datas_{next} = Map::insert(datas_{addr}, {addr}, new DataInst {{ bytes: {}, dropped: {} }});",
            emit_bytes_expr(&d.bytes),
            d.dropped,
        );
    }
    let _ = writeln!(out, "    let datas = datas_{};", world.datas.len());

    // modules
    out.push_str("    let modules_0 = Map::empty();\n");
    for (midx, m) in world.modules.iter().enumerate() {
        let tys: Vec<String> = m.types.iter().map(emit_func_type).collect();
        let fas: Vec<String> = m.func_addrs.iter().map(ToString::to_string).collect();
        let tas: Vec<String> = m.table_addrs.iter().map(ToString::to_string).collect();
        let mas: Vec<String> = m.mem_addrs.iter().map(ToString::to_string).collect();
        let gas: Vec<String> = m.global_addrs.iter().map(ToString::to_string).collect();
        let eas: Vec<String> = m.elem_addrs.iter().map(ToString::to_string).collect();
        let das: Vec<String> = m.data_addrs.iter().map(ToString::to_string).collect();
        let next = midx + 1;
        let _ = writeln!(
            out,
            "    let modules_{next} = Map::insert(modules_{midx}, {midx}, new ModuleInst {{ types: [{}], func_addrs: [{}], table_addrs: [{}], mem_addrs: [{}], global_addrs: [{}], elem_addrs: [{}], data_addrs: [{}] }});",
            tys.join(", "),
            fas.join(", "),
            tas.join(", "),
            mas.join(", "),
            gas.join(", "),
            eas.join(", "),
            das.join(", "),
        );
    }
    let _ = writeln!(out, "    let modules = modules_{};", world.modules.len());
    emit_component_store_setup(out, world);
}

#[derive(Debug, Clone)]
enum ScriptAction {
    Invoke {
        mod_idx: u32,
        func_idx: u32,
        args: Vec<CVal>,
        name: String,
    },
    GetGlobal {
        mod_idx: u32,
        global_idx: u32,
        name: String,
    },
    CompInvoke {
        comp_func_addr: u32,
        args: Vec<CAbiVal>,
        name: String,
    },
    /// Instantiation of an inline `(assert_return (module ...))` or `(assert_trap (module ...))`
    /// module: active segment initialisation followed by the start call.
    Instantiate {
        mod_idx: u32,
        instrs: Vec<String>,
        name: String,
    },
}

impl ScriptAction {
    fn is_component(&self) -> bool {
        matches!(self, Self::CompInvoke { .. })
    }

    fn name(&self) -> &str {
        match self {
            Self::Invoke { name, .. }
            | Self::GetGlobal { name, .. }
            | Self::CompInvoke { name, .. }
            | Self::Instantiate { name, .. } => name,
        }
    }
}

fn emit_action_instrs(action: &ScriptAction) -> (u32, String) {
    match action {
        ScriptAction::Invoke {
            mod_idx,
            func_idx,
            args,
            ..
        } => {
            let mut ins: Vec<String> = args
                .iter()
                .map(|a| format!("Instr::Const({})", a.to_kayo()))
                .collect();
            ins.push(format!("Instr::Call({func_idx})"));
            (*mod_idx, format!("[{}]", ins.join(", ")))
        }
        ScriptAction::GetGlobal {
            mod_idx,
            global_idx,
            ..
        } => (*mod_idx, format!("[Instr::GlobalGet({global_idx})]")),
        ScriptAction::Instantiate {
            mod_idx, instrs, ..
        } => (*mod_idx, format!("[{}]", instrs.join(", "))),
        ScriptAction::CompInvoke {
            comp_func_addr,
            args,
            ..
        } => {
            let arg_exprs: Vec<String> = args.iter().map(emit_cabi_val).collect();
            (
                0,
                format!(
                    "[Instr::CompCall {{ func_addr: {comp_func_addr}, args: [{}] }}]",
                    arg_exprs.join(", ")
                ),
            )
        }
    }
}

fn build_single_action_test(
    test_name: &str,
    world: &CoreWorld,
    action: &ScriptAction,
) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "test {test_name} {{");
    emit_world_store_setup(&mut out, world);

    let (cur_mod, instrs_expr) = emit_action_instrs(action);
    let _ = writeln!(
        out,
        "    let tr = Wasm::run({{ max_call_depth: 64, status: WasmStatus::Running, instrs: {instrs_expr}, val_stack: [], locals: [], cur_module: {cur_mod}, call_depth: 0, funcs: funcs, tables: tables, mems: mems, globals: globals, elems: elems, datas: datas, modules: modules, comp_insts: comp_insts, comp_funcs: comp_funcs, comp_res: comp_res, lenders: [], cabi_vals: [], comp_results: [] }});"
    );
    if action.is_component() {
        out.push_str("    (tr.last.tapes.status, tr.last.tapes.comp_results)\n}\n");
    } else {
        out.push_str("    (tr.last.tapes.status, List::reverse(tr.last.tapes.val_stack))\n}\n");
    }
    out
}

fn build_chained_actions_test(
    test_name: &str,
    world: &CoreWorld,
    actions: &[ScriptAction],
) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "test {test_name} {{");
    emit_world_store_setup(&mut out, world);

    // Run any module `(start ...)` functions first, threading live store state!
    let mut cur_state_var = None::<String>;
    for (si, &(smod, sfn)) in world.init_calls.iter().enumerate() {
        let v = format!("st_init_{si}");
        if let Some(prev) = &cur_state_var {
            let _ = writeln!(
                out,
                "    let {v} = Wasm::run({{ max_call_depth: 64, status: WasmStatus::Running, instrs: [Instr::Call({sfn})], val_stack: [], locals: [], cur_module: {smod}, call_depth: 0, funcs: {prev}.funcs, tables: {prev}.tables, mems: {prev}.mems, globals: {prev}.globals, elems: {prev}.elems, datas: {prev}.datas, modules: {prev}.modules, comp_insts: cabi_unwind_all_lends({prev}.comp_insts, {prev}.lenders), comp_funcs: {prev}.comp_funcs, comp_res: {prev}.comp_res, lenders: [], cabi_vals: [], comp_results: [] }}).last.tapes;"
            );
        } else {
            let _ = writeln!(
                out,
                "    let {v} = Wasm::run({{ max_call_depth: 64, status: WasmStatus::Running, instrs: [Instr::Call({sfn})], val_stack: [], locals: [], cur_module: {smod}, call_depth: 0, funcs: funcs, tables: tables, mems: mems, globals: globals, elems: elems, datas: datas, modules: modules, comp_insts: comp_insts, comp_funcs: comp_funcs, comp_res: comp_res, lenders: [], cabi_vals: [], comp_results: [] }}).last.tapes;"
            );
        }
        cur_state_var = Some(v);
    }

    let mut res_vars = Vec::new();
    for (ai, action) in actions.iter().enumerate() {
        let (cur_mod, instrs_expr) = emit_action_instrs(action);
        let sv = format!("st_{ai}");
        if let Some(prev) = &cur_state_var {
            let _ = writeln!(
                out,
                "    let {sv} = Wasm::run({{ max_call_depth: 64, status: WasmStatus::Running, instrs: {instrs_expr}, val_stack: [], locals: [], cur_module: {cur_mod}, call_depth: 0, funcs: {prev}.funcs, tables: {prev}.tables, mems: {prev}.mems, globals: {prev}.globals, elems: {prev}.elems, datas: {prev}.datas, modules: {prev}.modules, comp_insts: cabi_unwind_all_lends({prev}.comp_insts, {prev}.lenders), comp_funcs: {prev}.comp_funcs, comp_res: {prev}.comp_res, lenders: [], cabi_vals: [], comp_results: [] }}).last.tapes;"
            );
        } else {
            let _ = writeln!(
                out,
                "    let {sv} = Wasm::run({{ max_call_depth: 64, status: WasmStatus::Running, instrs: {instrs_expr}, val_stack: [], locals: [], cur_module: {cur_mod}, call_depth: 0, funcs: funcs, tables: tables, mems: mems, globals: globals, elems: elems, datas: datas, modules: modules, comp_insts: comp_insts, comp_funcs: comp_funcs, comp_res: comp_res, lenders: [], cabi_vals: [], comp_results: [] }}).last.tapes;"
            );
        }
        let rv = format!("res_{ai}");
        if action.is_component() {
            let _ = writeln!(out, "    let {rv} = ({sv}.status, {sv}.comp_results);");
        } else {
            let _ = writeln!(
                out,
                "    let {rv} = ({sv}.status, List::reverse({sv}.val_stack));"
            );
        }
        res_vars.push(rv);
        cur_state_var = Some(sv);
    }

    let _ = writeln!(out, "    [{}]", res_vars.join(", "));
    out.push_str("}\n");
    out
}

// ---------------------------------------------------------------------------
// Oracle formatting & `Wasm::run` canonical outcome projection
// ---------------------------------------------------------------------------

fn format_oracle_val(v: &WastOracleVal) -> String {
    if let Some(comp) = format_comp_oracle_val(v) {
        return comp;
    }
    match v {
        WastOracleVal::I32(n) => format!("i32({n})"),
        WastOracleVal::I64(n) => format!("i64({n})"),
        WastOracleVal::F32(b) => format!("f32({b})"),
        WastOracleVal::F64(b) => format!("f64({b})"),
        WastOracleVal::FuncRef(false) => "funcref(null)".to_owned(),
        WastOracleVal::FuncRef(true) => "funcref(nonnull)".to_owned(),
        WastOracleVal::ExternRef(None) => "externref(null)".to_owned(),
        WastOracleVal::ExternRef(Some(id)) => format!("externref({id})"),
        other => format!("{other:?}"),
    }
}

fn format_oracle_outcome(o: &WastActionOutcome) -> String {
    match o {
        WastActionOutcome::Trap => "trap".to_owned(),
        WastActionOutcome::Return(vs) => {
            let parts: Vec<String> = vs.iter().map(format_oracle_val).collect();
            format!("ok:[{}]", parts.join(", "))
        }
    }
}

fn project_single_tuple(value: &str) -> String {
    if value.starts_with("tuple(ctor(WasmStatus::Trapped(") {
        return "trap".to_owned();
    }
    if let Some(rest) = value.strip_prefix("tuple(ctor(WasmStatus::Finished), list([")
        && let Some(inner) = rest.strip_suffix("]))")
    {
        if inner.is_empty() {
            return "ok:[]".to_owned();
        }
        let mut vals = Vec::new();
        for piece in split_top_level_commas_aware(inner) {
            let piece = piece.trim();
            if let Some(cv) = project_comp_val(piece) {
                vals.push(cv);
            } else if let Some(n) = piece
                .strip_prefix("ctor(Val::I32(int(")
                .and_then(|s| s.strip_suffix(")))"))
            {
                vals.push(format!("i32({n})"));
            } else if let Some(n) = piece
                .strip_prefix("ctor(Val::I64(int(")
                .and_then(|s| s.strip_suffix(")))"))
            {
                vals.push(format!("i64({n})"));
            } else if let Some(n) = piece
                .strip_prefix("ctor(Val::F32(int(")
                .and_then(|s| s.strip_suffix(")))"))
            {
                vals.push(format!("f32({n})"));
            } else if let Some(n) = piece
                .strip_prefix("ctor(Val::F64(int(")
                .and_then(|s| s.strip_suffix(")))"))
            {
                vals.push(format!("f64({n})"));
            } else if piece == "ctor(Val::FuncRef(none))" {
                vals.push("funcref(null)".to_owned());
            } else if piece.starts_with("ctor(Val::FuncRef(some(") {
                vals.push("funcref(nonnull)".to_owned());
            } else if piece == "ctor(Val::ExternRef(none))" {
                vals.push("externref(null)".to_owned());
            } else if let Some(n) = piece
                .strip_prefix("ctor(Val::ExternRef(some(int(")
                .and_then(|s| s.strip_suffix("))))"))
            {
                vals.push(format!("externref({n})"));
            } else {
                vals.push(piece.to_owned());
            }
        }
        return format!("ok:[{}]", vals.join(", "));
    }
    value.to_owned()
}

/// Project `CanonicalOutcome` of `Wasm::run` (single `(status, results)` OR chained
/// `List<(status, results)>`) into the `wasmtime 51` oracle domain.
#[must_use]
pub fn project_wasm_outcome(out: &CanonicalOutcome) -> String {
    let CanonicalOutcome::Finished { value } = out else {
        return format!("{out:?}");
    };
    if let Some(inner) = value
        .strip_prefix("list([")
        .and_then(|s| s.strip_suffix("])"))
    {
        if inner.is_empty() {
            return "seq:[]".to_owned();
        }
        let items: Vec<String> = split_top_level_commas_aware(inner)
            .into_iter()
            .map(|p| project_single_tuple(p.trim()))
            .collect();
        return format!("seq:[{}]", items.join("; "));
    }
    project_single_tuple(value)
}

fn wast_arg_to_cval(arg: &WastArg<'_>) -> Result<CVal, String> {
    match arg {
        WastArg::Core(c) => match c {
            WastArgCore::I32(n) => Ok(CVal::I32(n.cast_unsigned())),
            WastArgCore::I64(n) => Ok(CVal::I64(n.cast_unsigned())),
            WastArgCore::F32(f) => Ok(CVal::F32(f.bits)),
            WastArgCore::F64(f) => Ok(CVal::F64(f.bits)),
            WastArgCore::RefNull(HeapType::Abstract {
                ty: AbstractHeapType::Func,
                ..
            }) => Ok(CVal::FuncRef(None)),
            WastArgCore::RefNull(HeapType::Abstract {
                ty: AbstractHeapType::Extern,
                ..
            }) => Ok(CVal::ExternRef(None)),
            WastArgCore::RefExtern(n) => Ok(CVal::ExternRef(Some(*n))),
            other => Err(format!("unsupported core WAST arg: {other:?}")),
        },
        other => Err(format!("unsupported non-core WAST arg: {other:?}")),
    }
}

fn wast_arg_to_cabi(arg: &WastArg<'_>) -> Result<CAbiVal, String> {
    match arg {
        WastArg::Component(v) => wast_val_to_cabi(v),
        other => Err(format!("unexpected non-component WAST arg: {other:?}")),
    }
}

fn resolve_target(world: &CoreWorld, module: Option<&str>) -> Result<ActiveTarget, String> {
    match module {
        Some(name) => {
            if let Some(&midx) = world.named_mods.get(name) {
                Ok(ActiveTarget::Core(midx))
            } else if let Some(&cidx) = world.named_comps.get(name) {
                Ok(ActiveTarget::Component(cidx))
            } else {
                Err(format!("unknown module or component `${name}`"))
            }
        }
        None => world
            .active_target
            .ok_or_else(|| "no active module or component".to_owned()),
    }
}

fn resolve_invoke_action(world: &CoreWorld, inv: &WastInvoke<'_>) -> Result<ScriptAction, String> {
    match resolve_target(world, inv.module.map(|id| id.name()))? {
        ActiveTarget::Core(mod_idx) => {
            let m = &world.modules[mod_idx];
            let Some(CExportKind::Func(fidx)) = m.exports.get(inv.name) else {
                return Err(format!("export func `{}` not found", inv.name));
            };
            let args: Vec<CVal> = inv
                .args
                .iter()
                .map(wast_arg_to_cval)
                .collect::<Result<_, _>>()?;
            Ok(ScriptAction::Invoke {
                mod_idx: u32::try_from(mod_idx).unwrap_or(0),
                func_idx: *fidx,
                args,
                name: inv.name.to_owned(),
            })
        }
        ActiveTarget::Component(comp_idx) => {
            let comp = &world.top_comps[comp_idx];
            let comp_func_addr = lookup_comp_export_func(comp, inv.name)?;
            let args: Vec<CAbiVal> = inv
                .args
                .iter()
                .map(wast_arg_to_cabi)
                .collect::<Result<_, _>>()?;
            Ok(ScriptAction::CompInvoke {
                comp_func_addr,
                args,
                name: inv.name.to_owned(),
            })
        }
    }
}

/// Find every `$name` that is registered OR referenced after a later top-level module/component.
fn collect_persistent_names(directives: &[WastDirective<'_>]) -> BTreeSet<String> {
    let mut keep = BTreeSet::new();
    let mut cur_name: Option<String> = None;
    for d in directives {
        match d {
            WastDirective::Module(qwat) => {
                cur_name = qwat.name().map(|id| id.name().to_owned());
            }
            WastDirective::Register { module, .. } => {
                if let Some(id) = module {
                    keep.insert(id.name().to_owned());
                } else if let Some(c) = &cur_name {
                    keep.insert(c.clone());
                }
            }
            WastDirective::Invoke(inv)
            | WastDirective::AssertReturn {
                exec: WastExecute::Invoke(inv),
                ..
            }
            | WastDirective::AssertTrap {
                exec: WastExecute::Invoke(inv),
                ..
            } => {
                if let Some(id) = inv.module
                    && cur_name.as_deref() != Some(id.name())
                {
                    keep.insert(id.name().to_owned());
                }
            }
            WastDirective::AssertReturn {
                exec: WastExecute::Get { module, .. },
                ..
            } => {
                if let Some(id) = module
                    && cur_name.as_deref() != Some(id.name())
                {
                    keep.insert(id.name().to_owned());
                }
            }
            _ => {}
        }
    }
    keep
}

/// Parse a `.wast` file via `wast 263`, decode modules/components via `wasmparser 0.263`, and
/// prepare runnable [`PreparedVector`] assertions verified against live `wasmtime 51`.
///
/// # Errors
///
/// Returns [`LangError`] on I/O, `.wast` parse, binary decode, or `wasmtime` oracle error.
#[expect(clippy::too_many_lines)]
pub fn prepare_wast_vectors(
    base_id: &str,
    wast_path: &Path,
    use_wasmtime_oracle: bool,
) -> Result<Vec<PreparedVector>, LangError> {
    let raw = fs::read_to_string(wast_path).map_err(|e| LangError::Io {
        context: wast_path.display().to_string(),
        detail: e.to_string(),
    })?;

    // 1. Fail closed when `wasmtime` oracle is requested without `wasm-hooks` enabled.
    let oracle_outcomes: Option<Vec<WastActionOutcome>> = if use_wasmtime_oracle {
        if !kayo_hooks::wasm_components_enabled() {
            return Err(LangError::Backend {
                backend: "wasmtime-oracle",
                detail: format!(
                    "{base_id}: wasmtime reference oracle requires the `wasm-hooks` feature; rebuild with `--features wasm-hooks`"
                ),
            });
        }
        let outs = run_wast_script_oracle(&raw).map_err(|e| LangError::Backend {
            backend: "wasmtime-oracle",
            detail: format!("{base_id}: {e}"),
        })?;
        Some(outs)
    } else {
        None
    };

    // 2. Parse `.wast` directives with `wast 263`
    let buf = ParseBuffer::new(&raw).map_err(|e| LangError::Backend {
        backend: "wasm-driver",
        detail: format!("{}: wast lex error: {e}", wast_path.display()),
    })?;
    let wast = parser::parse::<Wast<'_>>(&buf).map_err(|e| LangError::Backend {
        backend: "wasm-driver",
        detail: format!("{}: wast parse error: {e}", wast_path.display()),
    })?;

    let persistent_names = collect_persistent_names(&wast.directives);

    // Split into independent stateless assertions vs stateful batches!
    // `persistent_world` holds registered/referenced modules & components when they have no
    // mutable shared state, so scripts with dozens of independent `(module ...)` or
    // `(component ...)` blocks flush & reset cleanly in linear time!
    let mut world = CoreWorld {
        import_sizes: if oracle_outcomes.is_some() {
            ImportSizes::LinkedByOracle
        } else {
            ImportSizes::Exact
        },
        ..CoreWorld::default()
    };
    let mut persistent_world = world.clone();
    let mut has_mutable_shared = false;
    let mut out = Vec::new();
    let mut action_idx = 0_usize;
    let mut batch_actions: Vec<(usize, ScriptAction)> = Vec::new();
    let mut batch_idx = 0_usize;

    // Expected outcomes written in the script, keyed by action index; a batch is pinned only
    // when every action in it carries an expectation.
    let mut pins: BTreeMap<usize, String> = BTreeMap::new();

    let flush_batch = |batch_actions: &mut Vec<(usize, ScriptAction)>,
                       world: &CoreWorld,
                       pins: &BTreeMap<usize, String>,
                       out: &mut Vec<PreparedVector>,
                       batch_idx: &mut usize| {
        if batch_actions.is_empty() {
            return;
        }
        if world.is_stateful() {
            let acts: Vec<ScriptAction> = batch_actions.iter().map(|(_, a)| a.clone()).collect();
            let tname = format!("wast_batch_{}", *batch_idx);
            let kayo_test_src = build_chained_actions_test(&tname, world, &acts);
            let oracle_outcome = oracle_outcomes.as_ref().map(|v| {
                let parts: Vec<String> = batch_actions
                    .iter()
                    .map(|(oidx, _)| format_oracle_outcome(&v[*oidx]))
                    .collect();
                format!("seq:[{}]", parts.join("; "))
            });
            let pinned_expect = batch_actions
                .iter()
                .map(|(oidx, _)| pins.get(oidx).cloned())
                .collect::<Option<Vec<_>>>()
                .map(|parts| format!("seq:[{}]", parts.join("; ")));
            let count = batch_actions.len();
            out.push(PreparedVector {
                id: format!("{base_id}#batch{}:{count}actions", *batch_idx),
                kayo_test_src,
                test_name: tname,
                oracle_outcome,
                oracle_phase: None,
                pinned_expect,
                projection: VectorProjection::Driver("wasm"),
                limits: NormativeLimits::DEFAULT,
            });
            *batch_idx += 1;
            batch_actions.clear();
        } else {
            for (oidx, act) in batch_actions.drain(..) {
                let tname = format!("wast_vec_{oidx}");
                let kayo_test_src = build_single_action_test(&tname, world, &act);
                let oracle_outcome = oracle_outcomes
                    .as_ref()
                    .and_then(|v| v.get(oidx))
                    .map(format_oracle_outcome);
                out.push(PreparedVector {
                    id: format!("{base_id}#{oidx}:{}", act.name()),
                    kayo_test_src,
                    test_name: tname,
                    oracle_outcome,
                    oracle_phase: None,
                    pinned_expect: pins.get(&oidx).cloned(),
                    projection: VectorProjection::Driver("wasm"),
                    limits: NormativeLimits::DEFAULT,
                });
            }
        }
    };

    for directive in wast.directives {
        match directive {
            WastDirective::Module(mut qwat) => {
                let is_component = matches!(
                    qwat,
                    QuoteWat::Wat(Wat::Component(_)) | QuoteWat::QuoteComponent(..)
                );
                let mod_name = qwat.name().map(|id| id.name().to_owned());
                let bytes = qwat.encode().map_err(|e| LangError::Backend {
                    backend: "wasm-driver",
                    detail: format!("{}: encode error: {e}", wast_path.display()),
                })?;

                // Always flush before switching between Core and Component so batch lists stay
                // homogeneous, and reset to `persistent_world` when no mutable state is shared!
                let switching_kind = batch_actions
                    .first()
                    .is_some_and(|(_, a)| a.is_component() != is_component);
                if !has_mutable_shared && world.active_target.is_some() {
                    flush_batch(&mut batch_actions, &world, &pins, &mut out, &mut batch_idx);
                    world = persistent_world.clone();
                } else if switching_kind || (!batch_actions.is_empty() && !world.is_stateful()) {
                    flush_batch(&mut batch_actions, &world, &pins, &mut out, &mut batch_idx);
                }

                if is_component {
                    let cidx = instantiate_top_component(&mut world, &bytes, mod_name.as_deref())
                        .map_err(|detail| LangError::Backend {
                        backend: "wasm-driver",
                        detail: format!("{}: {detail}", wast_path.display()),
                    })?;
                    world.active_target = Some(ActiveTarget::Component(cidx));
                    if let Some(n) = &mod_name
                        && persistent_names.contains(n)
                    {
                        has_mutable_shared = true;
                    }
                } else {
                    let decoded =
                        decode_core_module(&bytes).map_err(|detail| LangError::Backend {
                            backend: "wasm-driver",
                            detail: format!("{}: {detail}", wast_path.display()),
                        })?;
                    world
                        .instantiate_module(&decoded, mod_name.as_deref())
                        .map_err(|detail| LangError::Backend {
                            backend: "wasm-driver",
                            detail: format!("{}: {detail}", wast_path.display()),
                        })?;
                    if let Some(n) = &mod_name
                        && persistent_names.contains(n)
                    {
                        if world.is_stateful() {
                            has_mutable_shared = true;
                        } else {
                            persistent_world = world.clone();
                        }
                    }
                }
            }
            WastDirective::Register { name, module, .. } => {
                let target = resolve_target(&world, module.map(|id| id.name())).map_err(
                    |detail| LangError::Backend {
                        backend: "wasm-driver",
                        detail: format!("{}: register: {detail}", wast_path.display()),
                    },
                )?;
                match target {
                    ActiveTarget::Core(midx) => {
                        world.registered.insert(name.to_owned(), midx);
                        let mod_is_mutable = !world.modules[midx].mem_addrs.is_empty()
                            || !world.modules[midx].table_addrs.is_empty()
                            || world.modules[midx]
                                .global_addrs
                                .iter()
                                .any(|&g| world.globals[g as usize].mutable);
                        if mod_is_mutable {
                            has_mutable_shared = true;
                        } else {
                            persistent_world = world.clone();
                        }
                    }
                    ActiveTarget::Component(cidx) => {
                        world.registered_comps.insert(name.to_owned(), cidx);
                        has_mutable_shared = true;
                    }
                }
            }
            WastDirective::Invoke(inv) => {
                let act =
                    resolve_invoke_action(&world, &inv).map_err(|detail| LangError::Backend {
                        backend: "wasm-driver",
                        detail: format!("{}: {detail}", wast_path.display()),
                    })?;
                batch_actions.push((action_idx, act));
                world.note_guest_code();
                action_idx += 1;
            }
            WastDirective::AssertReturn { exec, results, .. } => {
                let act = resolve_exec_action(&mut world, exec).map_err(|detail| {
                    LangError::Backend {
                        backend: "wasm-driver",
                        detail: format!("{}: {detail}", wast_path.display()),
                    }
                })?;
                if let Some(pin) = pin_assert_return(&results) {
                    pins.insert(action_idx, pin);
                }
                batch_actions.push((action_idx, act));
                world.note_guest_code();
                action_idx += 1;
            }
            WastDirective::AssertTrap { exec, .. } => {
                let act = resolve_exec_action(&mut world, exec).map_err(|detail| {
                    LangError::Backend {
                        backend: "wasm-driver",
                        detail: format!("{}: {detail}", wast_path.display()),
                    }
                })?;
                pins.insert(action_idx, "trap".to_owned());
                batch_actions.push((action_idx, act));
                world.note_guest_code();
                action_idx += 1;
            }
            other => {
                return Err(LangError::Backend {
                    backend: "wasm-driver",
                    detail: format!(
                        "{}: unsupported WAST directive: {other:?}",
                        wast_path.display()
                    ),
                });
            }
        }
    }

    flush_batch(&mut batch_actions, &world, &pins, &mut out, &mut batch_idx);
    Ok(out)
}

/// Resolves the action of an `assert_return` or `assert_trap` directive; every executable
/// form becomes an action so the driver's action indices stay aligned with the oracle's.
fn resolve_exec_action(world: &mut CoreWorld, exec: WastExecute<'_>) -> Result<ScriptAction, String> {
    match exec {
        WastExecute::Invoke(inv) => resolve_invoke_action(world, &inv),
        WastExecute::Get { module, global, .. } => {
            let ActiveTarget::Core(midx) = resolve_target(world, module.map(|id| id.name()))
                .map_err(|detail| format!("get: {detail}"))?
            else {
                return Err("cannot `(get ...)` on a component".to_owned());
            };
            let Some(CExportKind::Global(gidx)) = world.modules[midx].exports.get(global) else {
                return Err(format!("export global `{global}` not found"));
            };
            Ok(ScriptAction::GetGlobal {
                mod_idx: u32::try_from(midx).map_err(|_| "too many module instances".to_owned())?,
                global_idx: *gidx,
                name: global.to_owned(),
            })
        }
        WastExecute::Wat(mut wat) => inline_instantiate_action(world, &mut wat),
    }
}

/// Turns an inline `(module ...)` assertion into a [`ScriptAction::Instantiate`].
fn inline_instantiate_action(world: &mut CoreWorld, wat: &mut Wat<'_>) -> Result<ScriptAction, String> {
    if matches!(wat, Wat::Component(_)) {
        return Err(
            "inline component instantiation assertions are not supported by the wasm driver"
                .to_owned(),
        );
    }
    let bytes = wat.encode().map_err(|e| format!("encode error: {e}"))?;
    let decoded = decode_core_module(&bytes)?;
    let (mod_idx, instrs) = world.instantiate_core_deferred(&decoded)?;
    Ok(ScriptAction::Instantiate {
        mod_idx: u32::try_from(mod_idx).map_err(|_| "too many module instances".to_owned())?,
        instrs,
        name: "instantiate".to_owned(),
    })
}

fn is_nan32(bits: u32) -> bool {
    f32::from_bits(bits).is_nan()
}

fn is_nan64(bits: u64) -> bool {
    f64::from_bits(bits).is_nan()
}

/// Converts an expected core result to the oracle value domain; `None` for patterns that do
/// not denote one exact value (NaN patterns, alternatives, untyped nulls, SIMD).
fn pin_core_ret(ret: &WastRetCore<'_>) -> Option<WastOracleVal> {
    Some(match ret {
        WastRetCore::I32(n) => WastOracleVal::I32(n.cast_unsigned()),
        WastRetCore::I64(n) => WastOracleVal::I64(n.cast_unsigned()),
        WastRetCore::F32(NanPattern::Value(f)) if !is_nan32(f.bits) => WastOracleVal::F32(f.bits),
        WastRetCore::F64(NanPattern::Value(f)) if !is_nan64(f.bits) => WastOracleVal::F64(f.bits),
        WastRetCore::RefNull(Some(HeapType::Abstract {
            ty: AbstractHeapType::Func,
            ..
        })) => WastOracleVal::FuncRef(false),
        WastRetCore::RefNull(Some(HeapType::Abstract {
            ty: AbstractHeapType::Extern,
            ..
        })) => WastOracleVal::ExternRef(None),
        WastRetCore::RefExtern(Some(id)) => WastOracleVal::ExternRef(Some(*id)),
        WastRetCore::RefFunc(_) => WastOracleVal::FuncRef(true),
        _ => return None,
    })
}

#[expect(clippy::option_option, reason = "outer Option = oracle supports payload, inner Option = variant carries a payload")]
fn pin_comp_payload(v: Option<&WastVal<'_>>) -> Option<Option<Box<WastOracleVal>>> {
    match v {
        None => Some(None),
        Some(v) => Some(Some(Box::new(pin_comp_val(v)?))),
    }
}

/// Converts an expected component value to the oracle value domain; `None` for NaNs, flags
/// (whose order the oracle normalises), and maps.
fn pin_comp_val(v: &WastVal<'_>) -> Option<WastOracleVal> {
    Some(match v {
        WastVal::Bool(b) => WastOracleVal::CBool(*b),
        WastVal::U8(n) => WastOracleVal::CU8(*n),
        WastVal::S8(n) => WastOracleVal::CS8(*n),
        WastVal::U16(n) => WastOracleVal::CU16(*n),
        WastVal::S16(n) => WastOracleVal::CS16(*n),
        WastVal::U32(n) => WastOracleVal::CU32(*n),
        WastVal::S32(n) => WastOracleVal::CS32(*n),
        WastVal::U64(n) => WastOracleVal::CU64(*n),
        WastVal::S64(n) => WastOracleVal::CS64(*n),
        WastVal::F32(f) if !is_nan32(f.bits) => WastOracleVal::CF32(f.bits),
        WastVal::F64(f) if !is_nan64(f.bits) => WastOracleVal::CF64(f.bits),
        WastVal::Char(c) => WastOracleVal::CChar(u32::from(*c)),
        WastVal::String(s) => WastOracleVal::CString((*s).to_owned()),
        WastVal::List(xs) => WastOracleVal::CList(xs.iter().map(pin_comp_val).collect::<Option<_>>()?),
        WastVal::Record(fs) => WastOracleVal::CRecord(
            fs.iter()
                .map(|(k, v)| Some(((*k).to_owned(), pin_comp_val(v)?)))
                .collect::<Option<_>>()?,
        ),
        WastVal::Tuple(xs) => {
            WastOracleVal::CTuple(xs.iter().map(pin_comp_val).collect::<Option<_>>()?)
        }
        WastVal::Variant(case, payload) => {
            WastOracleVal::CVariant((*case).to_owned(), pin_comp_payload(payload.as_deref())?)
        }
        WastVal::Enum(case) => WastOracleVal::CEnum((*case).to_owned()),
        WastVal::Option(inner) => WastOracleVal::COption(pin_comp_payload(inner.as_deref())?),
        WastVal::Result(Ok(p)) => WastOracleVal::CResult(Ok(pin_comp_payload(p.as_deref())?)),
        WastVal::Result(Err(p)) => WastOracleVal::CResult(Err(pin_comp_payload(p.as_deref())?)),
        _ => return None,
    })
}

/// Formats the `assert_return` expectations in the oracle projection (`ok:[...]`), or `None`
/// when any expected value is a pattern rather than one exact value.
fn pin_assert_return(results: &[WastRet<'_>]) -> Option<String> {
    let vals = results
        .iter()
        .map(|ret| match ret {
            WastRet::Core(core) => pin_core_ret(core),
            WastRet::Component(val) => pin_comp_val(val),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    let parts: Vec<String> = vals.iter().map(format_oracle_val).collect();
    Some(format!("ok:[{}]", parts.join(", ")))
}

/// Prefix of every instantiation error that the Wasm specification defines as a trap.
const INSTANTIATION_TRAP: &str = "instantiation trap:";

impl CoreWorld {
    /// Checks that every address in the store resolves, so stepping cannot index out of range.
    fn check_addresses(&self) -> Result<(), String> {
        let within = |what: &str, addrs: &[u32], len: usize| {
            addrs
                .iter()
                .find(|&&a| a as usize >= len)
                .map_or(Ok(()), |a| Err(format!("{what} address {a} out of range ({len})")))
        };
        for m in &self.modules {
            within("function", &m.func_addrs, self.funcs.len())?;
            within("table", &m.table_addrs, self.tables.len())?;
            within("memory", &m.mem_addrs, self.mems.len())?;
            within("global", &m.global_addrs, self.globals.len())?;
            within("element", &m.elem_addrs, self.elems.len())?;
            within("data", &m.data_addrs, self.datas.len())?;
            for export in m.exports.values() {
                match *export {
                    CExportKind::Func(i) => within("exported function", &[i], m.func_addrs.len()),
                    CExportKind::Table(i) => within("exported table", &[i], m.table_addrs.len()),
                    CExportKind::Memory(i) => within("exported memory", &[i], m.mem_addrs.len()),
                    CExportKind::Global(i) => within("exported global", &[i], m.global_addrs.len()),
                }?;
            }
        }
        for &(module, start) in &self.init_calls {
            within("start module", &[module], self.modules.len())?;
            within("start function", &[start], self.modules[module as usize].func_addrs.len())?;
        }
        let funcref = |val: &CVal| match *val {
            CVal::FuncRef(Some(addr)) => within("funcref", &[addr], self.funcs.len()),
            _ => Ok(()),
        };
        let mut stored = self
            .tables
            .iter()
            .flat_map(|table| &table.elems)
            .chain(self.elems.iter().flat_map(|elem| &elem.elems))
            .chain(self.globals.iter().map(|global| &global.value));
        stored.try_for_each(funcref)?;
        let mut bodies = Vec::new();
        for func in &self.funcs {
            if let StoreFunc::Wasm { module_idx, body, .. } = func {
                within("function module", &[*module_idx], self.modules.len())?;
                bodies.push(body);
            }
        }
        while let Some(body) = bodies.pop() {
            for instr in body {
                match instr {
                    CInstr::Const(val) => funcref(val)?,
                    CInstr::Block { body, .. } | CInstr::Loop { body, .. } => bodies.push(body),
                    CInstr::If { then_body, else_body, .. } => bodies.extend([then_body, else_body]),
                    _ => {}
                }
            }
        }
        for mem in &self.mems {
            if usize::try_from(mem.pages).ok().and_then(|p| p.checked_mul(WASM_PAGE_BYTES))
                != Some(mem.data.len())
            {
                return Err(format!("memory of {} pages holds {} bytes", mem.pages, mem.data.len()));
            }
        }
        let active = match self.active_target {
            Some(ActiveTarget::Component(_)) => return Err("components are not supported".to_owned()),
            Some(ActiveTarget::Core(i)) => Some(i),
            None => None,
        };
        let instances = self.named_mods.values().chain(self.registered.values()).copied();
        instances
            .chain(active)
            .find(|&i| i >= self.modules.len())
            .map_or(Ok(()), |i| Err(format!("module instance {i} out of range")))
    }
}

/// Store of the Wasm adapter, exchanged over `kayo-adapter/1`.
#[derive(Debug, Clone)]
pub struct WasmState(CoreWorld);

/// `instantiate` or `register` action exchanged over `kayo-adapter/1`.
#[derive(Debug, Clone)]
pub struct WasmAction(WasmActionKind);

#[derive(Debug, Clone)]
enum WasmActionKind {
    Instantiate {
        module: Box<DecodedCoreModule>,
        name: Option<String>,
    },
    Register {
        name: String,
        instance: usize,
    },
}

/// `kayo-adapter/1` adapter of the core Wasm store model.
///
/// `instantiate(module, name)` allocates a module and queues its start function;
/// `register(name, instance)` makes an instance importable. It does not execute functions, and it
/// does not support components.
#[derive(Debug, Clone, Copy, Default)]
pub struct WasmStepAdapter;

impl WasmStepAdapter {
    /// Payloads with a non-default value in fields that are usually `0` or `None`.
    ///
    /// # Errors
    /// Returns a message when the payload has no JSON form.
    pub fn echo_probes() -> Result<Vec<EchoPayload>, String> {
        let offset = || vec![ConstOp::I32Const(-1), ConstOp::GlobalGet(1), ConstOp::I32Add];
        let import = |name: &str, kind| CImport {
            module: "m".to_owned(),
            name: name.to_owned(),
            kind,
        };
        let module = DecodedCoreModule {
            imports: vec![
                import(
                    "f",
                    CImportKind::Func(CFuncType {
                        params: vec![CValType::I64],
                        results: vec![CValType::F32],
                    }),
                ),
                import(
                    "t",
                    CImportKind::Table(CTableDecl { elem_ty: CValType::ExternRef, min: 1, max: Some(2) }),
                ),
                import("m", CImportKind::Memory(CMemDecl { min_pages: 1, max_pages: Some(2) })),
                import("g", CImportKind::Global { mutable: true, ty: CValType::F64 }),
            ],
            tables: vec![CTableDecl { elem_ty: CValType::ExternRef, min: 1, max: Some(2) }],
            mems: vec![CMemDecl { min_pages: 1, max_pages: Some(2) }],
            exports: BTreeMap::from([("m".to_owned(), CExportKind::Memory(1))]),
            start: Some(1),
            elems: vec![CElemDecl {
                elem_ty: CValType::FuncRef,
                mode: CElemMode::Active { table_idx: 1, offset: offset() },
                items: vec![vec![ConstOp::RefFunc(1)]],
            }],
            datas: vec![CDataDecl {
                mode: CDataMode::Active { mem_idx: 1, offset: offset() },
                bytes: vec![0, 0xff],
            }],
            ..DecodedCoreModule::default()
        };
        let action = WasmAction(WasmActionKind::Instantiate {
            module: Box::new(module),
            name: Some("m".to_owned()),
        });
        Ok(vec![EchoPayload::Action(Self.encode_action(&action)?)])
    }
}

impl StepAdapter for WasmStepAdapter {
    type State = WasmState;
    type Action = WasmAction;
    type Event = std::convert::Infallible;

    fn decode_state(&self, state: &Value) -> Result<WasmState, String> {
        let world: CoreWorld = from_json(state)?;
        world.check_addresses()?;
        Ok(WasmState(world))
    }

    fn encode_state(&self, state: &WasmState) -> Result<Value, String> {
        to_json(&state.0)
    }

    fn decode_action(&self, action: &ActionPayload) -> Result<WasmAction, String> {
        let kind = match (action.rule.as_str(), action.inputs.as_slice()) {
            ("instantiate", [module, name]) => WasmActionKind::Instantiate {
                module: Box::new(from_json(module)?),
                name: from_json(name)?,
            },
            ("register", [name, instance]) => WasmActionKind::Register {
                name: from_json(name)?,
                instance: from_json(instance)?,
            },
            _ => return Err(unknown_action(action)),
        };
        Ok(WasmAction(kind))
    }

    fn encode_action(&self, action: &WasmAction) -> Result<ActionPayload, String> {
        let (rule, inputs) = match &action.0 {
            WasmActionKind::Instantiate { module, name } => {
                ("instantiate", vec![to_json(module)?, to_json(name)?])
            }
            WasmActionKind::Register { name, instance } => {
                ("register", vec![to_json(name)?, to_json(instance)?])
            }
        };
        Ok(ActionPayload { rule: rule.to_owned(), inputs })
    }

    fn decode_event(&self, event: &Value) -> Result<Self::Event, String> {
        Err(format!("the wasm adapter emits no events, got {event}"))
    }

    fn encode_event(&self, event: &Self::Event) -> Result<Value, String> {
        match *event {}
    }

    fn step(
        &mut self,
        state: &mut WasmState,
        action: &WasmAction,
    ) -> Result<StepEffect<Self::Event>, String> {
        let world = &mut state.0;
        let outcome = match &action.0 {
            WasmActionKind::Instantiate { module, name } => {
                match world.instantiate_module(module, name.as_deref()) {
                    Ok(_) => StepOutcome::Stepped,
                    Err(e) if e.starts_with(INSTANTIATION_TRAP) => StepOutcome::Refused {
                        code: "instantiation-trap".to_owned(),
                    },
                    Err(e) => return Err(e),
                }
            }
            WasmActionKind::Register { name, instance } => {
                world.registered.insert(name.clone(), *instance);
                StepOutcome::Stepped
            }
        };
        if outcome == StepOutcome::Stepped {
            world.check_addresses()?;
        }
        Ok(StepEffect { events: Vec::new(), outcome })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use kayo_lang_verify::lang::adapter_proto::{
        AdapterServer, Blame, DifferentialCase, Finding, InProcessTransport, StepObservation,
        run_differential,
    };
    use kayo_lang_verify::lang::compare::CompareLeg;
    use serde_json::json;
    use std::cell::Cell;
    use std::rc::Rc;

    fn module_bytes(src: &str) -> Vec<u8> {
        let buf = ParseBuffer::new(src).expect("lex");
        let mut wat = parser::parse::<Wat<'_>>(&buf).expect("parse");
        wat.encode().expect("encode")
    }

    fn decode(src: &str) -> Result<DecodedCoreModule, String> {
        decode_core_module(&module_bytes(src))
    }

    fn prepare(src: &str) -> Result<Vec<PreparedVector>, LangError> {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("t.wast");
        fs::write(&path, src).expect("write wast");
        prepare_wast_vectors("t", &path, false)
    }

    #[test]
    fn decoder_validates_modules_before_decoding() {
        let err = decode("(module (func (result i32)))").expect_err("ill-typed");
        assert!(err.contains("invalid core module"), "{err}");
        assert!(decode("(module (memory i64 1))").is_err());
        assert!(decode("(module (memory 1 2 shared))").is_err());
        assert!(decode("(module (import \"m\" \"mem\" (memory i64 1)))").is_err());
    }

    #[test]
    fn decoder_caps_initial_table_and_memory_sizes() {
        let err = decode("(module (memory 1025))").expect_err("memory cap");
        assert!(err.contains("driver limit"), "{err}");
        let err = decode("(module (table 65537 funcref))").expect_err("table cap");
        assert!(err.contains("driver limit"), "{err}");
        assert!(decode("(module (memory 1024) (table 65536 funcref))").is_ok());
        assert!(zeroed_bytes(10, 5, "memory").is_err());
        assert_eq!(zeroed_bytes(4, 5, "memory").expect("in cap").len(), 4);
        assert!(filled_table(MAX_DRIVER_TABLE_ELEMENTS + 1, CVal::FuncRef(None)).is_err());
    }

    #[test]
    fn in_bounds_active_segments_are_applied() {
        let m = decode(
            r#"(module (memory 1) (table 2 funcref) (func $f)
                (elem (i32.const 1) $f) (data (i32.const 2) "ab"))"#,
        )
        .expect("decode");
        let mut world = CoreWorld::default();
        world.instantiate_module(&m, None).expect("instantiate");
        assert_eq!(&world.mems[0].data[2..4], b"ab");
        assert!(matches!(world.tables[0].elems[1], CVal::FuncRef(Some(_))));
    }

    #[test]
    fn out_of_bounds_active_segments_fail_closed() {
        for src in [
            r#"(module (memory 1) (data (i32.const 65535) "ab"))"#,
            r"(module (table 1 funcref) (func $f) (elem (i32.const 1) $f))",
        ] {
            let m = decode(src).expect("decode");
            let err = CoreWorld::default()
                .instantiate_module(&m, None)
                .expect_err("out of bounds");
            assert!(err.contains("out of bounds"), "{src}: {err}");
        }
    }

    #[test]
    fn non_i32_segment_offsets_are_rejected() {
        assert!(active_offset(CVal::I64(0), "data", 0).is_err());
        assert_eq!(active_offset(CVal::I32(7), "data", 0), Ok(7));
    }

    #[test]
    fn inline_module_assertions_are_instantiate_actions() {
        let vecs = prepare(
            r#"(module (memory 1))
            (assert_trap (module (memory 1) (data (i32.const 65535) "ab")) "out of bounds")"#,
        )
        .expect("prepare");
        assert_eq!(vecs.len(), 1);
        assert!(vecs[0].kayo_test_src.contains("Instr::MemoryInit(0)"));
        assert!(vecs[0].kayo_test_src.contains("Instr::DataDrop(0)"));
        assert_eq!(vecs[0].pinned_expect.as_deref(), Some("seq:[trap]"));
    }

    #[test]
    fn inline_start_functions_run_inside_the_action() {
        let vecs = prepare(r#"(assert_trap (module (func $s unreachable) (start $s)) "unreachable")"#)
            .expect("prepare");
        assert_eq!(vecs.len(), 1);
        assert_eq!(vecs[0].id, "t#0:instantiate");
        assert!(vecs[0].kayo_test_src.contains("Instr::Call(0)"));
        assert_eq!(vecs[0].pinned_expect.as_deref(), Some("trap"));
    }

    #[test]
    fn inline_component_assertions_fail_closed() {
        let err = prepare("(assert_return (component))").expect_err("component");
        assert!(err.to_string().contains("inline component"), "{err}");
    }

    #[test]
    fn assert_return_expectations_are_pinned() {
        let vecs = prepare(
            r#"(module (func (export "f") (result i32 f32) i32.const -1 f32.const 1.5))
            (assert_return (invoke "f") (i32.const -1) (f32.const 1.5))
            (assert_return (invoke "f") (i32.const -1) (f32.const nan:canonical))"#,
        )
        .expect("prepare");
        assert_eq!(vecs.len(), 2);
        assert_eq!(
            vecs[0].pinned_expect.as_deref(),
            Some("ok:[i32(4294967295), f32(1069547520)]")
        );
        assert_eq!(vecs[1].pinned_expect, None);
    }

    #[test]
    fn component_expectations_pin_exact_values_only() {
        assert_eq!(pin_comp_val(&WastVal::U8(3)), Some(WastOracleVal::CU8(3)));
        assert_eq!(pin_comp_val(&WastVal::Flags(vec!["a"])), None);
        assert_eq!(
            pin_comp_val(&WastVal::Option(Some(Box::new(WastVal::Bool(true))))),
            Some(WastOracleVal::COption(Some(Box::new(WastOracleVal::CBool(true)))))
        );
    }

    const NAMED_OPERATORS: &str = "\
        i32.load i64.load f32.load f64.load i32.load8_s i32.load8_u i32.load16_s i32.load16_u \
        i64.load8_s i64.load8_u i64.load16_s i64.load16_u i64.load32_s i64.load32_u i32.store \
        i64.store f32.store f64.store i32.store8 i32.store16 i64.store8 i64.store16 i64.store32 \
        i32.clz i32.ctz i32.popcnt i32.extend8_s i32.extend16_s i64.clz i64.ctz i64.popcnt \
        i64.extend8_s i64.extend16_s i64.extend32_s i32.add i32.sub i32.mul i32.div_u i32.div_s \
        i32.rem_u i32.rem_s i32.and i32.or i32.xor i32.shl i32.shr_u i32.shr_s i32.rotl i32.rotr \
        i64.add i64.sub i64.mul i64.div_u i64.div_s i64.rem_u i64.rem_s i64.and i64.or i64.xor \
        i64.shl i64.shr_u i64.shr_s i64.rotl i64.rotr i32.eq i32.ne i32.lt_u i32.lt_s i32.gt_u \
        i32.gt_s i32.le_u i32.le_s i32.ge_u i32.ge_s i64.eq i64.ne i64.lt_u i64.lt_s i64.gt_u \
        i64.gt_s i64.le_u i64.le_s i64.ge_u i64.ge_s f32.abs f32.neg f32.ceil f32.floor \
        f32.trunc f32.nearest f32.sqrt f64.abs f64.neg f64.ceil f64.floor f64.trunc f64.nearest \
        f64.sqrt f32.add f32.sub f32.mul f32.div f32.min f32.max f32.copysign f64.add f64.sub \
        f64.mul f64.div f64.min f64.max f64.copysign f32.eq f32.ne f32.lt f32.gt f32.le f32.ge \
        f64.eq f64.ne f64.lt f64.gt f64.le f64.ge i32.wrap_i64 i64.extend_i32_s i64.extend_i32_u \
        f32.demote_f64 f64.promote_f32 f32.convert_i32_s f32.convert_i32_u f32.convert_i64_s \
        f32.convert_i64_u f64.convert_i32_s f64.convert_i32_u f64.convert_i64_s \
        f64.convert_i64_u i32.trunc_f32_s i32.trunc_f32_u i32.trunc_f64_s i32.trunc_f64_u \
        i64.trunc_f32_s i64.trunc_f32_u i64.trunc_f64_s i64.trunc_f64_u i32.reinterpret_f32 \
        i64.reinterpret_f64 f32.reinterpret_i32 f64.reinterpret_i64";

    #[test]
    fn every_named_operator_survives_the_echo() {
        let body: String = NAMED_OPERATORS
            .split_whitespace()
            .fold(String::new(), |body, op| body + "unreachable " + op + "\n");
        let module = decode(&format!("(module (memory 1) (func {body} unreachable))")).expect("decode");
        let sent = instantiate(&module, None);
        let action = WasmStepAdapter.decode_action(&sent).expect("known operators");
        assert_eq!(WasmStepAdapter.encode_action(&action).expect("encode"), sent);
        let text = sent.inputs[0].to_string();
        for name in OP_NAMES {
            assert!(text.contains(name), "{name} is not produced by the decoder");
        }
    }

    fn instantiate(module: &DecodedCoreModule, name: Option<&str>) -> ActionPayload {
        ActionPayload {
            rule: "instantiate".to_owned(),
            inputs: vec![to_json(module).expect("json"), json!(name)],
        }
    }

    fn two_memories(mem_idx: u32) -> DecodedCoreModule {
        let mem = || CMemDecl { min_pages: 1, max_pages: None };
        DecodedCoreModule {
            mems: vec![mem(), mem()],
            datas: vec![CDataDecl {
                mode: CDataMode::Active { mem_idx, offset: vec![ConstOp::I32Const(2)] },
                bytes: b"ab".to_vec(),
            }],
            ..DecodedCoreModule::default()
        }
    }

    fn store_after(module: &DecodedCoreModule) -> Value {
        let mut world = CoreWorld::default();
        world.instantiate_module(module, None).expect("instantiate");
        to_json(&world).expect("json")
    }

    fn case_for(module: &DecodedCoreModule, state: Value, outcome: StepOutcome) -> DifferentialCase {
        let observed = vec![StepObservation { state, events: Vec::new(), outcome }];
        DifferentialCase {
            case: "wasm".to_owned(),
            init: to_json(&CoreWorld::default()).expect("json"),
            actions: vec![instantiate(module, None)],
            kayo: BTreeMap::from([
                (CompareLeg::CoreEval, observed.clone()),
                (CompareLeg::Native, observed),
            ]),
            ..DifferentialCase::default()
        }
    }

    struct LossyMemIdx {
        inner: WasmStepAdapter,
        steps: Rc<Cell<usize>>,
        remove_field: bool,
    }

    impl StepAdapter for LossyMemIdx {
        type State = WasmState;
        type Action = WasmAction;
        type Event = std::convert::Infallible;

        fn decode_state(&self, state: &Value) -> Result<WasmState, String> {
            self.inner.decode_state(state)
        }
        fn encode_state(&self, state: &WasmState) -> Result<Value, String> {
            self.inner.encode_state(state)
        }
        fn decode_action(&self, action: &ActionPayload) -> Result<WasmAction, String> {
            let mut action = self.inner.decode_action(action)?;
            if let WasmActionKind::Instantiate { module, .. } = &mut action.0 {
                for data in &mut module.datas {
                    if let CDataMode::Active { mem_idx, .. } = &mut data.mode {
                        *mem_idx = 0;
                    }
                }
            }
            Ok(action)
        }
        fn encode_action(&self, action: &WasmAction) -> Result<ActionPayload, String> {
            let mut out = self.inner.encode_action(action)?;
            if self.remove_field
                && let Some(active) = out.inputs[0]
                    .pointer_mut("/datas/0/mode/Active")
                    .and_then(Value::as_object_mut)
            {
                active.remove("mem_idx");
            }
            Ok(out)
        }
        fn decode_event(&self, event: &Value) -> Result<Self::Event, String> {
            self.inner.decode_event(event)
        }
        fn encode_event(&self, event: &Self::Event) -> Result<Value, String> {
            self.inner.encode_event(event)
        }
        fn step(
            &mut self,
            state: &mut WasmState,
            action: &WasmAction,
        ) -> Result<StepEffect<Self::Event>, String> {
            self.steps.set(self.steps.get() + 1);
            self.inner.step(state, action)
        }
    }

    #[test]
    fn active_data_segments_step_into_their_memory() {
        let module = two_memories(1);
        let case = case_for(&module, store_after(&module), StepOutcome::Stepped);
        assert_ne!(store_after(&module), store_after(&two_memories(0)));
        let mut server = AdapterServer::new(WasmStepAdapter);
        assert_eq!(
            run_differential(&mut InProcessTransport(&mut server), &case),
            Finding::Agree { steps: 1 }
        );
    }

    #[test]
    fn lost_mem_idx_blames_the_adapter_before_any_step() {
        let observable = two_memories(1);
        let hidden = two_memories(0);
        for remove_field in [true, false] {
            for (module, probes) in [
                (&observable, Vec::new()),
                (&hidden, WasmStepAdapter::echo_probes().expect("probes")),
            ] {
                let mut case = case_for(module, store_after(module), StepOutcome::Stepped);
                case.echo_probes = probes;
                let steps = Rc::new(Cell::new(0));
                let mut server = AdapterServer::new(LossyMemIdx {
                    inner: WasmStepAdapter,
                    steps: Rc::clone(&steps),
                    remove_field,
                });
                let finding = run_differential(&mut InProcessTransport(&mut server), &case);
                let Finding::Blamed { blame: Blame::Adapter, step: None, rationale, .. } = &finding
                else {
                    panic!("{finding:?}");
                };
                assert!(rationale.contains("mem_idx"), "{rationale}");
                assert_eq!(steps.get(), 0);
            }
        }
    }

    #[test]
    fn out_of_bounds_segments_refuse_the_step() {
        let mut module = two_memories(1);
        module.datas[0].bytes = vec![0; WASM_PAGE_BYTES];
        let empty = to_json(&CoreWorld::default()).expect("json");
        let refused = StepOutcome::Refused { code: "instantiation-trap".to_owned() };
        let case = case_for(&module, empty, refused);
        let mut server = AdapterServer::new(WasmStepAdapter);
        assert_eq!(
            run_differential(&mut InProcessTransport(&mut server), &case),
            Finding::Agree { steps: 1 }
        );
    }

    #[test]
    fn unresolvable_stores_and_modules_are_errors() {
        let mut world = CoreWorld::default();
        world.registered.insert("m".to_owned(), 0);
        let state = to_json(&world).expect("json");
        assert!(WasmStepAdapter.decode_state(&state).is_err());
        let mut module = two_memories(1);
        module.exports.insert("f".to_owned(), CExportKind::Func(7));
        let action = WasmStepAdapter
            .decode_action(&instantiate(&module, None))
            .expect("decode");
        let mut state = WasmState(CoreWorld::default());
        assert!(WasmStepAdapter.step(&mut state, &action).is_err());
    }

    fn world_after(src: &str) -> Value {
        store_after(&decode(src).expect("decode"))
    }

    #[test]
    fn adapter_addresses_are_checked() {
        let base = world_after(
            "(module (table 1 funcref) (global funcref (ref.func $f)) (elem func $f) (func $f) (start $f))",
        );
        let nested = |leaf: Value| {
            let block = |name: &str, body: Value| json!([{ name: { "param_arity": 0, "result_arity": 0, "body": body } }]);
            json!([{ "If": {
                "param_arity": 0, "result_arity": 0,
                "then_body": [],
                "else_body": block("Block", block("Loop", json!([leaf]))),
            } }])
        };
        let replaced = |pointer: &str, value: Value| {
            let mut state = base.clone();
            *state.pointer_mut(pointer).expect(pointer) = value;
            WasmStepAdapter.decode_state(&state)
        };
        for (pointer, good, bad) in [
            ("/init_calls/0", json!([0, 0]), json!([9, 0])),
            ("/init_calls/0", json!([0, 0]), json!([0, 9])),
            ("/funcs/0/Wasm/module_idx", json!(0), json!(9)),
            ("/tables/0/elems/0", json!({ "FuncRef": 0 }), json!({ "FuncRef": 9 })),
            ("/elems/0/elems/0", json!({ "FuncRef": 0 }), json!({ "FuncRef": 9 })),
            ("/globals/0/value", json!({ "FuncRef": 0 }), json!({ "FuncRef": 9 })),
            (
                "/funcs/0/Wasm/body",
                nested(json!({ "Const": { "FuncRef": 0 } })),
                nested(json!({ "Const": { "FuncRef": 9 } })),
            ),
        ] {
            replaced(pointer, good).unwrap_or_else(|e| panic!("{pointer}: {e}"));
            assert!(replaced(pointer, bad).is_err(), "{pointer} must be checked");
        }
        let mut module = two_memories(1);
        module.start = Some(7);
        let action = WasmStepAdapter.decode_action(&instantiate(&module, None)).expect("decode");
        assert!(WasmStepAdapter.step(&mut WasmState(CoreWorld::default()), &action).is_err());
    }

    const EXPORTER: &str = r#"(module $m
        (func (export "f") (param i32) (result i32) local.get 0)
        (table (export "t") 2 3 funcref) (table (export "unbounded_t") 2 funcref)
        (memory (export "mem") 2 3)
        (global (export "g") i32 (i32.const 1)))
        (module $n (memory (export "unbounded_mem") 2))
        (register "m" $m) (register "n" $n)"#;

    #[test]
    fn import_types_must_match() {
        let link = |import: &str| prepare(&format!("{EXPORTER} (module (import {import}))"));
        for import in [
            r#""m" "f" (func (param i32) (result i32))"#,
            r#""m" "t" (table 1 funcref)"#,
            r#""m" "t" (table 2 4 funcref)"#,
            r#""m" "mem" (memory 1)"#,
            r#""m" "mem" (memory 2 3)"#,
            r#""n" "unbounded_mem" (memory 0)"#,
            r#""m" "g" (global i32)"#,
        ] {
            link(import).unwrap_or_else(|e| panic!("{import}: {e}"));
        }
        for import in [
            r#""m" "f" (func (param i32))"#,
            r#""m" "f" (func (param i64) (result i32))"#,
            r#""m" "t" (table 1 externref)"#,
            r#""m" "t" (table 3 funcref)"#,
            r#""m" "t" (table 1 2 funcref)"#,
            r#""m" "unbounded_t" (table 1 5 funcref)"#,
            r#""m" "mem" (memory 3)"#,
            r#""m" "mem" (memory 1 2)"#,
            r#""n" "unbounded_mem" (memory 1 5)"#,
            r#""m" "g" (global i64)"#,
            r#""m" "g" (global (mut i32))"#,
        ] {
            let err = link(import).expect_err(import).to_string();
            assert!(err.contains("incompatible import type"), "{import}: {err}");
        }
    }

    #[test]
    fn import_types_survive_the_echo() {
        let module = decode(
            r#"(module (import "m" "f" (func (param i32) (result i64)))
                (import "m" "t" (table 1 2 externref)) (import "m" "mem" (memory 3 4))
                (import "m" "g" (global (mut f32))))"#,
        )
        .expect("decode");
        let sent = instantiate(&module, None);
        let action = WasmStepAdapter.decode_action(&sent).expect("action");
        assert_eq!(WasmStepAdapter.encode_action(&action).expect("encode"), sent);
        let kinds: Vec<&Value> = (0..4)
            .filter_map(|i| sent.inputs[0].pointer(&format!("/imports/{i}/kind")))
            .collect();
        assert_eq!(
            json!(kinds),
            json!([
                { "Func": { "params": ["I32"], "results": ["I64"] } },
                { "Table": { "elem_ty": "ExternRef", "min": 1, "max": 2 } },
                { "Memory": { "min_pages": 3, "max_pages": 4 } },
                { "Global": { "mutable": true, "ty": "F32" } },
            ])
        );
    }

    fn growing(limits: &str, importer: &str) -> String {
        format!(
            r#"(module $m (memory (export "mem") {limits})
                (func (export "grow") (drop (memory.grow (i32.const 1)))))
            (register "m" $m) (invoke "grow") {importer}"#
        )
    }

    #[test]
    fn import_size_after_growth_is_undecided_without_the_oracle() {
        let importer = r#"(module (import "m" "mem" (memory 2)))"#;
        let refused = |src: &str, why: &str| {
            let err = prepare(src).expect_err(src).to_string();
            assert!(err.contains(why), "{src}: {err}");
        };
        refused(&growing("1", importer), "cannot decide import");
        refused(&growing("1 1", importer), "incompatible import type");
        refused(&growing("1", r#"(module (import "m" "mem" (memory 2 3)))"#), "incompatible import type");
        refused(
            r#"(module $m (memory (export "mem") 1) (func $g (drop (memory.grow (i32.const 1)))) (start $g))
                (register "m" $m) (module (import "m" "mem" (memory 2)))"#,
            "cannot decide import",
        );
        prepare(&growing("1", r#"(module (import "m" "mem" (memory 1)))"#)).expect("no size deficit");
    }

    #[cfg(feature = "wasm-hooks")]
    #[test]
    fn import_size_after_growth_follows_the_oracle() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("t.wast");
        let importer = r#"(module (import "m" "mem" (memory 2)) (func (export "s") (result i32) memory.size))
            (assert_return (invoke "s") (i32.const 2))"#;
        fs::write(&path, growing("1", importer)).expect("write wast");
        let vecs = prepare_wast_vectors("t", &path, true).expect("prepare");
        assert_eq!(vecs.len(), 1);
        assert_eq!(vecs[0].oracle_outcome.as_deref(), Some("seq:[ok:[]; ok:[i32(2)]]"));
        fs::write(&path, growing("1", r#"(module (import "m" "mem" (memory 2 3)))"#)).expect("write wast");
        assert!(prepare_wast_vectors("t", &path, true).is_err());
    }

    #[test]
    fn traps_after_imported_writes_are_errors() {
        let mut world = CoreWorld::default();
        let exporter = decode(r#"(module (memory (export "mem") 1) (table (export "t") 2 funcref))"#);
        world.instantiate_module(&exporter.expect("decode"), None).expect("instantiate");
        world.registered.insert("m".to_owned(), 0);
        let step = |src: &str| {
            let module = decode(src).expect("decode");
            let action = WasmStepAdapter.decode_action(&instantiate(&module, None)).expect("action");
            WasmStepAdapter
                .step(&mut WasmState(world.clone()), &action)
                .map(|effect| effect.outcome)
        };
        for src in [
            r#"(module (import "m" "mem" (memory 1)) (data (i32.const 0) "a") (data (i32.const 65536) "b"))"#,
            r#"(module (import "m" "t" (table 2 funcref)) (func $f) (elem (i32.const 0) $f) (elem (i32.const 2) $f))"#,
            r#"(module (import "m" "t" (table 2 funcref)) (memory 1) (func $f)
                (elem (i32.const 0) $f) (data (i32.const 65536) "b"))"#,
        ] {
            let err = step(src).expect_err(src);
            assert!(err.contains("imported"), "{src}: {err}");
        }
        for src in [
            r#"(module (import "m" "mem" (memory 1)) (data (i32.const 0) "") (data (i32.const 65536) "b"))"#,
            r#"(module (import "m" "mem" (memory 1)) (data (i32.const 65536) "b") (data (i32.const 0) "a"))"#,
            r#"(module (memory 1) (data (i32.const 0) "a") (data (i32.const 65536) "b"))"#,
        ] {
            assert_eq!(
                step(src),
                Ok(StepOutcome::Refused { code: "instantiation-trap".to_owned() }),
                "{src}"
            );
        }
    }

    #[test]
    fn nonzero_memory_indices_are_refused() {
        let body = |instr: &str| {
            decode(&format!(r#"(module (memory 1) (memory 1) (data $d "x") (func {instr}))"#))
        };
        for (instr, operands, result) in [
            ("i32.load M", 1, "drop"),
            ("i64.load32_u M", 1, "drop"),
            ("i32.store M", 2, ""),
            ("memory.size M", 0, "drop"),
            ("memory.grow M", 1, "drop"),
            ("memory.fill M", 3, ""),
            ("memory.init M $d", 3, ""),
            ("memory.copy M 0", 3, ""),
            ("memory.copy 0 M", 3, ""),
        ] {
            let with = |mem: &str| {
                format!("{} {} {result}", "i32.const 0 ".repeat(operands), instr.replace('M', mem))
            };
            body(&with("0")).unwrap_or_else(|e| panic!("{instr}: {e}"));
            let err = body(&with("1")).expect_err(instr);
            assert!(err.contains("memory 1"), "{instr}: {err}");
        }
    }

    #[test]
    fn unsupported_directives_are_refused() {
        for directive in [
            r#"(assert_invalid (module (func (result i32))) "type mismatch")"#,
            r#"(assert_malformed (module quote "(func") "unexpected end")"#,
            r#"(assert_unlinkable (module (import "x" "y" (func))) "unknown import")"#,
            r#"(assert_exhaustion (invoke "f") "call stack exhausted")"#,
        ] {
            let err = prepare(&format!(r#"(module (func (export "f"))) {directive}"#)).expect_err(directive);
            assert!(err.to_string().contains("unsupported WAST directive"), "{directive}: {err}");
        }
    }
}
