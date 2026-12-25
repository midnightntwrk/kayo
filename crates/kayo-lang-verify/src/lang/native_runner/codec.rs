//! Tagged JSON encoding of [`Val`] arguments, and the worker decoders of declared data types.
//!
//! Every value is `[tag, ...]`. Integers are decimal text, floats are their bit pattern in
//! hexadecimal and bytes are hexadecimal text. Fields are `[name, value]` in name order.

use super::super::backend::native::types::{bare_ident, mangle_user_type};
use super::super::core_ir::{
    BuiltinOp, CoreProgram, CtorOwner, Expr, FieldDecl, FloatWidth, IntWidth, QualTarget, TypeExpr,
    VariantDecl, VariantKind,
};
use super::super::resolve::substitute;
use super::super::u256::KayoU256;
use super::super::val::{CtorStructVal, CtorVal, StepVal, StructVal, Val, mask_width};
use kayo_native_rt::{KayoF32, KayoF64, KayoInt};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::sync::{Arc, OnceLock};

/// Deepest value sent to a worker. One level nests at most two arrays, and the worker parser
/// accepts 4096 of them.
const MAX_VALUE_DEPTH: usize = 1024;

fn text(s: impl Into<String>) -> Value {
    Value::String(s.into())
}

fn node(tag: &str, items: impl IntoIterator<Item = Value>) -> Value {
    Value::Array(std::iter::once(text(tag)).chain(items).collect())
}

fn fields(values: &BTreeMap<String, Val>) -> impl Iterator<Item = Value> {
    values
        .iter()
        .map(|(name, v)| Value::Array(vec![text(name), encode_node(v)]))
}

const fn int_tag(width: IntWidth) -> &'static str {
    match width {
        IntWidth::U8 => "u8",
        IntWidth::U16 => "u16",
        IntWidth::U32 => "u32",
        IntWidth::U64 => "u64",
        IntWidth::I64 => "i64",
        IntWidth::U256 => "u256",
        IntWidth::Int => "int",
    }
}

pub(super) fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

/// Tagged form of `value`, or `None` when it is nested too deeply for the worker.
pub(super) fn encode(value: &Val) -> Option<Value> {
    (!value.depth_exceeds(MAX_VALUE_DEPTH)).then(|| encode_node(value))
}

fn encode_node(value: &Val) -> Value {
    match value {
        Val::Unit => node("unit", []),
        Val::Bool(b) => node("bool", [Value::Bool(*b)]),
        Val::Z(n) => node("int", [text(n.to_string())]),
        Val::Int(width, n) => node(int_tag(*width), [text(n.to_string())]),
        Val::U256(n) => node("u256", [text(n.to_dec_string())]),
        Val::F32(x) => node("f32", [text(format!("{:08x}", x.to_bits()))]),
        Val::F64(x) => node("f64", [text(format!("{:016x}", x.to_bits()))]),
        Val::Bytes(bytes) => node("bytes", [text(hex(bytes))]),
        Val::Str(s) => node("str", [text(s.as_str())]),
        Val::Some(v) => node("some", [encode_node(v)]),
        Val::None => node("none", []),
        Val::Ok(v) => node("ok", [encode_node(v)]),
        Val::Err(v) => node("err", [encode_node(v)]),
        Val::Tuple(a, b) => node("tuple", [encode_node(a), encode_node(b)]),
        Val::List(xs) => node("list", xs.iter().map(encode_node)),
        Val::Map(entries) => node(
            "map",
            entries
                .iter()
                .map(|(k, v)| Value::Array(vec![encode_node(k), encode_node(v)])),
        ),
        Val::Set(xs) => node("set", xs.iter().map(encode_node)),
        Val::Struct(sv) => {
            let StructVal { name, fields: values } = &**sv;
            node("struct", std::iter::once(text(name)).chain(fields(values)))
        }
        Val::Ctor(cv) => {
            let CtorVal { enum_name: owner, variant, args } = &**cv;
            node(
                "ctor",
                [text(owner), text(variant)]
                    .into_iter()
                    .chain(args.iter().map(encode_node)),
            )
        }
        Val::CtorStruct(csv) => {
            let CtorStructVal { enum_name: owner, variant, fields: values } = &**csv;
            node(
                "ctor_struct",
                [text(owner), text(variant)]
                    .into_iter()
                    .chain(fields(values)),
            )
        }
        Val::Step(step) => {
            let StepVal { machine, tapes, state, event } = &**step;
            node(
                "step",
                [
                    text(machine),
                    node(
                        "struct",
                        std::iter::once(text("Tapes")).chain(fields(tapes)),
                    ),
                    encode_node(state),
                    encode_node(event),
                ],
            )
        }
    }
}

/// Data declaration named by a [`TypeExpr::Named`].
enum Data<'a> {
    Struct {
        params: Vec<String>,
        fields: &'a [FieldDecl],
    },
    Variants {
        owner: &'a str,
        params: Vec<String>,
        variants: &'a [VariantDecl],
    },
    Tapes(&'a super::super::core_ir::CoreMachine),
    Step(&'a super::super::core_ir::CoreMachine),
}

fn builtin_span_fields() -> &'static [FieldDecl] {
    static FIELDS: OnceLock<[FieldDecl; 4]> = OnceLock::new();
    FIELDS.get_or_init(|| {
        [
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
        ]
    })
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum DataKey {
    User(String),
    MachineTapes(String),
    MachineState(String),
    MachineStep(String),
    BuiltinSpan,
}

fn resolve_key(core: &CoreProgram, name: &str) -> Option<DataKey> {
    if core.structs.iter().any(|s| s.name == name) || core.enums.iter().any(|e| e.name == name) {
        return Some(DataKey::User(name.to_owned()));
    }
    let machine = |suffix: &str| {
        let owner = name.strip_suffix(suffix)?;
        core.machines
            .iter()
            .find(|m| m.name == owner && m.generic_params.is_empty())
    };
    if let Some(m) = machine("State").filter(|m| !m.states.is_empty()) {
        return Some(DataKey::MachineState(m.name.clone()));
    }
    if let Some(m) = machine("Tapes") {
        return Some(DataKey::MachineTapes(m.name.clone()));
    }
    if let Some(m) = machine("__Step") {
        return Some(DataKey::MachineStep(m.name.clone()));
    }
    (name == "Span").then_some(DataKey::BuiltinSpan)
}

fn data_for_key<'a>(core: &'a CoreProgram, key: &DataKey) -> Option<Data<'a>> {
    match key {
        DataKey::User(name) => {
            if let Some(s) = core.structs.iter().find(|s| s.name == *name) {
                return Some(Data::Struct {
                    params: s.generic_param_names(),
                    fields: &s.fields,
                });
            }
            core.enums
                .iter()
                .find(|e| e.name == *name)
                .map(|e| Data::Variants {
                    owner: &e.name,
                    params: e.generic_param_names(),
                    variants: &e.variants,
                })
        }
        DataKey::MachineState(mname) => core
            .machines
            .iter()
            .find(|m| m.name == *mname && m.generic_params.is_empty() && !m.states.is_empty())
            .map(|m| Data::Variants {
                owner: &m.name,
                params: Vec::new(),
                variants: &m.states,
            }),
        DataKey::MachineTapes(mname) => core
            .machines
            .iter()
            .find(|m| m.name == *mname && m.generic_params.is_empty())
            .map(Data::Tapes),
        DataKey::MachineStep(mname) => core
            .machines
            .iter()
            .find(|m| m.name == *mname && m.generic_params.is_empty())
            .map(Data::Step),
        DataKey::BuiltinSpan => Some(Data::Struct {
            params: Vec::new(),
            fields: builtin_span_fields(),
        }),
    }
}

fn data<'a>(core: &'a CoreProgram, name: &str) -> Option<Data<'a>> {
    resolve_key(core, name).and_then(|key| data_for_key(core, &key))
}

fn variant_types(variants: &[VariantDecl]) -> impl Iterator<Item = &TypeExpr> {
    variants.iter().flat_map(|v| {
        let (tuple, named): (&[TypeExpr], &[FieldDecl]) = match &v.kind {
            VariantKind::Unit => (&[], &[]),
            VariantKind::Tuple(ts) => (ts, &[]),
            VariantKind::Struct(fs) => (&[], fs),
        };
        tuple.iter().chain(named.iter().map(|f| &f.ty))
    })
}

/// Data types the worker must decode to receive the arguments of a set of functions.
#[derive(Default)]
pub(super) struct DataTypes(BTreeSet<DataKey>);

impl DataTypes {
    /// Adds the data types of `ty`. Returns `false`, leaving `self` unchanged, when some part of
    /// `ty` has no decoder.
    pub(super) fn add(&mut self, core: &CoreProgram, ty: &TypeExpr) -> bool {
        let mut keys = self.0.clone();
        let supported = collect(core, ty, &[], &mut keys);
        if supported {
            self.0 = keys;
        }
        supported
    }

    /// `Decode` implementations of the collected types.
    pub(super) fn emit(&self, core: &CoreProgram, out: &mut String) {
        for key in &self.0 {
            let Some(data) = data_for_key(core, key) else {
                continue;
            };
            emit_decoder(out, key, &data);
        }
    }
}

fn collect_key(core: &CoreProgram, key: DataKey, keys: &mut BTreeSet<DataKey>) -> bool {
    let Some(data) = data_for_key(core, &key) else {
        return false;
    };
    if !keys.insert(key) {
        return true;
    }
    match data {
        Data::Struct { params, fields, .. } => {
            fields.iter().all(|f| collect(core, &f.ty, &params, keys))
        }
        Data::Variants {
            params, variants, ..
        } => variant_types(variants).all(|t| collect(core, t, &params, keys)),
        Data::Tapes(m) => m.tapes.iter().all(|t| collect(core, &t.ty, &[], keys)),
        Data::Step(m) => {
            collect_key(core, DataKey::MachineTapes(m.name.clone()), keys)
                && (m.states.is_empty()
                    || collect_key(core, DataKey::MachineState(m.name.clone()), keys))
                && m.emits.iter().all(|t| collect(core, t, &[], keys))
        }
    }
}

fn collect(
    core: &CoreProgram,
    ty: &TypeExpr,
    params: &[String],
    keys: &mut BTreeSet<DataKey>,
) -> bool {
    use TypeExpr as T;
    match ty {
        T::Unit
        | T::Bool
        | T::U8
        | T::U16
        | T::U32
        | T::U64
        | T::I64
        | T::U256
        | T::F32
        | T::F64
        | T::Int
        | T::Str
        | T::Bytes => true,
        T::Option(t) | T::List(t) | T::Set(t) | T::MachineStates(t, _) => {
            collect(core, t, params, keys)
        }
        T::Result(a, b) | T::Map(a, b) | T::Tuple(a, b, _) => {
            collect(core, a, params, keys) && collect(core, b, params, keys)
        }
        T::Trace(_) | T::Pool(_) | T::ConstNat(_) => false,
        T::Named(name, args) => {
            if args.is_empty() && params.contains(name) {
                return true;
            }
            if !args.iter().all(|a| collect(core, a, params, keys)) {
                return false;
            }
            let Some(key) = resolve_key(core, name) else {
                return false;
            };
            collect_key(core, key, keys)
        }
    }
}

/// `{ a: field(fields, 0, "a")?, ... }` with positions in name order.
fn field_inits<'a>(names: impl Iterator<Item = &'a str>) -> (String, usize) {
    let names: BTreeSet<&str> = names.collect();
    let inits = names
        .iter()
        .enumerate()
        .map(|(i, name)| format!("{}: field(fields, {i}, {name:?})?", bare_ident(name)))
        .collect::<Vec<_>>()
        .join(", ");
    (format!("{{ {inits} }}"), names.len())
}

fn emit_struct_body<'a>(out: &mut String, name: &str, names: impl Iterator<Item = &'a str>) {
    let (inits, count) = field_inits(names);
    let _ = writeln!(
        out,
        "let fields = named(value, \"struct\", {name:?})?;\nif fields.len() != {count} {{ return None; }}\nSome(Self {inits})"
    );
}

fn emit_decoder(out: &mut String, key: &DataKey, data: &Data<'_>) {
    let params = match data {
        Data::Struct { params, .. } | Data::Variants { params, .. } => params.as_slice(),
        Data::Tapes(_) | Data::Step(_) => &[],
    };
    let rust_name = match key {
        DataKey::User(name) => mangle_user_type(name),
        DataKey::MachineTapes(m) => format!("{m}Tapes"),
        DataKey::MachineState(m) => format!("{m}State"),
        DataKey::MachineStep(m) => format!("{m}Step"),
        DataKey::BuiltinSpan => "Span".to_owned(),
    };
    let (bounds, generics) = if params.is_empty() {
        (String::new(), String::new())
    } else {
        let bounds: Vec<_> = params
            .iter()
            .map(|p| format!("{p}: Decode + spec::KayoCanon"))
            .collect();
        (
            format!("<{}>", bounds.join(", ")),
            format!("<{}>", params.join(", ")),
        )
    };
    let _ = writeln!(
        out,
        "impl{bounds} Decode for spec::{rust_name}{generics} {{\nfn decode(value: &Arg) -> Option<Self> {{"
    );
    match data {
        Data::Struct { fields, .. } => {
            let wire_name = match key {
                DataKey::User(name) => name.as_str(),
                DataKey::BuiltinSpan => "Span",
                _ => unreachable!("struct decoder key"),
            };
            emit_struct_body(out, wire_name, fields.iter().map(|f| f.name.as_str()));
        }
        Data::Tapes(m) => {
            emit_struct_body(out, "Tapes", m.tapes.iter().map(|t| t.name.as_str()));
        }
        Data::Step(m) => {
            let _ = writeln!(
                out,
                "let [tapes, state, event] = named(value, \"step\", {:?})? else {{ return None }};\nSome(Self {{ tapes: Decode::decode(tapes)?, state: Decode::decode(state)?, event: Decode::decode(event)? }})",
                m.name
            );
        }
        Data::Variants {
            owner, variants, ..
        } => emit_variants(out, owner, variants),
    }
    out.push_str("}\n}\n");
}

fn emit_variants(out: &mut String, owner: &str, variants: &[VariantDecl]) {
    let _ = writeln!(
        out,
        "if let Some([Arg::Text(variant), fields @ ..]) = named(value, \"ctor_struct\", {owner:?}) {{\nreturn match (variant.as_str(), fields.len()) {{"
    );
    for v in variants {
        if let VariantKind::Struct(fs) = &v.kind {
            let (inits, count) = field_inits(fs.iter().map(|f| f.name.as_str()));
            let _ = writeln!(
                out,
                "({:?}, {count}) => Some(Self::{} {inits}),",
                v.name, v.name
            );
        }
    }
    let _ = writeln!(
        out,
        "_ => None,\n}};\n}}\nlet [Arg::Text(variant), args @ ..] = named(value, \"ctor\", {owner:?})? else {{ return None }};\nmatch (variant.as_str(), args) {{"
    );
    for v in variants {
        let count = match &v.kind {
            VariantKind::Unit => {
                let _ = writeln!(out, "({:?}, []) => Some(Self::{}),", v.name, v.name);
                continue;
            }
            VariantKind::Tuple(ts) => ts.len(),
            VariantKind::Struct(_) => continue,
        };
        let list = |f: fn(usize) -> String| (0..count).map(f).collect::<Vec<_>>().join(", ");
        let _ = writeln!(
            out,
            "({:?}, [{}]) => Some(Self::{}({})),",
            v.name,
            list(|i| format!("a{i}")),
            v.name,
            list(|i| format!("Decode::decode(a{i})?"))
        );
    }
    out.push_str("_ => None,\n}\n");
}

/// Value of the literal `expr` at type `ty`; `None` unless it is built only from literals,
/// constructors and the constructor operations of `Map`, `Set`, `Bytes`, `F32` and `F64`.
pub(super) fn literal(core: &CoreProgram, expr: &Expr, ty: &TypeExpr) -> Option<Val> {
    use TypeExpr as T;
    let boxed = |e: &Expr, t: &TypeExpr| literal(core, e, t).map(Box::new);
    match (expr, ty) {
        (Expr::Unit(_), T::Unit) => Some(Val::Unit),
        (Expr::Str(s, _), T::Str) => Some(Val::str(s.clone())),
        (Expr::Bool(b, _), T::Bool) => Some(Val::Bool(*b)),
        (Expr::Int(n, _), T::Int) => Some(Val::Z(KayoInt::from(*n))),
        (Expr::Int(n, _), T::U256) => Some(Val::U256(KayoU256::from_i128_mod(*n))),
        (Expr::Int(n, _), T::U8 | T::U16 | T::U32 | T::U64 | T::I64) => {
            let width = IntWidth::from_type(ty);
            Some(Val::Int(width, mask_width(width, *n)))
        }
        (Expr::BigInt(n, _), T::Int) => n.parse().ok().map(Val::Z),
        (Expr::BigInt(n, _), T::U256) => KayoU256::from_str_radix(n, 10).map(Val::U256),
        (Expr::Float(FloatWidth::F32, bits, _), T::F32) => {
            Some(Val::F32(KayoF32::from_bits(u32::try_from(*bits).ok()?)))
        }
        (Expr::Float(FloatWidth::F64, bits, _), T::F64) => {
            Some(Val::F64(KayoF64::from_bits(*bits)))
        }
        (Expr::Some(e, _), T::Option(t)) => boxed(e, t).map(Val::Some),
        (Expr::None(_), T::Option(_)) => Some(Val::None),
        (Expr::Ok(e, _), T::Result(t, _)) => boxed(e, t).map(Val::Ok),
        (Expr::Err(e, _), T::Result(_, t)) => boxed(e, t).map(Val::Err),
        (Expr::List(xs, _), T::List(t)) => xs
            .iter()
            .map(|x| literal(core, x, t))
            .collect::<Option<Vec<_>>>()
            .map(|xs| Val::List(xs.into())),
        (Expr::Tuple(x, y, _), T::Tuple(a, b, _)) => Some(Val::Tuple(boxed(x, a)?, boxed(y, b)?)),
        (
            Expr::StructLit {
                name,
                base: None,
                fields,
                ..
            },
            T::Named(expected, args),
        ) if name == expected => {
            let Data::Struct {
                params,
                fields: decls,
                ..
            } = data(core, name)?
            else {
                return None;
            };
            let values = literal_fields(core, fields, decls, &params, args)?;
            Some(Val::structure(name.clone(), values))
        }
        (
            Expr::CtorStruct {
                enum_name,
                owner,
                variant,
                fields,
                ..
            },
            T::Named(expected, args),
        ) if names_owner(expected, enum_name, *owner) => {
            let (params, kind) = variant_kind(core, expected, variant)?;
            let VariantKind::Struct(decls) = kind else {
                return None;
            };
            let values = literal_fields(core, fields, decls, &params, args)?;
            Some(Val::ctor_struct(enum_name.clone(), variant.clone(), values))
        }
        (
            Expr::QualCall {
                target:
                    QualTarget::Ctor {
                        enum_name,
                        owner,
                        variant,
                    },
                args,
                ..
            },
            T::Named(expected, ty_args),
        ) if names_owner(expected, enum_name, *owner) => {
            let kind = variant_kind(core, expected, variant)?;
            let values = literal_tuple(core, args.as_deref().unwrap_or_default(), kind, ty_args)?;
            Some(Val::ctor(enum_name.clone(), variant.clone(), values))
        }
        (
            Expr::QualCall {
                target: QualTarget::Builtin(op),
                args,
                ..
            },
            _,
        ) => literal_builtin(core, *op, args.as_deref().unwrap_or_default(), ty),
        _ => None,
    }
}

fn literal_tuple(
    core: &CoreProgram,
    args: &[Expr],
    (params, kind): (Vec<String>, &VariantKind),
    ty_args: &[TypeExpr],
) -> Option<Vec<Val>> {
    let types: &[TypeExpr] = match kind {
        VariantKind::Unit => &[],
        VariantKind::Tuple(ts) => ts,
        VariantKind::Struct(_) => return None,
    };
    if args.len() != types.len() {
        return None;
    }
    args.iter()
        .zip(types)
        .map(|(e, t)| literal(core, e, &member(t, &params, ty_args)?))
        .collect()
}

fn literal_builtin(core: &CoreProgram, op: BuiltinOp, args: &[Expr], ty: &TypeExpr) -> Option<Val> {
    use BuiltinOp as B;
    use TypeExpr as T;
    match (op, args, ty) {
        (B::MapEmpty, [], T::Map(..)) => Some(Val::Map(Arc::default())),
        (B::MapInsert, [map, k, v], T::Map(kt, vt)) => {
            let Val::Map(mut entries) = literal(core, map, ty)? else {
                return None;
            };
            Arc::make_mut(&mut entries).insert(literal(core, k, kt)?, literal(core, v, vt)?);
            Some(Val::Map(entries))
        }
        (B::SetEmpty, [], T::Set(_)) => Some(Val::set(BTreeSet::new())),
        (B::SetInsert, [set, x], T::Set(t)) => {
            let Val::Set(mut xs) = literal(core, set, ty)? else {
                return None;
            };
            Arc::make_mut(&mut xs).insert(literal(core, x, t)?);
            Some(Val::Set(xs))
        }
        (B::BytesEmpty, [], T::Bytes) => Some(Val::Bytes(Arc::default())),
        (B::BytesFromU8, [b], T::Bytes) => Some(Val::Bytes(Arc::new(vec![literal_u8(core, b)?]))),
        (B::BytesFromList, [Expr::List(xs, _)], T::Bytes) => xs
            .iter()
            .map(|x| literal_u8(core, x))
            .collect::<Option<Vec<_>>>()
            .map(|bytes| Val::Bytes(Arc::new(bytes))),
        (B::FloatFromBits(FloatWidth::F32), [bits], T::F32) => {
            let Val::Int(_, bits) = literal(core, bits, &T::U32)? else {
                return None;
            };
            Some(Val::F32(KayoF32::from_bits(u32::try_from(bits).ok()?)))
        }
        (B::FloatFromBits(FloatWidth::F64), [bits], T::F64) => {
            let Val::Int(_, bits) = literal(core, bits, &T::U64)? else {
                return None;
            };
            Some(Val::F64(KayoF64::from_bits(u64::try_from(bits).ok()?)))
        }
        _ => None,
    }
}

fn literal_u8(core: &CoreProgram, expr: &Expr) -> Option<u8> {
    match literal(core, expr, &TypeExpr::U8)? {
        Val::Int(_, n) => u8::try_from(n).ok(),
        _ => None,
    }
}

fn names_owner(expected: &str, declared: &str, owner: CtorOwner) -> bool {
    match owner {
        CtorOwner::Enum => expected == declared,
        CtorOwner::MachineState => expected.strip_suffix("State") == Some(declared),
    }
}

fn variant_kind<'a>(
    core: &'a CoreProgram,
    type_name: &str,
    variant: &str,
) -> Option<(Vec<String>, &'a VariantKind)> {
    let Data::Variants {
        params, variants, ..
    } = data(core, type_name)?
    else {
        return None;
    };
    let decl = variants.iter().find(|v| v.name == variant)?;
    Some((params, &decl.kind))
}

fn member(ty: &TypeExpr, params: &[String], args: &[TypeExpr]) -> Option<TypeExpr> {
    let mut ty = ty.clone();
    substitute(&mut ty, params, args).ok()?;
    Some(ty)
}

fn literal_fields(
    core: &CoreProgram,
    values: &[(String, Expr)],
    decls: &[FieldDecl],
    params: &[String],
    args: &[TypeExpr],
) -> Option<BTreeMap<String, Val>> {
    let out = values
        .iter()
        .map(|(name, e)| {
            let decl = decls.iter().find(|f| &f.name == name)?;
            let value = literal(core, e, &member(&decl.ty, params, args)?)?;
            Some((name.clone(), value))
        })
        .collect::<Option<BTreeMap<_, _>>>()?;
    (out.len() == decls.len()).then_some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn machine_step_decoders_do_not_collide_with_user_tapes_or_state_structs() {
        let src = "struct DoorTapes { x: Int }
             struct DoorState { y: Int }
             machine Door {
                 tapes { x: Str }
                 states { Closed, Open }
                 rule open: Closed -> Open { x: s => s ++ \"!\" }
             }
             fn f(t: DoorTapes, s: DoorState) -> Int { t.x + s.y }";
        let core = crate::lang::elaborate_spec(src).expect("valid spec");
        let mut dts = DataTypes::default();
        assert!(dts.add(&core, &TypeExpr::Named("DoorTapes".to_owned(), Vec::new())));
        assert!(dts.add(&core, &TypeExpr::Named("DoorState".to_owned(), Vec::new())));
        assert!(dts.add(&core, &TypeExpr::Named("Door__Step".to_owned(), Vec::new())));
        let mut emitted = String::new();
        dts.emit(&core, &mut emitted);
        assert!(emitted.contains("Decode for spec::KUser_DoorTapes"), "{emitted}");
        assert!(emitted.contains("Decode for spec::KUser_DoorState"), "{emitted}");
        assert!(emitted.contains("Decode for spec::DoorTapes"), "{emitted}");
        assert!(emitted.contains("Decode for spec::DoorState"), "{emitted}");
        assert!(emitted.contains("Decode for spec::DoorStep"), "{emitted}");
    }
}
