//! Canonical executable projection of the pure core. The wire grammar lives in
//! `semantics/kayo-lang-ir/spec/core_syntax.kayo`.
use super::core_ir::{
    BinaryMode, BitField, BuiltinOp as B, CoreExpr as E, CorePat as P, CoreProgram, CoreTy as T,
    FieldDecl, FieldPat, IntWidth, TypeExpr as D, VariantKind,
};
use super::flow::escape_kayo_str_lit as string;
use std::fmt::Write as _;

type Dump = Result<String, &'static str>;

fn many<A>(xs: &[A], emit: impl Fn(&A) -> Dump) -> Dump {
    xs.iter()
        .map(emit)
        .collect::<Result<Vec<_>, _>>()
        .map(|s| s.join(" "))
}

fn app(name: &str, args: &str) -> String {
    if args.is_empty() {
        format!("[{name}]")
    } else {
        format!("[{name} {args}]")
    }
}

fn ty(t: &T) -> Dump {
    Ok(match t {
        T::Int(w) => format!("{w:?}"),
        T::Float(w) => format!("{w:?}"),
        T::Unit | T::Str | T::Bytes | T::Bool => format!("{t:?}"),
        T::Pair(a, b) => format!("[Pair {} {}]", ty(a)?, ty(b)?),
        T::Map(a, b) => format!("[Map {} {}]", ty(a)?, ty(b)?),
        T::Result(a, b) => format!("[Result {} {}]", ty(a)?, ty(b)?),
        T::List(a) => app("List", &ty(a)?),
        T::Option(a) => app("Option", &ty(a)?),
        T::Set(a) => app("Set", &ty(a)?),
        T::Struct(n, ts) => app(&format!("Struct {n}"), &many(ts, ty)?),
        T::Enum(n, ts) => app(&format!("Enum {n}"), &many(ts, ty)?),
        T::TypeParam(n) => app("Param", n),
        T::Nat(e) => app("Param", &e.to_string()),
        T::MachineState(_) | T::Trace(_) | T::Step(_) | T::Tapes(_) => return Err("machine type"),
    })
}

fn signature(t: &D) -> Dump {
    Ok(match t {
        D::Tuple(a, b, _) => format!("[Pair {} {}]", signature(a)?, signature(b)?),
        D::Map(a, b) => format!("[Map {} {}]", signature(a)?, signature(b)?),
        D::Result(a, b) => format!("[Result {} {}]", signature(a)?, signature(b)?),
        D::List(a) => app("List", &signature(a)?),
        D::Option(a) => app("Option", &signature(a)?),
        D::Set(a) => app("Set", &signature(a)?),
        D::Named(n, ts) => app(&format!("Named {n}"), &many(ts, signature)?),
        D::Trace(_) | D::Pool(_) => return Err("machine signature"),
        D::ConstNat(e) => {
            let mut parts = vec![e.constant().to_string()];
            parts.extend(e.terms().iter().map(|(v, c)| format!("({v} {c})")));
            app("ConstNat", &parts.join(" "))
        }
        D::Unit | D::Bool | D::Str | D::Bytes | D::F32 | D::F64 => format!("{t:?}"),
        D::Int | D::I64 | D::U8 | D::U16 | D::U32 | D::U64 | D::U256 => {
            format!("{:?}", IntWidth::from_type(t))
        }
    })
}

fn field_pat(f: &FieldPat) -> Dump {
    Ok(match f {
        FieldPat::Named(n, p) => format!("({n} {})", pat(p)?),
        FieldPat::Shorthand(v) => format!("({} (bind {}))", v.name_hint, v.id),
        FieldPat::Rest => "..".into(),
    })
}

fn pat(p: &P) -> Dump {
    let body = match p {
        P::Wild => "wild".into(),
        P::Int(n) => format!("num {n}"),
        P::BigZ(n) => format!("num {n}"),
        P::U256(n) => format!("num {}", n.to_dec_string()),
        P::Float(w, bits) => format!("float {w:?} {bits}"),
        P::Bool(b) => b.to_string(),
        P::Str(s) => format!("str {}", string(s)),
        P::Bind(v) => format!("bind {}", v.id),
        P::EqVar(v) => format!("eqvar {}", v.id),
        P::At(v, x) => format!("at {} {}", v.id, pat(x)?),
        P::Or(a, b) => format!("or {} {}", pat(a)?, pat(b)?),
        P::Some(x) => format!("some {}", pat(x)?),
        P::None => "none".into(),
        P::Ok(x) => format!("ok {}", pat(x)?),
        P::Err(x) => format!("err {}", pat(x)?),
        P::Tuple(a, b) => format!("pair {} {}", pat(a)?, pat(b)?),
        P::Ctor {
            enum_name,
            variant,
            args,
            ..
        } => format!("ctor {enum_name} {variant} {}", many(args, pat)?),
        P::CtorStruct {
            enum_name,
            variant,
            fields,
            ..
        } => format!("variant {enum_name} {variant} {}", many(fields, field_pat)?),
        P::Struct { name, fields } => format!(
            "record {} {}",
            name.as_deref().unwrap_or("_"),
            many(fields, field_pat)?
        ),
        P::ListEmpty => "nil".into(),
        P::ListSingle(x) => format!("single {}", pat(x)?),
        P::ListCons { head, tail } => format!("cons {} {}", pat(head)?, pat(tail)?),
        P::Bits(parts) => format!(
            "bits {}",
            many(parts, |part| Ok(match part {
                BitField::Lit { value, width } => format!("lit {value} {width}"),
                BitField::Var { name, width } => format!("take {} {width}", name.id),
            }))?
        ),
    };
    Ok(format!("({})", body.trim_end()))
}

fn builtin(op: B) -> Dump {
    Ok(match op {
        B::SpanOf => return Err("syntax tree span"),
        B::IntCast(a, b) => format!("IntCast {a:?} {b:?}"),
        B::IntWrappingAdd(w) => format!("IntWrappingAdd {w:?}"),
        B::IntWrappingSub(w) => format!("IntWrappingSub {w:?}"),
        B::IntWrappingMul(w) => format!("IntWrappingMul {w:?}"),
        B::IntCheckedAdd(w) => format!("IntCheckedAdd {w:?}"),
        B::IntCheckedSub(w) => format!("IntCheckedSub {w:?}"),
        B::IntCheckedMul(w) => format!("IntCheckedMul {w:?}"),
        B::IntCheckedDiv(w) => format!("IntCheckedDiv {w:?}"),
        B::IntCheckedRem(w) => format!("IntCheckedRem {w:?}"),
        B::IntTruncDiv(w) => format!("IntTruncDiv {w:?}"),
        B::IntTruncRem(w) => format!("IntTruncRem {w:?}"),
        B::IntSaturatingAdd(w) => format!("IntSaturatingAdd {w:?}"),
        B::IntSaturatingSub(w) => format!("IntSaturatingSub {w:?}"),
        B::IntSaturatingMul(w) => format!("IntSaturatingMul {w:?}"),
        B::IntToStr(w) => format!("IntToStr {w:?}"),
        B::FloatFromBits(w) => format!("FloatFromBits {w:?}"),
        B::FloatToBits(w) => format!("FloatToBits {w:?}"),
        B::FloatIsNaN(w) => format!("FloatIsNaN {w:?}"),
        B::FloatIsInfinite(w) => format!("FloatIsInfinite {w:?}"),
        B::FloatNeg(w) => format!("FloatNeg {w:?}"),
        B::FloatAbs(w) => format!("FloatAbs {w:?}"),
        B::FloatAdd(w) => format!("FloatAdd {w:?}"),
        B::FloatSub(w) => format!("FloatSub {w:?}"),
        B::FloatMul(w) => format!("FloatMul {w:?}"),
        B::FloatDiv(w) => format!("FloatDiv {w:?}"),
        B::FloatRem(w) => format!("FloatRem {w:?}"),
        B::FloatSqrt(w) => format!("FloatSqrt {w:?}"),
        B::FloatIeeeEq(w) => format!("FloatIeeeEq {w:?}"),
        B::FloatIeeeLt(w) => format!("FloatIeeeLt {w:?}"),
        B::FloatIeeeLe(w) => format!("FloatIeeeLe {w:?}"),
        B::FloatIeeeGt(w) => format!("FloatIeeeGt {w:?}"),
        B::FloatIeeeGe(w) => format!("FloatIeeeGe {w:?}"),
        B::FloatCast(a, b) => format!("FloatCast {a:?} {b:?}"),
        B::IntClz(w) => format!("IntClz {w:?}"),
        B::IntCtz(w) => format!("IntCtz {w:?}"),
        B::IntPopcnt(w) => format!("IntPopcnt {w:?}"),
        B::IntRotl(w) => format!("IntRotl {w:?}"),
        B::IntRotr(w) => format!("IntRotr {w:?}"),
        B::IntLtS(w) => format!("IntLtS {w:?}"),
        B::IntLeS(w) => format!("IntLeS {w:?}"),
        B::IntGtS(w) => format!("IntGtS {w:?}"),
        B::IntGeS(w) => format!("IntGeS {w:?}"),
        B::IntDivS(w) => format!("IntDivS {w:?}"),
        B::IntRemS(w) => format!("IntRemS {w:?}"),
        B::IntCheckedDivS(w) => format!("IntCheckedDivS {w:?}"),
        B::IntCheckedRemS(w) => format!("IntCheckedRemS {w:?}"),
        B::IntShrSMasked(w) => format!("IntShrSMasked {w:?}"),
        B::IntShrSSat(w) => format!("IntShrSSat {w:?}"),
        B::IntSext(w) => format!("IntSext {w:?}"),
        B::MapEmpty
        | B::MapInsert
        | B::MapGet
        | B::MapGetOr
        | B::MapContains
        | B::MapRemove
        | B::MapEntries
        | B::SetEmpty
        | B::SetInsert
        | B::SetContains
        | B::ListLen
        | B::ListPush
        | B::ListGet
        | B::ListGetOr
        | B::ListSet
        | B::ListTake
        | B::ListDrop
        | B::ListReverse
        | B::ListConcat
        | B::StrLen
        | B::StrConcat
        | B::StrStartsWith
        | B::StrEndsWith
        | B::StrStripPrefix
        | B::StrStripSuffix
        | B::StrSlice
        | B::StrByteAt
        | B::StrUnescapeLit
        | B::BytesEmpty
        | B::BytesFromU8
        | B::BytesFromList
        | B::BytesZeros
        | B::BytesLen
        | B::BytesGet
        | B::BytesGetOr
        | B::BytesSlice
        | B::BytesConcat
        | B::BytesToU256Be
        | B::BytesFromU256Be
        | B::U256ToHex
        | B::U256FromHex => format!("{op:?}"),
    })
}

fn opt(e: Option<&E>) -> Dump {
    e.map_or_else(|| Ok("_".into()), expr)
}

fn field((n, e): &(String, E)) -> Dump {
    Ok(format!("({n} {})", expr(e)?))
}

#[expect(clippy::too_many_lines, reason = "exhaustive expression wire tags")]
fn expr(e: &E) -> Dump {
    let body = match e {
        E::Unconstrained(_) => "unconstrained".into(),
        E::Unit(_) => "unit".into(),
        E::Int(n, _) => format!("num {n}"),
        E::BigInt(n, _) => format!("num {n}"),
        E::Float(w, bits, _) => format!("float {w:?} {bits}"),
        E::Bool(b, _) => b.to_string(),
        E::Str(s, _) => format!("str {}", string(s)),
        E::Const(n, _) => format!("const {n}"),
        E::Var(v, _) => format!("var {}", v.id),
        E::Coerce { value, src, .. } => format!("coerce {src:?} {}", expr(value)?),
        E::Tuple(a, b, _) => format!("pair {} {}", expr(a)?, expr(b)?),
        E::Some(x, _) => format!("some {}", expr(x)?),
        E::None(_) => "none".into(),
        E::Ok(x, _) => format!("ok {}", expr(x)?),
        E::Err(x, _) => format!("err {}", expr(x)?),
        E::List(es, _) => format!("list {}", many(es, expr)?),
        E::ListCons { head, tail, .. } => format!("cons {} {}", expr(head)?, expr(tail)?),
        E::ListFold {
            list,
            init,
            acc_var,
            elem_var,
            body,
            ..
        } => format!(
            "fold {} {} {} {} {}",
            expr(list)?,
            expr(init)?,
            acc_var.id,
            elem_var.id,
            expr(body)?
        ),
        E::Quantifier {
            universal,
            var,
            list_id,
            pred,
            ..
        } => format!(
            "quant {universal} {} {} {}",
            var.id,
            list_id.id,
            expr(pred)?
        ),
        E::QualCall {
            builtin: Some(op),
            args: Some(args),
            ..
        }
        | E::Call {
            builtin: Some(op),
            args,
            ..
        } => format!("builtin {} {}", builtin(*op)?, many(args, expr)?),
        E::QualCall {
            ns,
            op,
            owner: Some(_),
            args,
            ..
        } => format!(
            "ctor {ns} {op} {}",
            many(args.as_deref().unwrap_or_default(), expr)?
        ),
        E::Call { callee, args, .. } => format!("call {callee} {}", many(args, expr)?),
        E::CtorStruct {
            enum_name,
            variant,
            fields,
            ..
        } => format!("variant {enum_name} {variant} {}", many(fields, field)?),
        E::StructLit {
            name, base, fields, ..
        } => format!(
            "record {name} {} {}",
            opt(base.as_deref())?,
            many(fields, field)?
        ),
        E::Field { base, field, .. } => format!("field {} {}", string(field), expr(base)?),
        E::Try(x, k, _) => format!("try {k:?} {}", expr(x)?),
        E::Assert { cond, rest, .. } => format!("assert {} {}", expr(cond)?, opt(rest.as_deref())?),
        E::Let {
            pat: p,
            ty,
            value,
            body,
            ..
        } => format!(
            "let {} {} {} {}",
            pat(p)?,
            ty.as_deref()
                .map_or_else(|| Ok("Unknown".into()), signature)?,
            expr(value)?,
            expr(body)?
        ),
        E::If {
            cond,
            then_br,
            else_br,
            ..
        } => format!("if {} {} {}", expr(cond)?, expr(then_br)?, expr(else_br)?),
        E::Match {
            scrutinee, arms, ..
        } => format!(
            "match {} {}",
            expr(scrutinee)?,
            many(arms, |(p, b)| Ok(format!("{} {}", pat(p)?, expr(b)?)))?
        ),
        E::Unary { op, expr: x, .. } => format!("unary {op:?} {}", expr(x)?),
        E::Binary {
            op, mode, lhs, rhs, ..
        } => {
            let mode = match mode {
                BinaryMode::Numeric(w) => format!("{w:?}"),
                BinaryMode::Float(w) => format!("{w:?}"),
                _ => format!("{mode:?}"),
            };
            format!("binary {op:?} {mode} {} {}", expr(lhs)?, expr(rhs)?)
        }
        E::IsPat {
            expr: x, pat: p, ..
        } => format!("is {} {}", expr(x)?, pat(p)?),
        E::MachineInit { .. }
        | E::MachineRun { .. }
        | E::MethodCall { .. }
        | E::TemporalMatch { .. }
        | E::QualCall { .. } => return Err("non-pure expression"),
    };
    Ok(format!("({} {})", ty(e.ty())?, body.trim_end()))
}

fn fields(fs: &[FieldDecl]) -> Dump {
    many(fs, |f| Ok(format!("({} {})", f.name, signature(&f.ty)?)))
}

/// Serialize typed pure declarations and test bodies in source order, erasing
/// module metadata, source locations, binder hints and surface call spellings.
///
/// # Errors
/// Returns the unsupported construct if the program is outside the pure fragment.
pub fn dump_pure_core(core: &CoreProgram) -> Result<String, &'static str> {
    if !core.machines.is_empty()
        || !core.grammars.is_empty()
        || !core.hooks.is_empty()
        || !core.mappings.is_empty()
        || !core.queries.is_empty()
        || !core.laws.is_empty()
        || !core.tape_groups.is_empty()
    {
        return Err("expected pure data, constants, functions and tests");
    }
    let mut out = String::from("core1\n");
    for s in &core.structs {
        writeln!(
            out,
            "struct {} [{}] [{}]",
            s.name,
            s.generic_param_names().join(" "),
            fields(&s.fields)?
        )
        .expect("write String");
    }
    for e in &core.enums {
        let variants = many(&e.variants, |v| {
            let payload = match &v.kind {
                VariantKind::Unit => "unit".into(),
                VariantKind::Tuple(ts) => format!("tuple {}", many(ts, signature)?),
                VariantKind::Struct(fs) => format!("record {}", fields(fs)?),
            };
            Ok(format!("({} {})", v.name, payload.trim_end()))
        })?;
        writeln!(
            out,
            "enum {} [{}] [{variants}]",
            e.name,
            e.generic_param_names().join(" ")
        )
        .expect("write String");
    }
    for c in &core.consts {
        writeln!(
            out,
            "const {} {} {}",
            c.name,
            signature(&c.ty)?,
            expr(&c.value)?
        )
        .expect("write String");
    }
    for f in &core.fns {
        let params = many(&f.params, |p| {
            Ok(format!("({} {})", p.id, signature(&p.ty)?))
        })?;
        writeln!(
            out,
            "fn {} {} [{}] [{params}] {} {} {} {}",
            f.name,
            f.is_partial,
            f.generic_param_names().join(" "),
            signature(&f.ret_ty)?,
            opt(f.requires.as_ref())?,
            opt(f.decreases.as_ref())?,
            expr(&f.body)?
        )
        .expect("write String");
    }
    for t in &core.tests {
        if !t.hook_binds.is_empty() {
            return Err("test hook bindings");
        }
        writeln!(out, "test {} {}", t.name, expr(&t.body)?).expect("write String");
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::dump_pure_core;
    use crate::lang::elaborate_spec;

    #[test]
    fn span_free() {
        let dump = |s| dump_pure_core(&elaborate_spec(s).expect("pure program")).expect("dump");
        assert_eq!(
            dump("test t { let x = 1; x + 2 }"),
            dump("// moved\ntest t {\n let x=1; // comment\n x+2\n}")
        );
    }
}
