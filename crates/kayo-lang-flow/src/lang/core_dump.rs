//! Canonical executable projection of the pure core. The wire grammar lives in
//! `semantics/kayo-lang-ir/spec/core_syntax.kayo`.
use super::core_ir::{
    BinaryMode, BitField, BuiltinOp as B, ConstNatExpr, CoreExpr as E, CoreGenericArg,
    CoreGenericParam, CorePat as P, CoreProgram, CoreTy as T, FieldDecl, FieldPat, IntWidth,
    MachineRef, TypeExpr as D, VariantKind,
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

fn nat(e: &ConstNatExpr) -> String {
    let mut out = format!("(nat {}", e.constant());
    for (name, coeff) in e.terms() {
        write!(out, " ({name} {coeff})").expect("write String");
    }
    out.push(')');
    out
}

fn generic_param(p: &CoreGenericParam) -> Dump {
    Ok(match p {
        CoreGenericParam::Type {
            name,
            abi_bound: None,
        } => name.clone(),
        CoreGenericParam::ConstNat { name, min: 0 } => format!("(const {name})"),
        CoreGenericParam::ConstNat { name, min } => format!("(const {name} >= {min})"),
        CoreGenericParam::Type {
            abi_bound: Some(_), ..
        }
        | CoreGenericParam::RefBound { .. } => return Err("bounded generic parameter"),
    })
}

fn generic_arg(a: &CoreGenericArg) -> Dump {
    match a {
        CoreGenericArg::Type(t) => ty(t),
        CoreGenericArg::Nat(e) => Ok(nat(e)),
    }
}

fn machine(kind: &str, m: &MachineRef) -> Dump {
    if m.states.is_some() {
        return Err("machine state set");
    }
    Ok(app(
        &format!("{kind} {}", m.name),
        &many(&m.args, generic_arg)?,
    ))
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
        T::Nat(e) => nat(e),
        T::MachineState(m) => machine("MachineState", m)?,
        T::Trace(m) => machine("Trace", m)?,
        T::Step(m) => machine("Step", m)?,
        T::Tapes(m) => machine("Tapes", m)?,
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
        D::MachineStates(m, _) => signature(m)?,
        D::Trace(_) | D::Pool(_) => return Err("machine signature"),
        D::ConstNat(e) => nat(e),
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

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive match over BuiltinOp variants for Core-IR dump"
)]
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
        | B::U256FromHex
        | B::SyntaxArenaRoot
        | B::SyntaxArenaNodeCount
        | B::SyntaxArenaNodeKind
        | B::SyntaxArenaNodeIsLeaf
        | B::SyntaxArenaNodeSpan
        | B::SyntaxArenaChildren
        | B::SyntaxArenaChildCount
        | B::SyntaxArenaChildAt
        | B::SyntaxArenaLeafText
        | B::SyntaxArenaSource => format!("{op:?}"),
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
        E::ConstParam { name, .. } => format!("const_param {name}"),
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
        E::Call {
            callee,
            generic_args,
            args,
            ..
        } => {
            let instance = if generic_args.is_empty() {
                String::new()
            } else {
                format!("[{}] ", many(generic_args, generic_arg)?)
            };
            format!("call {callee} {instance}{}", many(args, expr)?)
        }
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
            many(&s.generic_params, generic_param)?,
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
            many(&e.generic_params, generic_param)?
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
            many(&f.generic_params, generic_param)?,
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
    use super::{E, T, dump_pure_core, expr, generic_param, signature, ty};
    use crate::lang::core_ir::{
        CalleeTarget, ConstNatExpr, CoreGenericArg, CoreGenericParam, IntWidth, MachineRef,
        TypeExpr,
    };
    use crate::lang::elaborate_spec;
    use std::collections::{BTreeMap, BTreeSet};

    fn linear(constant: i64, terms: &[(&str, i64)]) -> ConstNatExpr {
        let terms: BTreeMap<_, _> = terms.iter().map(|(n, k)| ((*n).to_owned(), *k)).collect();
        ConstNatExpr::from_parts(constant, terms)
    }

    #[test]
    fn span_free() {
        let dump = |s| dump_pure_core(&elaborate_spec(s).expect("pure program")).expect("dump");
        assert_eq!(
            dump("test t { let x = 1; x + 2 }"),
            dump("// moved\ntest t {\n let x=1; // comment\n x+2\n}")
        );
    }

    #[test]
    fn const_parameters_appear_only_in_open_dumps() {
        let core = elaborate_spec(
            "fn width<const N: Nat>() -> Int { N }\nfn unused<const N: Nat>() -> Int { N }\n\
             test t { width::<8>() }",
        )
        .expect("const program");
        let open = dump_pure_core(&core).expect("open dump");
        assert!(open.contains("const_param N"), "{open}");
        let closed = dump_pure_core(core.executable().expect("closes")).expect("closed dump");
        assert!(closed.contains("width__8"), "{closed}");
        assert!(!closed.contains("const_param") && !closed.contains("unused"), "{closed}");
    }

    #[test]
    fn generic_params_show_kind_and_minimum() {
        let nat = |min| CoreGenericParam::ConstNat {
            name: "N".into(),
            min,
        };
        assert_eq!(
            generic_param(&CoreGenericParam::unbounded("T".into())).as_deref(),
            Ok("T")
        );
        assert_eq!(generic_param(&nat(0)).as_deref(), Ok("(const N)"));
        assert_eq!(generic_param(&nat(3)).as_deref(), Ok("(const N >= 3)"));
        assert!(
            generic_param(&CoreGenericParam::Type {
                name: "S".into(),
                abi_bound: Some(TypeExpr::Named("A".into(), Vec::new())),
            })
            .is_err()
        );
    }

    #[test]
    fn nat_indices_are_linear_forms() {
        let index = linear(-1, &[("N", 1), ("M", 2)]);
        assert_eq!(
            ty(&T::Struct("Word".into(), vec![T::Nat(index.clone())])).as_deref(),
            Ok("[Struct Word (nat -1 (M 2) (N 1))]")
        );
        assert_eq!(
            signature(&TypeExpr::Named(
                "Word".into(),
                vec![TypeExpr::ConstNat(index)]
            ))
            .as_deref(),
            Ok("[Named Word (nat -1 (M 2) (N 1))]")
        );
        assert_eq!(ty(&T::Nat(linear(8, &[]))).as_deref(), Ok("(nat 8)"));
    }

    #[test]
    fn machine_types_show_arguments() {
        let mut m = MachineRef::plain("M".into());
        assert_eq!(ty(&T::Trace(m.clone())).as_deref(), Ok("[Trace M]"));
        m.args = vec![
            CoreGenericArg::Type(T::Bool),
            CoreGenericArg::Nat(linear(2, &[])),
        ];
        assert_eq!(
            ty(&T::MachineState(m.clone())).as_deref(),
            Ok("[MachineState M Bool (nat 2)]")
        );
        m.states = Some(BTreeSet::from(["Ready".to_owned()]));
        assert!(ty(&T::Step(m)).is_err());
    }

    #[test]
    fn calls_show_generic_arguments_when_present() {
        let call = |generic_args, args| E::Call {
            builtin: None,
            target: CalleeTarget::Fn("f".into()),
            callee: "f".into(),
            generic_args,
            args,
            result_ty: T::Bool,
        };
        let one = || E::Int(1, T::Int(IntWidth::Int));
        assert_eq!(
            expr(&call(vec![], vec![one()])).as_deref(),
            Ok("(Bool call f (Int num 1))")
        );
        let args = vec![
            CoreGenericArg::Type(T::Int(IntWidth::U8)),
            CoreGenericArg::Nat(linear(0, &[("N", 1)])),
        ];
        assert_eq!(
            expr(&call(args.clone(), vec![one()])).as_deref(),
            Ok("(Bool call f [U8 (nat 0 (N 1))] (Int num 1))")
        );
        assert_eq!(
            expr(&call(args, vec![])).as_deref(),
            Ok("(Bool call f [U8 (nat 0 (N 1))])")
        );
    }
}
