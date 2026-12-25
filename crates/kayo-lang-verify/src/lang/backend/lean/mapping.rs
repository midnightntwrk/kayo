use super::{TypeCtx, lean_ident, lean_type};
use crate::lang::core_eval::matches_byte;
use crate::lang::core_ir::{BitField, FieldPat, MappingDecl, Pat, TypeExpr};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
};

fn supports_roundtrip(types: &TypeCtx, m: &MappingDecl) -> bool {
    let n = &m.name;
    if !["decode", "encode"]
        .iter()
        .all(|op| types.pure.contains(&format!("{n}_{op}")))
    {
        return false;
    }
    let mut tags = BTreeSet::new();
    for arm in &m.arms {
        let tag = match &arm.rhs {
            Pat::Ctor { variant, .. } | Pat::CtorStruct { variant, .. } => variant.as_str(),
            Pat::Bool(true) => "true",
            Pat::Bool(false) => "false",
            Pat::Some(_) => "some",
            Pat::None => "none",
            Pat::Ok(_) => "ok",
            Pat::Err(_) => "err",
            Pat::Bind(_) | Pat::Tuple(..) | Pat::Struct { .. } if m.arms.len() == 1 => "",
            _ => return false,
        };
        if !tags.insert(tag) || matches!(arm.lhs, Pat::Wild) {
            return false;
        }
    }
    true
}

pub(super) fn emit(out: &mut String, types: &TypeCtx, m: &MappingDecl) {
    if !supports_roundtrip(types, m) {
        return;
    }
    let n = &m.name;
    let src = lean_type(types, &m.src_ty);
    let dst = lean_type(types, &m.dst_ty);
    let decode = format!("__kayo_fn_{n}_decode");
    let encode = format!("__kayo_fn_{n}_encode");
    let bits = m.arms.iter().any(|a| matches!(a.lhs, Pat::Bits(_)));
    if m.arms
        .iter()
        .all(|a| matches!(a.lhs, Pat::Int(_) | Pat::Str(_)))
    {
        let _ = writeln!(
            out,
            r"
theorem {n}_encode_decode_canonical (raw : {src}) (val : {dst}) (h : {decode} raw = some val) :
    {encode} val = raw := by
  unfold {decode} at h
  split at h <;> cases h <;> rfl
"
        );
    } else if m.src_ty == TypeExpr::U8 {
        let _ = writeln!(
            out,
            r"
theorem {n}_encode_decode_canonical (raw : UInt8) (val : {dst}) (h : {decode} raw = some val) :
    {encode} val = raw := by
  have allBytes : ∀ i : Fin 256,
      (match {decode} (UInt8.ofFin i) with
       | some v => {encode} v == UInt8.ofFin i
       | none => true) = true := by decide +kernel
  have ok := allBytes raw.toFin
  change (match {decode} raw with
    | some v => {encode} v == raw
    | none => true) = true at ok
  rw [h] at ok
  exact eq_of_beq ok
"
        );
    } else if !bits
        && matches!(
            m.src_ty,
            TypeExpr::Named(..)
                | TypeExpr::Bool
                | TypeExpr::Option(_)
                | TypeExpr::Result(..)
                | TypeExpr::Tuple(..)
        )
    {
        let _ = writeln!(
            out,
            r"
theorem {n}_encode_decode_canonical (raw : {src}) (val : {dst}) (h : {decode} raw = some val) :
    {encode} val = raw := by
  cases raw <;> cases h <;> rfl
"
        );
    }
    if bits {
        if m.src_ty == TypeExpr::U8 {
            bounded_roundtrip(out, m, &dst);
        }
        return;
    }
    if m.arms.iter().all(|a| {
        matches!((&a.lhs, &a.rhs),
        (Pat::Int(_), Pat::Ctor { args, .. }) if args.is_empty())
    }) {
        let _ = writeln!(
            out,
            r"
abbrev {n}_decode := {decode}
abbrev {n}_encode := {encode}

theorem {n}_roundtrip (x : {dst}) : {n}_decode ({n}_encode x) = some x := by
  cases x <;> rfl
"
        );
    }
    let _ = writeln!(
        out,
        r"
theorem {n}_decode_encode_roundtrip (val : {dst}) :
    {decode} ({encode} val) = some val := by
  cases val <;> rfl
"
    );
}

fn layout(pat: &Pat, field: &mut impl FnMut(&str) -> Option<String>) -> Option<String> {
    Some(match pat {
        Pat::Bind(name) => field(name)?,
        Pat::Bool(b) => b.to_string(),
        Pat::None => "Option.none".into(),
        Pat::Some(p) => format!("(Option.some {})", layout(p, field)?),
        Pat::Ok(p) => format!("(Except.ok {})", layout(p, field)?),
        Pat::Err(p) => format!("(Except.error {})", layout(p, field)?),
        Pat::Tuple(a, b) => format!("({}, {})", layout(a, field)?, layout(b, field)?),
        Pat::Ctor {
            enum_name,
            variant,
            args,
            ..
        } => {
            let mut app = format!("{enum_name}.{variant}");
            for arg in args {
                let _ = write!(app, " {}", layout(arg, field)?);
            }
            format!("({app})")
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            let mut args = Vec::with_capacity(fields.len());
            for f in fields {
                let (label, value) = match f {
                    FieldPat::Named(label, p) => (lean_ident(label), layout(p, field)?),
                    FieldPat::Shorthand(name) => (lean_ident(name), field(name)?),
                    FieldPat::Rest => return None,
                };
                args.push(format!("{label} := {value}"));
            }
            if let Pat::CtorStruct {
                enum_name, variant, ..
            } = pat
            {
                format!("({enum_name}.{variant} ({}))", args.join(") ("))
            } else {
                format!("{{ {} }}", args.join(", "))
            }
        }
        _ => return None,
    })
}

fn bound_pattern(
    pat: &Pat,
    widths: &mut BTreeMap<&str, u32>,
) -> Option<(String, String, Vec<u32>)> {
    let mut bounds = Vec::new();
    let pattern = layout(pat, &mut |name| {
        let i = bounds.len();
        bounds.push(1u32 << widths.remove(name)?);
        Some(format!("v{i}"))
    })?;
    let mut indices = 0..bounds.len();
    let value = layout(pat, &mut |_| {
        let i = indices.next()?;
        Some(format!("(UInt8.ofNat i{i}.val)"))
    })?;
    widths.is_empty().then_some((pattern, value, bounds))
}

fn bounded_roundtrip(out: &mut String, m: &MappingDecl, dst: &str) {
    let n = &m.name;
    let mut predicate = String::new();
    let mut proof = String::new();
    let mut claimed = BTreeSet::new();
    for arm in &m.arms {
        let mut reserved = Vec::new();
        for byte in u8::MIN..=u8::MAX {
            if matches_byte(&arm.lhs, byte) && !claimed.insert(byte) {
                reserved.push(byte);
            }
        }
        let mut widths = BTreeMap::new();
        if let Pat::Bits(fields) = &arm.lhs {
            for f in fields {
                if let BitField::Var { name, width } = f {
                    widths
                        .entry(name.name_hint.as_str())
                        .and_modify(|w: &mut u32| *w = (*w).min(*width))
                        .or_insert(*width);
                }
            }
        }
        let Some((pat, value, bounds)) = bound_pattern(&arm.rhs, &mut widths) else {
            return;
        };
        if bounds.is_empty() {
            if reserved.is_empty() {
                let _ = writeln!(predicate, "  | {pat} => True");
                let _ = writeln!(proof, "  | {pat} => rfl");
            } else {
                let _ = writeln!(predicate, "  | {pat} => False");
                let _ = writeln!(proof, "  | {pat} => exact False.elim fits");
            }
            continue;
        }
        let mut tests = Vec::new();
        let mut indices = String::new();
        let mut args = String::new();
        let mut h = "fits".to_owned();
        for (i, bound) in bounds.iter().enumerate() {
            tests.push(format!("v{i}.toNat < {bound}"));
            let _ = write!(indices, " (i{i} : Fin {bound})");
            let proj = if i + 1 == bounds.len() && reserved.is_empty() {
                ""
            } else {
                ".1"
            };
            let _ = write!(args, " ⟨v{i}.toNat, {h}{proj}⟩");
            h += ".2";
        }
        let (guard, finish) = if reserved.is_empty() {
            (String::new(), format!("simpa using check{args}"))
        } else {
            tests.push(format!("__kayo_fn_{n}_encode val ∉ {reserved:?}"));
            (
                format!("__kayo_fn_{n}_encode x ∉ {reserved:?} → "),
                format!(
                    "have valid := check{args}\n    simp only [UInt8.ofNat_toNat] at valid\n    exact valid {h}"
                ),
            )
        };
        let _ = writeln!(predicate, "  | {pat} => {}", tests.join(" ∧ "));
        let _ = writeln!(
            proof,
            r"  | {pat} =>
    have check : ∀{indices}, let x : {dst} := {value};
      {guard}__kayo_fn_{n}_decode (__kayo_fn_{n}_encode x) = some x := by decide +kernel
    {finish}"
        );
    }
    if matches!(m.dst_ty, TypeExpr::Named(..)) {
        let _ = writeln!(
            out,
            "namespace {n}\nderiving instance DecidableEq for {dst}\nend {n}\n"
        );
    }
    let _ = writeln!(
        out,
        r"def {n}_well_formed (val : {dst}) : Prop :=
  match val with
{predicate}
theorem {n}_decode_encode_roundtrip (val : {dst}) (fits : {n}_well_formed val) :
    __kayo_fn_{n}_decode (__kayo_fn_{n}_encode val) = some val := by
  match val with
{proof}"
    );
}
