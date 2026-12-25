use super::{AuditSettings, BTreeMap, CodecPolicyRequirement as Policy, CoreProgram, SpecProperty};
use crate::lang::{
    core_eval::{EvalOutcome, TypeGen, Val, eval_fn_with_coverage, grammar_codec_laws},
    core_ir::{BitField, IntWidth, MappingDecl, Pat},
};

pub(super) fn inspect(
    rows: &mut Vec<SpecProperty>,
    id: &str,
    core: &CoreProgram,
    s: &AuditSettings,
    sources: &[(String, String)],
) {
    let policy = |name: &str| {
        *s.codec_policy_overrides
            .get(name)
            .unwrap_or(&s.codec_policy)
    };
    let mappings = core
        .mappings
        .iter()
        .filter(|m| policy(&m.name) == Policy::Any)
        .count();
    let grammars = core
        .grammars
        .iter()
        .filter(|g| policy(&g.name) == Policy::Any)
        .count();
    let empty = core.mappings.is_empty() && core.grammars.is_empty();
    if empty || mappings + grammars > 0 {
        rows.push(SpecProperty::measured(
            "codec_policy",
            if empty { s.codec_policy } else { Policy::Any },
            id,
            empty && s.codec_policy != Policy::Any,
            format!("{mappings} mappings, {grammars} grammar(s)"),
        ));
    }
    let generator = TypeGen::new(core);
    for mapping in &core.mappings {
        let p = policy(&mapping.name);
        if p != Policy::Any {
            let failures = check(core, &generator, mapping, p).err().into_iter().collect();
            let mut row = SpecProperty::new(
                "codec_policy",
                p,
                &format!("{id}::{}", mapping.name),
                failures,
            );
            if row.holds {
                row.evidence.push("mapping roundtrip checked".into());
            }
            rows.push(row);
        }
    }
    for (gi, g) in core.grammars.iter().enumerate() {
        let p = policy(&g.name);
        if p == Policy::Any {
            continue;
        }
        // When a spec declares multiple grammars, feed the spec's source corpus only to the
        // primary grammar (`gi == 0`); secondary grammars still run full synthetic L1-L4 codec laws.
        let grammar_sources: &[(String, String)] = if gi == 0 { sources } else { &[] };
        let rep = grammar_codec_laws(core, g, p == Policy::Bijective, grammar_sources);
        let mut failures = rep.failures;
        if gi == 0
            && sources.is_empty()
            && !matches!(
                g.source_kind,
                crate::lang::core_ir::GrammarSourceKind::Bytes
            )
        {
            failures.push("no positive source cases for grammar roundtrip".into());
        } else if rep.positive_probes == 0 {
            failures.push("no positive corpus or synthesized probes for grammar codec check".into());
        }
        let mut row = SpecProperty::new("codec_policy", p, &format!("{id}::{}", g.name), failures);
        let synth_pos = rep.positive_probes.saturating_sub(rep.corpus_checked);
        row.evidence.push(format!(
            "{} L1-L4 codec laws verified on {} positive source file(s) (+{} synthetic positive, {} negative probes)",
            rep.tier, rep.corpus_checked, synth_pos, rep.negative_probes
        ));
        rows.push(row);
    }
}

fn check(
    core: &CoreProgram,
    generator: &TypeGen<'_>,
    m: &MappingDecl,
    p: Policy,
) -> Result<(), String> {
    if m.src_ty == m.dst_ty
        && matches!(m.arms.as_slice(),[a] if matches!((&a.lhs,&a.rhs),(Pat::Bind(x),Pat::Bind(y)) if x.name_hint==y.name_hint))
    {
        return Ok(());
    }
    let call = |suffix: &str, x: Val| match eval_fn_with_coverage(
        core,
        &format!("{}_{suffix}", m.name),
        vec![x],
        &BTreeMap::new(),
    )
    .0
    {
        EvalOutcome::Finished(v) => Ok(v),
        EvalOutcome::Refused(e) => Err(format!("{suffix} refused ({e})")),
        EvalOutcome::Incomplete { reason } => Err(format!("{suffix} incomplete ({reason})")),
        EvalOutcome::SoundnessFault { reason } => {
            Err(format!("{suffix} has a soundness fault ({reason})"))
        }
    };
    let values = generator
        .exhaustive(&m.dst_ty)
        .ok_or("roundtrip unproved for destination domain")?;
    for x in values {
        let raw = call("encode", x.clone())?;
        let actual = call("decode", raw.clone())?;
        if actual != Val::Some(Box::new(x.clone())) {
            return Err(format!(
                "roundtrip witness {x:?} encodes to {raw:?} and decodes to {actual:?}"
            ));
        }
    }
    if p == Policy::Bijective {
        let raws = generator
            .exhaustive(&m.src_ty)
            .or_else(|| literal_domain(m))
            .ok_or("canonicality unproved for raw domain")?;
        for raw in raws {
            if let Val::Some(x) = call("decode", raw.clone())? {
                let canonical = call("encode", (*x).clone())?;
                if canonical != raw {
                    return Err(format!(
                        "malleable witness {raw:?} and {canonical:?} decode to {x:?}"
                    ));
                }
            }
        }
    }
    Ok(())
}

fn literal_domain(m: &MappingDecl) -> Option<Vec<Val>> {
    let width = IntWidth::from_type(&m.src_ty);
    let mut raws = vec![];
    for arm in &m.arms {
        match &arm.lhs {
            Pat::Str(s) => raws.push(Val::str(s.clone())),
            Pat::Int(n) if width == IntWidth::Int => raws.push(Val::Z((*n).into())),
            Pat::Int(n) if width == IntWidth::U256 => {
                raws.push(Val::U256(crate::lang::u256::KayoU256::from_i128(*n)?));
            }
            Pat::Int(n) => raws.push(Val::Int(width, *n)),
            Pat::Bits(fs)
                if matches!(
                    width,
                    IntWidth::U8 | IntWidth::U16 | IntWidth::U32 | IntWidth::U64
                ) =>
            {
                let mut prefixes = vec![0i128];
                for f in fs {
                    match f {
                        BitField::Lit { value, width: w } => {
                            for raw in &mut prefixes {
                                *raw = raw.checked_shl(*w)? | value;
                            }
                        }
                        BitField::Var { width: w, .. } => {
                            let count = 1usize.checked_shl(*w)?;
                            if prefixes.len().checked_mul(count)? > ENUM_LIMIT {
                                return None;
                            }
                            prefixes = prefixes
                                .into_iter()
                                .flat_map(|raw| {
                                    (0..(1i128 << w)).map(move |bits| (raw << w) | bits)
                                })
                                .collect();
                        }
                    }
                }
                raws.extend(prefixes.into_iter().map(|n| Val::Int(width, n)));
            }
            _ => return None,
        }
    }
    Some(raws)
}

const ENUM_LIMIT: usize = 1 << 16;

#[cfg(test)]
mod tests {
    use super::*;

    fn check_first(src: &str, p: Policy) -> Result<(), String> {
        let core = crate::lang::elaborate_spec(src).expect("elaborate");
        check(&core, &TypeGen::new(&core), &core.mappings[0], p)
    }

    #[test]
    fn mapping_domains_are_enumerated_by_the_shared_generator() {
        let src = "
enum Op { Nop, Set(Bool) }
mapping op : U8 <-> Op { 0 <-> Op::Nop, 1 <-> Op::Set(false), 2 <-> Op::Set(true), }
";
        assert_eq!(check_first(src, Policy::Bijective), Ok(()));
    }

    #[test]
    fn malleable_mapping_is_only_a_roundtrip() {
        let src = "
enum Op { Nop, Set(Bool) }
mapping op : U8 <-> Op {
    0 <-> Op::Nop, 1 <-> Op::Set(false), 2 <-> Op::Set(true), 3 <-> Op::Nop,
}
";
        assert_eq!(check_first(src, Policy::Roundtrip), Ok(()));
        let err = check_first(src, Policy::Bijective).expect_err("3 re-encodes to 0");
        assert!(err.starts_with("malleable witness"), "{err}");
    }

    #[test]
    fn sampled_only_domains_stay_unproved() {
        let src = "
enum Word { Raw(U32), Zero }
mapping word : U32 <-> Word { 0 <-> Word::Zero, x <-> Word::Raw(x), }
";
        let err = check_first(src, Policy::Roundtrip).expect_err("U32 is not enumerable");
        assert_eq!(err, "roundtrip unproved for destination domain");
    }
}
