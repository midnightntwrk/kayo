#![forbid(unsafe_code)]
//! Host-tool formatter projections (`[[projection]] kind = "fmt"`), 2D formatter/grammar
//! completeness accounting, stratified `Fmt2dCacheEntry` CAS caching, and LALR(1) BFS conflict
//! skeleton synthesis for both `kayo-lang` and arbitrary user-defined `grammar` DSLs.

use std::collections::BTreeSet;
use std::path::Path;

use super::{
    CaseAuditEntry, FlowAuditMetadata, FmtCompletenessSummary, LegCell,
};
use crate::lang::cache::{ArtifactCache, ToolchainId};
use crate::lang::compare::{CanonicalOutcome, LegVerdict};
use crate::lang::core_ir::{CoreGrammar, CoreProgram};
use crate::lang::depset::{Fmt2dCacheEntry, FmtCacheFingerprint};
use crate::lang::flow::{KayoFlowManifest, resolve_spec_root_dir};
use crate::lang::fmt::{FmtDirectiveKind, FmtTriviaShape, GenericFmtCoverage, LintRule};

/// Accumulator shared by both cached (`Fmt2dCacheEntry`) and uncached formatting passes.
#[derive(Default)]
struct Fmt2dAccumulator {
    prods_hit_any: BTreeSet<String>,
    prods_hit_dirty: BTreeSet<String>,
    dirs_hit: BTreeSet<String>,
    term_pairs_hit: BTreeSet<(u16, u16)>,
    trivia_shapes_hit: BTreeSet<FmtTriviaShape>,
    directive_trivia_hits: BTreeSet<(FmtDirectiveKind, FmtTriviaShape)>,
    lr_conflicts_hit: BTreeSet<String>,
    merge_hazards_hit: BTreeSet<String>,
    lint_pos_rules: BTreeSet<String>,
    lint_neg_exemptions: BTreeSet<String>,
    dirty_transform_cases: usize,
}

fn parse_trivia_shape(name: &str) -> Option<FmtTriviaShape> {
    FmtTriviaShape::ALL
        .iter()
        .copied()
        .find(|sh| sh.name() == name)
}

fn parse_dir_trivia(key: &str) -> Option<(FmtDirectiveKind, FmtTriviaShape)> {
    let rest = key.strip_prefix("fmt_2d::")?;
    let (dk_name, sh_name) = rest.split_once("::")?;
    let dk = FmtDirectiveKind::ALL
        .iter()
        .copied()
        .find(|d| d.name() == dk_name)?;
    let sh = parse_trivia_shape(sh_name)?;
    Some((dk, sh))
}

impl Fmt2dAccumulator {
    fn from_parts(
        combined_key: &str,
        formatted: &str,
        unchanged: bool,
        coverage: &GenericFmtCoverage,
        has_lints: bool,
        lr_hits: BTreeSet<String>,
    ) -> Fmt2dCacheEntry {
        let has_long_line_no_lint = !has_lints && formatted.lines().any(|l| l.len() > 140);
        Fmt2dCacheEntry {
            fmt_policy_blake3: combined_key.to_owned(),
            formatted_blake3: super::review::blake3_hex(formatted),
            unchanged,
            prods_hit: coverage.prods_hit.clone(),
            directives_hit: coverage.directives_hit.clone(),
            trivia_shapes_hit: coverage
                .trivia_shapes_hit
                .iter()
                .map(|sh| sh.name().to_owned())
                .collect(),
            directive_trivia_hits: coverage
                .directive_trivia_hits
                .iter()
                .map(|(dk, sh)| format!("fmt_2d::{}::{}", dk.name(), sh.name()))
                .collect(),
            lr_conflicts_hit: lr_hits,
            merge_hazards_hit: coverage.merge_hazards_hit.clone(),
            token_term_pairs_hit: coverage.token_term_pairs_hit.iter().copied().collect(),
            has_lints,
            has_long_line_no_lint,
        }
    }

    fn apply_entry(
        &mut self,
        entry: &Fmt2dCacheEntry,
        prod_prefix: &str,
        track_lint_and_dirty: bool,
        fmt_fired_rules: &mut BTreeSet<String>,
    ) {
        for k in &entry.lr_conflicts_hit {
            fmt_fired_rules.insert(format!("fmt_lr_conflict::{k}"));
            self.lr_conflicts_hit.insert(k.clone());
        }
        let is_dirty = !entry.unchanged;
        if track_lint_and_dirty && is_dirty {
            self.dirty_transform_cases += 1;
        }
        for p in &entry.prods_hit {
            fmt_fired_rules.insert(format!("{prod_prefix}{p}"));
            self.prods_hit_any.insert(p.clone());
            if is_dirty {
                self.prods_hit_dirty.insert(p.clone());
            }
        }
        for d in &entry.directives_hit {
            fmt_fired_rules.insert(format!("fmt_dir::{d}"));
            self.dirs_hit.insert(d.clone());
        }
        self.term_pairs_hit
            .extend(entry.token_term_pairs_hit.iter().copied());
        for sh_name in &entry.trivia_shapes_hit {
            fmt_fired_rules.insert(format!("fmt_trivia::{sh_name}"));
            if let Some(sh) = parse_trivia_shape(sh_name) {
                self.trivia_shapes_hit.insert(sh);
            }
        }
        for dt_key in &entry.directive_trivia_hits {
            fmt_fired_rules.insert(dt_key.clone());
            if let Some(pair) = parse_dir_trivia(dt_key) {
                self.directive_trivia_hits.insert(pair);
            }
        }
        for mh in &entry.merge_hazards_hit {
            fmt_fired_rules.insert(format!("fmt_hazard::{mh}"));
            self.merge_hazards_hit.insert(mh.clone());
        }
        if track_lint_and_dirty {
            let code = LintRule::SmashedLine.code().to_owned();
            if entry.has_lints {
                fmt_fired_rules.insert(format!("fmt_lint::{code}"));
                self.lint_pos_rules.insert(code);
            } else if entry.has_long_line_no_lint {
                self.lint_neg_exemptions.insert(code);
            }
        }
    }
}

/// Evaluates all `[[projection]] kind = "fmt"` entries on `case_entries`, returning
/// `(fmt_fired_rules, fmt_completeness)`.
#[must_use]
pub(super) fn evaluate_fmt_projections(
    target: &Path,
    manifest: &KayoFlowManifest,
    flow_meta: &FlowAuditMetadata,
    base_core: &CoreProgram,
    case_entries: &mut [CaseAuditEntry],
    cache: Option<&dyn ArtifactCache>,
) -> (BTreeSet<String>, Option<FmtCompletenessSummary>) {
    let mut fmt_fired_rules: BTreeSet<String> = BTreeSet::new();
    let mut fmt_completeness: Option<FmtCompletenessSummary> = None;
    let fmt_property_cases: BTreeSet<String> = flow_meta
        .property
        .iter()
        .filter(|p| {
            manifest
                .projection
                .iter()
                .any(|pr| pr.name == p.projection && pr.kind == "fmt")
        })
        .flat_map(|p| p.cases.iter().cloned())
        .collect();
    let fmt_tc = ToolchainId::current();

    for proj in manifest.projection.iter().filter(|p| p.kind == "fmt") {
        let summary = if let Some(grammar_name) = proj.grammar.as_deref() {
            let Some(grammar) = base_core.grammars.iter().find(|g| g.name == grammar_name) else {
                continue;
            };
            let leg_key = format!("{}:grammar:{grammar_name}", proj.name);
            run_generic_grammar_fmt_audit(
                grammar,
                &leg_key,
                &fmt_property_cases,
                case_entries,
                &mut fmt_fired_rules,
                cache,
                &fmt_tc,
            )
        } else {
            let leg_key = format!("{}:kayo-dsl-fmt", proj.name);
            let spec_root = resolve_spec_root_dir(target, manifest);
            run_kayo_lang_fmt_audit(
                &spec_root,
                &leg_key,
                &fmt_property_cases,
                case_entries,
                &mut fmt_fired_rules,
                cache,
                &fmt_tc,
            )
        };
        if let Some(existing) = fmt_completeness.as_mut() {
            merge_fmt_completeness(existing, summary);
        } else {
            fmt_completeness = Some(summary);
        }
    }

    (fmt_fired_rules, fmt_completeness)
}

fn qualify_missing_vec(prefix: &str, items: Vec<String>) -> Vec<String> {
    items
        .into_iter()
        .map(|item| {
            if item.contains("::") && item.starts_with(prefix) {
                item
            } else {
                format!("{prefix}::{item}")
            }
        })
        .collect()
}

pub(crate) fn merge_fmt_completeness(
    into: &mut FmtCompletenessSummary,
    other: FmtCompletenessSummary,
) {
    // On the first merge (when `into` is still a single unqualified mode), qualify `into`'s
    // existing missing strings too so colliding names across two grammars stay distinct!
    if !into.mode.contains('+') {
        let p = into.mode.clone();
        into.missing_constructs =
            qualify_missing_vec(&p, std::mem::take(&mut into.missing_constructs));
        into.missing_slots = qualify_missing_vec(&p, std::mem::take(&mut into.missing_slots));
        into.missing_pairs = qualify_missing_vec(&p, std::mem::take(&mut into.missing_pairs));
        into.missing_lint_checks =
            qualify_missing_vec(&p, std::mem::take(&mut into.missing_lint_checks));
        into.survived_mutants =
            qualify_missing_vec(&p, std::mem::take(&mut into.survived_mutants));
        into.missing_trivia_shapes =
            qualify_missing_vec(&p, std::mem::take(&mut into.missing_trivia_shapes));
        into.missing_directive_trivia =
            qualify_missing_vec(&p, std::mem::take(&mut into.missing_directive_trivia));
        into.missing_lr_conflicts =
            qualify_missing_vec(&p, std::mem::take(&mut into.missing_lr_conflicts));
        into.missing_merge_hazards =
            qualify_missing_vec(&p, std::mem::take(&mut into.missing_merge_hazards));
        into.lr_conflict_skeletons = std::mem::take(&mut into.lr_conflict_skeletons)
            .into_iter()
            .map(|(k, v)| (format!("{p}::{k}"), v))
            .collect();
    }
    let op = other.mode.clone();
    if !into.mode.contains(&other.mode) {
        into.mode.push('+');
        into.mode.push_str(&other.mode);
    }
    into.dirty_transform_cases += other.dirty_transform_cases;
    into.constructs_hit += other.constructs_hit;
    into.constructs_total += other.constructs_total;
    into.missing_constructs
        .extend(qualify_missing_vec(&op, other.missing_constructs));
    into.slots_hit += other.slots_hit;
    into.slots_total += other.slots_total;
    into.missing_slots
        .extend(qualify_missing_vec(&op, other.missing_slots));
    into.pairs_hit += other.pairs_hit;
    into.pairs_total += other.pairs_total;
    into.missing_pairs
        .extend(qualify_missing_vec(&op, other.missing_pairs));
    into.lint_checks_passed += other.lint_checks_passed;
    into.lint_checks_total += other.lint_checks_total;
    into.missing_lint_checks
        .extend(qualify_missing_vec(&op, other.missing_lint_checks));
    into.mutants_killed += other.mutants_killed;
    into.mutants_total += other.mutants_total;
    into.survived_mutants
        .extend(qualify_missing_vec(&op, other.survived_mutants));
    into.trivia_shapes_hit += other.trivia_shapes_hit;
    into.trivia_shapes_total += other.trivia_shapes_total;
    into.missing_trivia_shapes
        .extend(qualify_missing_vec(&op, other.missing_trivia_shapes));
    into.directive_trivia_hit += other.directive_trivia_hit;
    into.directive_trivia_total += other.directive_trivia_total;
    into.missing_directive_trivia
        .extend(qualify_missing_vec(&op, other.missing_directive_trivia));
    into.lr_conflicts_hit += other.lr_conflicts_hit;
    into.lr_conflicts_total += other.lr_conflicts_total;
    into.missing_lr_conflicts
        .extend(qualify_missing_vec(&op, other.missing_lr_conflicts));
    into.lr_conflict_skeletons.extend(
        other
            .lr_conflict_skeletons
            .into_iter()
            .map(|(k, v)| (format!("{op}::{k}"), v)),
    );
    into.merge_hazards_hit += other.merge_hazards_hit;
    into.merge_hazards_total += other.merge_hazards_total;
    into.missing_merge_hazards
        .extend(qualify_missing_vec(&op, other.missing_merge_hazards));
    into.metamorphic_passed += other.metamorphic_passed;
    into.metamorphic_total += other.metamorphic_total;
    into.metamorphic_failures.extend(other.metamorphic_failures);
}

#[expect(clippy::too_many_lines, reason = "evaluates generic grammar formatting, CAS caching, 2D axes, mutants, and metamorphic checks")]
fn run_generic_grammar_fmt_audit(
    grammar: &CoreGrammar,
    leg_key: &str,
    fmt_property_cases: &BTreeSet<String>,
    case_entries: &mut [CaseAuditEntry],
    fmt_fired_rules: &mut BTreeSet<String>,
    cache: Option<&dyn ArtifactCache>,
    fmt_tc: &ToolchainId,
) -> FmtCompletenessSummary {
    let mut acc = Fmt2dAccumulator::default();
    let mut dirty_cases: Vec<(String, String)> = Vec::new();
    let mut valid_sources: Vec<String> = Vec::new();
    // Typed combined grammar + policy fingerprint (impossible to omit grammar digest!).
    let combined_fp = FmtCacheFingerprint::for_grammar(grammar);
    let combined_key = combined_fp.as_str();

    for case in case_entries.iter_mut() {
        if case.source.trim().is_empty()
            || case.id.contains("::")
            || case.outcome_kind == "waived"
        {
            continue;
        }
        let src_b3 = super::review::blake3_hex(&case.source);
        let cache_id = format!("generic-fmt-2d::{}::{}", grammar.name, case.id);
        let cached = cache.and_then(|c| {
            Fmt2dCacheEntry::lookup(c, fmt_tc, &cache_id, &src_b3, combined_key)
                .ok()
                .flatten()
        });
        if let Some(entry) = cached {
            valid_sources.push(case.source.clone());
            acc.apply_entry(&entry, "fmt_prod::", true, fmt_fired_rules);
            if (!entry.unchanged || fmt_property_cases.contains(&case.id))
                && let Ok(canon) =
                    crate::lang::cst::format_grammar_source(grammar, &case.source)
            {
                dirty_cases.push((case.source.clone(), canon));
            }
            case.legs.insert(
                leg_key.to_owned(),
                LegCell::from_verdict(
                    &LegVerdict::Agree,
                    Some(format!("ok:blake3:{}", entry.formatted_blake3)),
                ),
            );
            continue;
        }

        let mut case_lr_hits = BTreeSet::new();
        let parsed = crate::lang::cst::parse_grammar_cst_resilient(grammar, &case.source);
        if !parsed.is_ok() {
            case.legs.insert(
                leg_key.to_owned(),
                LegCell::from_verdict(
                    &LegVerdict::StaticRefusalAgree,
                    Some("refused:parse-error".to_owned()),
                ),
            );
            continue;
        }
        match crate::lang::cst::format_grammar_source_detailed_with_lr_hits(
            grammar,
            &case.source,
            &mut case_lr_hits,
        ) {
            Ok(det) => {
                valid_sources.push(case.source.clone());
                let entry = Fmt2dAccumulator::from_parts(
                    combined_key,
                    &det.formatted,
                    det.unchanged,
                    &det.coverage,
                    !det.lints.is_empty(),
                    case_lr_hits,
                );
                acc.apply_entry(&entry, "fmt_prod::", true, fmt_fired_rules);
                if !det.unchanged || fmt_property_cases.contains(&case.id) {
                    dirty_cases.push((case.source.clone(), det.formatted.clone()));
                }
                if let Some(c) = cache {
                    let _ = entry.store(c, fmt_tc, &cache_id, &src_b3);
                }
                case.legs.insert(
                    leg_key.to_owned(),
                    LegCell::from_verdict(
                        &LegVerdict::Agree,
                        Some(format!("ok:blake3:{}", entry.formatted_blake3)),
                    ),
                );
            }
            Err(err) => {
                case.parity_ok = false;
                case.legs.insert(
                    leg_key.to_owned(),
                    LegCell::from_verdict(
                        &LegVerdict::Disagree {
                            expected: CanonicalOutcome::Finished {
                                value: "ok:generic-cst-fmt".to_owned(),
                            },
                            actual: CanonicalOutcome::Finished {
                                value: format!("err:{err}"),
                            },
                        },
                        Some(format!("err:{err}")),
                    ),
                );
            }
        }
    }

    let all_prods = crate::lang::cst::grammar_production_labels(grammar);
    let missing_constructs: Vec<String> = all_prods
        .iter()
        .filter(|p| !acc.prods_hit_dirty.contains(*p))
        .cloned()
        .collect();
    let all_dirs = crate::lang::cst::grammar_format_directive_keys(grammar);
    let missing_slots: Vec<String> = all_dirs
        .iter()
        .filter(|d| !acc.dirs_hit.contains(*d))
        .cloned()
        .collect();
    let all_exact_pairs = crate::lang::cst::reachable_terminal_pairs(grammar);
    let (pairs_total, missing_pairs) = if all_exact_pairs.len() <= 250 {
        let observed =
            crate::lang::cst::grammar_observed_terminal_pairs(grammar, &acc.term_pairs_hit);
        for (a, b) in &observed {
            fmt_fired_rules.insert(format!("fmt_pair::{a} -> {b}"));
        }
        let missing: Vec<String> = all_exact_pairs
            .iter()
            .filter(|pair| !observed.contains(*pair))
            .map(|(a, b)| format!("{a} -> {b}"))
            .collect();
        (all_exact_pairs.len(), missing)
    } else {
        let boundaries = crate::lang::cst::grammar_lr_spacing_boundaries(grammar);
        let observed =
            crate::lang::cst::grammar_observed_spacing_boundaries(grammar, &acc.term_pairs_hit);
        for (a, b) in &observed {
            fmt_fired_rules.insert(format!("fmt_pair::{a} -> {b}"));
        }
        let missing: Vec<String> = boundaries
            .iter()
            .filter(|pair| !observed.contains(*pair))
            .map(|(a, b)| format!("{a} -> {b}"))
            .collect();
        (boundaries.len(), missing)
    };
    let mut missing_lint_checks = Vec::new();
    let smashed = LintRule::SmashedLine.code();
    if !acc.lint_pos_rules.contains(smashed) {
        missing_lint_checks.push(format!("positive:{smashed}"));
    }
    if !acc.lint_neg_exemptions.contains(smashed) {
        missing_lint_checks.push(format!("negative-exemption:{smashed}"));
    }
    let applicable_mutants = crate::lang::cst::grammar_applicable_fmt_mutants(grammar);
    let mut survived_mutants = Vec::new();
    for &m in &applicable_mutants {
        let killed = dirty_cases.iter().any(|(src, canon)| {
            match crate::lang::cst::format_grammar_source_with_mutant(grammar, src, m) {
                Err(_) => true,
                Ok(out) => out != *canon,
            }
        });
        if !killed {
            survived_mutants.push(m.id().to_owned());
        }
    }
    let all_trivia_shapes = crate::lang::cst::grammar_applicable_trivia_shapes(grammar);
    let missing_trivia_shapes: Vec<String> = all_trivia_shapes
        .iter()
        .filter(|sh| !acc.trivia_shapes_hit.contains(sh))
        .map(|sh| sh.name().to_owned())
        .collect();
    let all_dir_trivia = crate::lang::cst::grammar_directive_trivia_pairs(grammar);
    let missing_directive_trivia: Vec<String> = all_dir_trivia
        .iter()
        .filter(|pair| !acc.directive_trivia_hits.contains(pair))
        .map(|(dk, sh)| format!("fmt_2d::{}::{}", dk.name(), sh.name()))
        .collect();
    let all_lr_conflicts = crate::lang::cst::grammar_positive_resolved_conflicts(grammar);
    let missing_lr_conflicts: Vec<String> = all_lr_conflicts
        .iter()
        .filter(|k| !acc.lr_conflicts_hit.contains(*k))
        .cloned()
        .collect();
    let missing_lr_set: BTreeSet<String> = missing_lr_conflicts.iter().cloned().collect();
    let lr_conflict_skeletons =
        crate::lang::fmt::grammar_lr_conflict_skeletons(grammar, &missing_lr_set);
    let all_merge_hazards = crate::lang::cst::grammar_formable_merge_hazards(grammar);
    let missing_merge_hazards: Vec<String> = all_merge_hazards
        .iter()
        .filter(|h| !acc.merge_hazards_hit.contains(*h))
        .cloned()
        .collect();
    let meta_suite = crate::lang::fmt::run_grammar_metamorphic_suite(grammar, &valid_sources);
    FmtCompletenessSummary {
        mode: format!("grammar:{}", grammar.name),
        dirty_transform_cases: dirty_cases.len(),
        constructs_hit: all_prods.len().saturating_sub(missing_constructs.len()),
        constructs_total: all_prods.len(),
        missing_constructs,
        slots_hit: all_dirs.len().saturating_sub(missing_slots.len()),
        slots_total: all_dirs.len(),
        missing_slots,
        pairs_hit: pairs_total.saturating_sub(missing_pairs.len()),
        pairs_total,
        missing_pairs,
        lint_checks_passed: 2 - missing_lint_checks.len(),
        lint_checks_total: 2,
        missing_lint_checks,
        mutants_killed: applicable_mutants
            .len()
            .saturating_sub(survived_mutants.len()),
        mutants_total: applicable_mutants.len(),
        survived_mutants,
        trivia_shapes_hit: all_trivia_shapes
            .len()
            .saturating_sub(missing_trivia_shapes.len()),
        trivia_shapes_total: all_trivia_shapes.len(),
        missing_trivia_shapes,
        directive_trivia_hit: all_dir_trivia
            .len()
            .saturating_sub(missing_directive_trivia.len()),
        directive_trivia_total: all_dir_trivia.len(),
        missing_directive_trivia,
        lr_conflicts_hit: all_lr_conflicts
            .len()
            .saturating_sub(missing_lr_conflicts.len()),
        lr_conflicts_total: all_lr_conflicts.len(),
        missing_lr_conflicts,
        lr_conflict_skeletons,
        merge_hazards_hit: all_merge_hazards
            .len()
            .saturating_sub(missing_merge_hazards.len()),
        merge_hazards_total: all_merge_hazards.len(),
        missing_merge_hazards,
        metamorphic_passed: meta_suite.passed(),
        metamorphic_total: meta_suite.total(),
        metamorphic_failures: meta_suite.failures(),
    }
}

#[expect(clippy::too_many_lines, reason = "evaluates kayo-lang formatting, CAS caching, spec files, 2D axes, mutants, and metamorphic checks")]
fn run_kayo_lang_fmt_audit(
    spec_root: &Path,
    leg_key: &str,
    fmt_property_cases: &BTreeSet<String>,
    case_entries: &mut [CaseAuditEntry],
    fmt_fired_rules: &mut BTreeSet<String>,
    cache: Option<&dyn ArtifactCache>,
    fmt_tc: &ToolchainId,
) -> FmtCompletenessSummary {
    let mut acc = Fmt2dAccumulator::default();
    let mut fmt_mutant_corpus: Vec<(String, String)> = Vec::new();
    let mut valid_sources: Vec<String> = Vec::new();
    // Typed combined static-tables + policy fingerprint (impossible to omit grammar digest!).
    let combined_fp = FmtCacheFingerprint::for_kayo_lang();
    let combined_key = combined_fp.as_str();

    for case in case_entries.iter_mut() {
        if !Path::new(&case.path)
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("kayo"))
        {
            continue;
        }
        let src_b3 = super::review::blake3_hex(&case.source);
        let cache_id = format!("kayo-fmt-2d::{}", case.id);
        let cached = cache.and_then(|c| {
            Fmt2dCacheEntry::lookup(c, fmt_tc, &cache_id, &src_b3, combined_key)
                .ok()
                .flatten()
        });
        if let Some(entry) = cached {
            valid_sources.push(case.source.clone());
            acc.apply_entry(&entry, "fmt::", true, fmt_fired_rules);
            if (fmt_property_cases.contains(&case.id)
                || (!entry.unchanged && fmt_mutant_corpus.len() < 48))
                && let Ok(canon) = crate::lang::fmt::format_source(&case.source)
            {
                fmt_mutant_corpus.push((case.source.clone(), canon));
            }
            case.legs.insert(
                leg_key.to_owned(),
                LegCell::from_verdict(
                    &LegVerdict::Agree,
                    Some(format!("ok:blake3:{}", entry.formatted_blake3)),
                ),
            );
            continue;
        }

        let mut case_lr_hits = BTreeSet::new();
        let parsed = crate::lang::fmt::parse_kayo_cst_with_lr_hits(&case.source, &mut case_lr_hits);
        if !parsed.is_ok() {
            case.legs.insert(
                leg_key.to_owned(),
                LegCell::from_verdict(
                    &LegVerdict::StaticRefusalAgree,
                    Some("refused:parse-error".to_owned()),
                ),
            );
            continue;
        }
        match crate::lang::fmt::format_parsed_detailed(&case.source, &parsed, true) {
            Ok(det) => {
                valid_sources.push(case.source.clone());
                let entry = Fmt2dAccumulator::from_parts(
                    combined_key,
                    &det.formatted,
                    det.unchanged,
                    &det.coverage,
                    !det.lints.is_empty(),
                    case_lr_hits,
                );
                acc.apply_entry(&entry, "fmt::", true, fmt_fired_rules);
                if fmt_property_cases.contains(&case.id)
                    || (!det.unchanged && fmt_mutant_corpus.len() < 48)
                {
                    fmt_mutant_corpus.push((case.source.clone(), det.formatted.clone()));
                }
                if let Some(c) = cache {
                    let _ = entry.store(c, fmt_tc, &cache_id, &src_b3);
                }
                case.legs.insert(
                    leg_key.to_owned(),
                    LegCell::from_verdict(
                        &LegVerdict::Agree,
                        Some(format!("ok:blake3:{}", entry.formatted_blake3)),
                    ),
                );
            }
            Err(err) => {
                case.parity_ok = false;
                case.legs.insert(
                    leg_key.to_owned(),
                    LegCell::from_verdict(
                        &LegVerdict::Disagree {
                            expected: CanonicalOutcome::Finished {
                                value: "ok:cst-fmt-invariants".to_owned(),
                            },
                            actual: CanonicalOutcome::Finished {
                                value: format!("err:{err}"),
                            },
                        },
                        Some(format!("err:{err}")),
                    ),
                );
            }
        }
    }

    // Fold the spec's own `.kayo` files (e.g. `spec/syntax.kayo`) into production, directive,
    // 2D trivia, LR conflict, merge hazard, and token-pair coverage (CAS-cached).
    if let Ok(entries) = std::fs::read_dir(spec_root) {
        let mut spec_paths: Vec<_> = entries
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| {
                p.extension()
                    .is_some_and(|ext| ext.eq_ignore_ascii_case("kayo"))
            })
            .collect();
        spec_paths.sort();
        for sp in spec_paths {
            if let Ok(src) = std::fs::read_to_string(&sp) {
                let src_b3 = super::review::blake3_hex(&src);
                let cache_id = format!("kayo-fmt-2d-spec::{}", sp.to_string_lossy());
                if let Some(entry) = cache.and_then(|c| {
                    Fmt2dCacheEntry::lookup(c, fmt_tc, &cache_id, &src_b3, combined_key)
                        .ok()
                        .flatten()
                }) {
                    acc.apply_entry(&entry, "fmt::", false, fmt_fired_rules);
                    continue;
                }
                let mut sp_lr_hits = BTreeSet::new();
                let parsed = crate::lang::fmt::parse_kayo_cst_with_lr_hits(&src, &mut sp_lr_hits);
                if parsed.is_ok()
                    && let Ok(det) = crate::lang::fmt::format_parsed_detailed(&src, &parsed, true)
                {
                    let entry = Fmt2dAccumulator::from_parts(
                        combined_key,
                        &det.formatted,
                        det.unchanged,
                        &det.coverage,
                        !det.lints.is_empty(),
                        sp_lr_hits,
                    );
                    acc.apply_entry(&entry, "fmt::", false, fmt_fired_rules);
                    if let Some(c) = cache {
                        let _ = entry.store(c, fmt_tc, &cache_id, &src_b3);
                    }
                }
            }
        }
    }

    let all_prods = crate::lang::fmt::kayo_lang_production_labels();
    let missing_constructs: Vec<String> = all_prods
        .iter()
        .filter(|p| !acc.prods_hit_any.contains(*p))
        .cloned()
        .collect();
    let all_dirs = crate::lang::fmt::kayo_lang_directive_keys();
    let missing_slots: Vec<String> = all_dirs
        .iter()
        .filter(|d| !acc.dirs_hit.contains(*d))
        .cloned()
        .collect();
    let lr_boundaries = crate::lang::fmt::kayo_lang_lr_spacing_boundaries();
    let observed_boundaries =
        crate::lang::fmt::kayo_lang_observed_spacing_boundaries(&acc.term_pairs_hit);
    for (a, b) in &observed_boundaries {
        fmt_fired_rules.insert(format!("fmt_pair::{a} -> {b}"));
    }
    let missing_pairs: Vec<String> = lr_boundaries
        .iter()
        .filter(|pair| !observed_boundaries.contains(*pair))
        .map(|(a, b)| format!("{a} -> {b}"))
        .collect();
    let all_lints = LintRule::ALL;
    let mut missing_lint_checks = Vec::new();
    for &rule in all_lints {
        if !acc.lint_pos_rules.contains(rule.code()) {
            missing_lint_checks.push(format!("positive:{}", rule.code()));
        }
        if !acc.lint_neg_exemptions.contains(rule.code()) {
            missing_lint_checks.push(format!("negative-exemption:{}", rule.code()));
        }
    }
    let all_mutants = crate::lang::fmt::GenericFmtMutantKind::ALL;
    let mut survived_mutants = Vec::new();
    for &m in all_mutants {
        let killed = fmt_mutant_corpus.iter().any(|(src, canon)| {
            match crate::lang::fmt::format_source_with_mutant(src, m) {
                Err(_) => true,
                Ok(out) => out != *canon,
            }
        });
        if !killed {
            survived_mutants.push(m.id().to_owned());
        }
    }
    let all_trivia_shapes = FmtTriviaShape::ALL;
    let missing_trivia_shapes: Vec<String> = all_trivia_shapes
        .iter()
        .filter(|sh| !acc.trivia_shapes_hit.contains(sh))
        .map(|sh| sh.name().to_owned())
        .collect();
    let all_dir_trivia = crate::lang::fmt::kayo_lang_directive_trivia_pairs();
    let missing_directive_trivia: Vec<String> = all_dir_trivia
        .iter()
        .filter(|pair| !acc.directive_trivia_hits.contains(pair))
        .map(|(dk, sh)| format!("fmt_2d::{}::{}", dk.name(), sh.name()))
        .collect();
    let all_lr_conflicts = crate::lang::fmt::kayo_lang_positive_resolved_conflicts();
    let missing_lr_conflicts: Vec<String> = all_lr_conflicts
        .iter()
        .filter(|k| !acc.lr_conflicts_hit.contains(*k))
        .cloned()
        .collect();
    let missing_lr_set: BTreeSet<String> = missing_lr_conflicts.iter().cloned().collect();
    let lr_conflict_skeletons =
        crate::lang::fmt::kayo_lang_lr_conflict_skeletons(&missing_lr_set);
    let all_merge_hazards = crate::lang::fmt::kayo_lang_formable_merge_hazards();
    let missing_merge_hazards: Vec<String> = all_merge_hazards
        .iter()
        .filter(|h| !acc.merge_hazards_hit.contains(*h))
        .cloned()
        .collect();
    let meta_suite = crate::lang::fmt::run_kayo_metamorphic_suite(&valid_sources);
    FmtCompletenessSummary {
        mode: "kayo-dsl-fmt".to_owned(),
        dirty_transform_cases: acc.dirty_transform_cases,
        constructs_hit: all_prods.len().saturating_sub(missing_constructs.len()),
        constructs_total: all_prods.len(),
        missing_constructs,
        slots_hit: all_dirs.len().saturating_sub(missing_slots.len()),
        slots_total: all_dirs.len(),
        missing_slots,
        pairs_hit: lr_boundaries.len().saturating_sub(missing_pairs.len()),
        pairs_total: lr_boundaries.len(),
        missing_pairs,
        lint_checks_passed: (all_lints.len() * 2).saturating_sub(missing_lint_checks.len()),
        lint_checks_total: all_lints.len() * 2,
        missing_lint_checks,
        mutants_killed: all_mutants.len().saturating_sub(survived_mutants.len()),
        mutants_total: all_mutants.len(),
        survived_mutants,
        trivia_shapes_hit: all_trivia_shapes
            .len()
            .saturating_sub(missing_trivia_shapes.len()),
        trivia_shapes_total: all_trivia_shapes.len(),
        missing_trivia_shapes,
        directive_trivia_hit: all_dir_trivia
            .len()
            .saturating_sub(missing_directive_trivia.len()),
        directive_trivia_total: all_dir_trivia.len(),
        missing_directive_trivia,
        lr_conflicts_hit: all_lr_conflicts
            .len()
            .saturating_sub(missing_lr_conflicts.len()),
        lr_conflicts_total: all_lr_conflicts.len(),
        missing_lr_conflicts,
        lr_conflict_skeletons,
        merge_hazards_hit: all_merge_hazards
            .len()
            .saturating_sub(missing_merge_hazards.len()),
        merge_hazards_total: all_merge_hazards.len(),
        missing_merge_hazards,
        metamorphic_passed: meta_suite.passed(),
        metamorphic_total: meta_suite.total(),
        metamorphic_failures: meta_suite.failures(),
    }
}

/// Extracts the unified formatter obligation `(universe, hits)` from [`FmtCompletenessSummary`]
/// so unified `[[waiver]]` reconciliation (with auto-lapse & 4-bucket accounting) applies to
/// `fmt_2d::*`, `fmt-lr:*`, `fmt-hazard:*`, `fmt-trivia:*`, `fmt-construct:*`, `fmt-slot:*`,
/// and `fmt-pair:*` identically to World-1 obligations.
#[must_use]
pub(super) fn fmt_obligation_universe_and_hits(
    fc: &FmtCompletenessSummary,
    fmt_fired_rules: &BTreeSet<String>,
) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut universe = BTreeSet::new();
    let mut hits = BTreeSet::new();

    for sh in &fc.missing_trivia_shapes {
        universe.insert(format!("fmt-trivia:{sh}"));
    }
    for dt in &fc.missing_directive_trivia {
        universe.insert(dt.clone());
    }
    for lr in &fc.missing_lr_conflicts {
        universe.insert(format!("fmt-lr:{lr}"));
    }
    for mh in &fc.missing_merge_hazards {
        universe.insert(format!("fmt-hazard:{mh}"));
    }
    for c in &fc.missing_constructs {
        universe.insert(format!("fmt-construct:{c}"));
    }
    for s in &fc.missing_slots {
        universe.insert(format!("fmt-slot:{s}"));
    }
    for p in &fc.missing_pairs {
        universe.insert(format!("fmt-pair:{p}"));
    }

    for rule in fmt_fired_rules {
        if let Some(sh) = rule.strip_prefix("fmt_trivia::") {
            let id = format!("fmt-trivia:{sh}");
            universe.insert(id.clone());
            hits.insert(id);
        } else if rule.starts_with("fmt_2d::") {
            universe.insert(rule.clone());
            hits.insert(rule.clone());
        } else if let Some(lr) = rule.strip_prefix("fmt_lr_conflict::") {
            let id = format!("fmt-lr:{lr}");
            universe.insert(id.clone());
            hits.insert(id);
        } else if let Some(mh) = rule.strip_prefix("fmt_hazard::") {
            let id = format!("fmt-hazard:{mh}");
            universe.insert(id.clone());
            hits.insert(id);
        } else if let Some(c) = rule
            .strip_prefix("fmt::")
            .or_else(|| rule.strip_prefix("fmt_prod::"))
        {
            let id = format!("fmt-construct:{c}");
            universe.insert(id.clone());
            hits.insert(id);
        } else if let Some(s) = rule.strip_prefix("fmt_dir::") {
            let id = format!("fmt-slot:{s}");
            universe.insert(id.clone());
            hits.insert(id);
        } else if let Some(p) = rule.strip_prefix("fmt_pair::") {
            let id = format!("fmt-pair:{p}");
            universe.insert(id.clone());
            hits.insert(id);
        }
    }

    (universe, hits)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn merge_fmt_completeness_qualifies_colliding_missing_ids() {
        let mut a = FmtCompletenessSummary {
            mode: "grammar:G1".to_owned(),
            dirty_transform_cases: 1,
            constructs_hit: 2,
            constructs_total: 3,
            missing_constructs: vec!["Expr::Lit".to_owned()],
            trivia_shapes_hit: 1,
            trivia_shapes_total: 2,
            missing_trivia_shapes: vec!["eof_comment".to_owned()],
            metamorphic_passed: 5,
            metamorphic_total: 5,
            ..FmtCompletenessSummary::default()
        };
        let b = FmtCompletenessSummary {
            mode: "grammar:G2".to_owned(),
            dirty_transform_cases: 2,
            constructs_hit: 4,
            constructs_total: 5,
            missing_constructs: vec!["Expr::Lit".to_owned()],
            trivia_shapes_hit: 1,
            trivia_shapes_total: 2,
            missing_trivia_shapes: vec!["eof_comment".to_owned()],
            metamorphic_passed: 5,
            metamorphic_total: 5,
            ..FmtCompletenessSummary::default()
        };
        merge_fmt_completeness(&mut a, b);
        assert_eq!(a.mode, "grammar:G1+grammar:G2");
        assert_eq!(a.constructs_hit, 6);
        assert_eq!(a.constructs_total, 8);
        assert_eq!(a.metamorphic_passed, 10);
        assert_eq!(
            a.missing_trivia_shapes,
            vec![
                "grammar:G1::eof_comment".to_owned(),
                "grammar:G2::eof_comment".to_owned(),
            ]
        );
        assert_eq!(
            a.missing_constructs,
            vec![
                "grammar:G1::Expr::Lit".to_owned(),
                "grammar:G2::Expr::Lit".to_owned(),
            ]
        );
    }
}

