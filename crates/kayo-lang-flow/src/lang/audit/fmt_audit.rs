#![forbid(unsafe_code)]
//! Host-tool formatter projections (`[[projection]] kind = "fmt"`), 2D formatter/grammar
//! completeness accounting, stratified `Fmt2dCacheEntry` CAS caching, and LALR(1) BFS conflict
//! skeleton synthesis unified across both `kayo-lang` and arbitrary user-defined `grammar` DSLs
//! (`FMT-26`).

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use super::{CaseAuditEntry, FlowAuditMetadata, FmtCompletenessSummary, LegCell};
use crate::lang::LangError;
use crate::lang::cache::{ArtifactCache, ToolchainId};
use crate::lang::compare::{CanonicalOutcome, LegVerdict, RefusalPhase};
use crate::lang::core_ir::{CoreGrammar, CoreProgram};
use crate::lang::depset::{Fmt2dCacheEntry, FmtCacheFingerprint};
use crate::lang::flow::{
    KayoFlowCaseEntry, KayoFlowManifest, ProjectedOutcome, resolve_spec_root_dir,
};
use crate::lang::fmt::lint::SMASHED_LINE_MAX_CHARS;
use crate::lang::fmt::{
    FmtDirectiveKind, FmtTriviaShape, GenericFmtCoverage, GenericFmtMutantKind, LintRule,
    MetamorphicSuiteResult,
};

/// Single unified backend powering `[[projection]] kind = "fmt"` for both self-hosted `kayo-lang`
/// (`syntax.kayo`) and any user-defined `grammar` DSL (`FMT-26`).
#[derive(Clone, Copy)]
enum FmtAuditBackend<'a> {
    KayoLang { spec_root: &'a Path },
    Generic(&'a CoreGrammar),
}

struct ParsedFmtOutcome {
    formatted: String,
    unchanged: bool,
    coverage: GenericFmtCoverage,
    has_lints: bool,
}

impl FmtAuditBackend<'_> {
    fn mode_name(self) -> String {
        match self {
            Self::KayoLang { .. } => "kayo-dsl-fmt".to_owned(),
            Self::Generic(g) => format!("grammar:{}", g.name),
        }
    }

    const fn prod_rule_prefix(self) -> &'static str {
        match self {
            Self::KayoLang { .. } => "fmt::",
            Self::Generic(_) => "fmt_prod::",
        }
    }

    const fn expected_leg_tag(self) -> &'static str {
        match self {
            Self::KayoLang { .. } => "ok:cst-fmt-invariants",
            Self::Generic(_) => "ok:generic-cst-fmt",
        }
    }

    fn fingerprint(self) -> FmtCacheFingerprint {
        match self {
            Self::KayoLang { .. } => FmtCacheFingerprint::for_kayo_lang(),
            Self::Generic(g) => FmtCacheFingerprint::for_grammar(g),
        }
    }

    fn cache_id(self, case_id: &str) -> String {
        match self {
            Self::KayoLang { .. } => format!("kayo-fmt-2d::{case_id}"),
            Self::Generic(g) => format!("generic-fmt-2d::{}::{case_id}", g.name),
        }
    }

    fn should_visit_case(self, case: &CaseAuditEntry) -> bool {
        if !case.is_credit_eligible() {
            return false;
        }
        match self {
            Self::KayoLang { .. } => Path::new(&case.path)
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("kayo")),
            Self::Generic(_) => {
                !case.source.trim().is_empty() && !case.id.contains("::")
            }
        }
    }

    /// Single-parse entry point: returns `None` when `src` has input parse errors, `Some(Ok(..))`
    /// when formatting + all 5 self-check oracles succeed, or `Some(Err(..))` on oracle failure.
    fn try_format_detailed(
        self,
        src: &str,
        lr_hits: &mut BTreeSet<String>,
    ) -> Option<Result<ParsedFmtOutcome, String>> {
        match self {
            Self::KayoLang { .. } => {
                let parsed = crate::lang::fmt::parse_kayo_cst_with_lr_hits(src, lr_hits);
                let rust_ok = crate::lang::parser::parse_program(src).is_ok();
                if !parsed.is_ok() {
                    if rust_ok {
                        return Some(Err(
                            "bidirectional syntax mismatch: rust parser accepted input that syntax.kayo rejected"
                                .to_owned(),
                        ));
                    }
                    return None;
                }
                if !rust_ok {
                    return Some(Err(
                        "bidirectional syntax mismatch: syntax.kayo accepted input that rust parser rejected"
                            .to_owned(),
                    ));
                }
                Some(
                    crate::lang::fmt::format_parsed_detailed(src, &parsed, true)
                        .map_err(|e| e.to_string())
                        .and_then(|det| {
                            let fast_lints = if det.unchanged {
                                crate::lang::fmt::lint_kayo_smashed_lines(src, &parsed)
                            } else {
                                let after = crate::lang::fmt::parse_kayo_cst(&det.formatted);
                                crate::lang::fmt::lint_kayo_smashed_lines(&det.formatted, &after)
                            };
                            if fast_lints != det.lints {
                                return Err(format!(
                                    "lint_arena_smashed_lines drifted from format_parsed_detailed ({} vs {} lints)",
                                    fast_lints.len(),
                                    det.lints.len()
                                ));
                            }
                            Ok(ParsedFmtOutcome {
                                formatted: det.formatted,
                                unchanged: det.unchanged,
                                coverage: det.coverage,
                                has_lints: !det.lints.is_empty(),
                            })
                        }),
                )
            }
            Self::Generic(g) => crate::lang::fmt::generic::try_format_grammar_source_detailed_with_lr_hits(
                g, src, lr_hits,
            )
            .map(|res| {
                res.and_then(|det| {
                    let fast_lints =
                        crate::lang::fmt::generic::lint_grammar_smashed_lines(g, &det.formatted);
                    if fast_lints != det.lints {
                        return Err(format!(
                            "lint_grammar_smashed_lines drifted from format_grammar_source_detailed ({} vs {} lints)",
                            fast_lints.len(),
                            det.lints.len()
                        ));
                    }
                    Ok(ParsedFmtOutcome {
                        formatted: det.formatted,
                        unchanged: det.unchanged,
                        coverage: det.coverage,
                        has_lints: !det.lints.is_empty(),
                    })
                })
            }),
        }
    }

    fn format_plain(self, src: &str) -> Result<String, String> {
        match self {
            Self::KayoLang { .. } => {
                crate::lang::fmt::format_source(src).map_err(|e| e.to_string())
            }
            Self::Generic(g) => crate::lang::fmt::generic::format_grammar_source(g, src),
        }
    }

    fn format_with_mutant(self, src: &str, mutant: GenericFmtMutantKind) -> Result<String, String> {
        match self {
            Self::KayoLang { .. } => crate::lang::fmt::format_source_with_mutant(src, mutant)
                .map_err(|e| e.to_string()),
            Self::Generic(g) => crate::lang::fmt::generic::format_grammar_source_with_mutant(g, src, mutant),
        }
    }

    fn production_labels(self) -> Vec<String> {
        match self {
            Self::KayoLang { .. } => crate::lang::fmt::kayo_lang_production_labels().to_vec(),
            Self::Generic(g) => crate::lang::fmt::generic::grammar_production_labels(g),
        }
    }

    fn production_ctor_map(self) -> BTreeMap<String, String> {
        match self {
            Self::KayoLang { .. } => crate::lang::fmt::kayo_lang_production_ctor_map(),
            Self::Generic(g) => crate::lang::fmt::generic::grammar_production_ctor_map(g),
        }
    }

    fn directive_keys(self) -> Vec<String> {
        match self {
            Self::KayoLang { .. } => crate::lang::fmt::kayo_lang_directive_keys().to_vec(),
            Self::Generic(g) => crate::lang::fmt::generic::grammar_format_directive_keys(g),
        }
    }

    fn spacing_pairs_total_and_missing(
        self,
        term_pairs_hit: &BTreeSet<(u16, u16)>,
        fmt_fired_rules: &mut BTreeSet<String>,
    ) -> (usize, Vec<String>) {
        match self {
            Self::KayoLang { .. } => {
                let boundaries = crate::lang::fmt::kayo_lang_lr_spacing_boundaries();
                let observed =
                    crate::lang::fmt::kayo_lang_observed_spacing_boundaries(term_pairs_hit);
                for (a, b) in &observed {
                    fmt_fired_rules.insert(format!("fmt_pair::{a} -> {b}"));
                }
                let missing = boundaries
                    .iter()
                    .filter(|pair| !observed.contains(*pair))
                    .map(|(a, b)| format!("{a} -> {b}"))
                    .collect();
                (boundaries.len(), missing)
            }
            Self::Generic(g) => {
                let all_exact = crate::lang::fmt::generic::reachable_terminal_pairs(g);
                if all_exact.len() <= 250 {
                    let observed =
                        crate::lang::fmt::generic::grammar_observed_terminal_pairs(g, term_pairs_hit);
                    for (a, b) in &observed {
                        fmt_fired_rules.insert(format!("fmt_pair::{a} -> {b}"));
                    }
                    let missing = all_exact
                        .iter()
                        .filter(|pair| !observed.contains(*pair))
                        .map(|(a, b)| format!("{a} -> {b}"))
                        .collect();
                    (all_exact.len(), missing)
                } else {
                    let boundaries = crate::lang::fmt::generic::grammar_lr_spacing_boundaries(g);
                    let observed =
                        crate::lang::fmt::generic::grammar_observed_spacing_boundaries(g, term_pairs_hit);
                    for (a, b) in &observed {
                        fmt_fired_rules.insert(format!("fmt_pair::{a} -> {b}"));
                    }
                    let missing = boundaries
                        .iter()
                        .filter(|pair| !observed.contains(*pair))
                        .map(|(a, b)| format!("{a} -> {b}"))
                        .collect();
                    (boundaries.len(), missing)
                }
            }
        }
    }

    fn applicable_lint_rules(self) -> Vec<LintRule> {
        match self {
            Self::KayoLang { .. } => LintRule::ALL.to_vec(),
            Self::Generic(g) => {
                if crate::lang::fmt::generic::cached_format_policy_for(g)
                    .has_steerable_productions()
                {
                    LintRule::ALL.to_vec()
                } else {
                    Vec::new()
                }
            }
        }
    }

    fn applicable_mutants(self) -> Vec<GenericFmtMutantKind> {
        match self {
            Self::KayoLang { .. } => GenericFmtMutantKind::ALL.to_vec(),
            Self::Generic(g) => {
                let mut kinds = crate::lang::fmt::generic::grammar_applicable_fmt_mutants(g);
                if !has_token_merge_hazard(g) {
                    kinds.retain(|kind| *kind != GenericFmtMutantKind::DropMaximalMunchGuard);
                }
                kinds
            }
        }
    }

    fn applicable_trivia_shapes(self) -> Vec<FmtTriviaShape> {
        match self {
            Self::KayoLang { .. } => FmtTriviaShape::ALL.to_vec(),
            Self::Generic(g) => crate::lang::fmt::generic::grammar_applicable_trivia_shapes(g),
        }
    }

    fn directive_trivia_pairs(self) -> Vec<(FmtDirectiveKind, FmtTriviaShape)> {
        match self {
            Self::KayoLang { .. } => crate::lang::fmt::kayo_lang_directive_trivia_pairs(),
            Self::Generic(g) => crate::lang::fmt::generic::grammar_directive_trivia_pairs(g),
        }
    }

    fn positive_resolved_conflicts(self) -> Vec<String> {
        match self {
            Self::KayoLang { .. } => crate::lang::fmt::kayo_lang_positive_resolved_conflicts(),
            Self::Generic(g) => crate::lang::fmt::generic::grammar_positive_resolved_conflicts(g),
        }
    }

    fn lr_conflict_skeletons(self, missing: &BTreeSet<String>) -> BTreeMap<String, String> {
        match self {
            Self::KayoLang { .. } => crate::lang::fmt::kayo_lang_lr_conflict_skeletons(missing),
            Self::Generic(g) => crate::lang::fmt::grammar_lr_conflict_skeletons(g, missing),
        }
    }

    fn formable_merge_hazards(self) -> Vec<String> {
        match self {
            Self::KayoLang { .. } => crate::lang::fmt::kayo_lang_formable_merge_hazards(),
            Self::Generic(g) => crate::lang::fmt::generic::grammar_formable_merge_hazards(g),
        }
    }

    fn run_metamorphic_suite(self, valid_sources: &[String]) -> MetamorphicSuiteResult {
        match self {
            Self::KayoLang { .. } => crate::lang::fmt::run_kayo_metamorphic_suite(valid_sources),
            Self::Generic(g) => crate::lang::fmt::run_grammar_metamorphic_suite(g, valid_sources),
        }
    }
}

/// Accumulator shared by both cached (`Fmt2dCacheEntry`) and uncached formatting passes.
#[derive(Default)]
struct Fmt2dAccumulator {
    prods_hit_any: BTreeSet<String>,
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

/// Whether two adjacent grammar tokens can print as one longer literal or as a comment opener.
///
/// `grammar_formable_merge_hazards` lists every comment opener, including those that no token pair
/// can spell. The maximal-munch guard never acts on such an opener. Token adjacency is unknown for
/// scanner and data-dependent grammars, so those keep every listed hazard.
fn has_token_merge_hazard(g: &CoreGrammar) -> bool {
    if g.is_data_dependent() || g.scanner_machine().is_some() {
        return true;
    }
    let table = crate::lang::grammar_lr::cached_lalr1_table(g);
    let literals = &table.cfg.lit_to_term;
    crate::lang::fmt::generic::grammar_formable_merge_hazards(g)
        .iter()
        .any(|hazard| {
            literals.contains_key(hazard)
                || hazard.char_indices().skip(1).any(|(split, _)| {
                    let (left, right) = hazard.split_at(split);
                    crate::lang::cst_runtime::grammar_detect_merge_hazard_boundary(g, left, right)
                        .is_some()
                })
        })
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
        let has_long_line_no_lint = !has_lints
            && formatted
                .lines()
                .any(|l| l.chars().count() > SMASHED_LINE_MAX_CHARS);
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
        ctor_map: &BTreeMap<String, String>,
        credit_corpus_trivia_and_lints: bool,
        fmt_fired_rules: &mut BTreeSet<String>,
    ) {
        for k in &entry.lr_conflicts_hit {
            fmt_fired_rules.insert(format!("fmt_lr_conflict::{k}"));
            self.lr_conflicts_hit.insert(k.clone());
        }
        if credit_corpus_trivia_and_lints && !entry.unchanged {
            self.dirty_transform_cases += 1;
        }
        for p in &entry.prods_hit {
            fmt_fired_rules.insert(format!("{prod_prefix}{p}"));
            if let Some(ctor) = ctor_map.get(p) {
                fmt_fired_rules.insert(format!("{prod_prefix}{ctor}"));
            }
            self.prods_hit_any.insert(p.clone());
        }
        for d in &entry.directives_hit {
            fmt_fired_rules.insert(format!("fmt_dir::{d}"));
            self.dirs_hit.insert(d.clone());
        }
        self.term_pairs_hit
            .extend(entry.token_term_pairs_hit.iter().copied());
        // Only corpus entries (not untouched canonical `spec/*.kayo` files) may satisfy 1D/2D
        // trivia, merge-hazard, and lint obligations — preventing canonical self-hosted spec files
        // from masking missing formatter corpus entries.
        if credit_corpus_trivia_and_lints {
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
            let code = LintRule::SmashedLine.code().to_owned();
            if entry.has_lints {
                fmt_fired_rules.insert(format!("fmt_lint::{code}"));
                self.lint_pos_rules.insert(code);
            } else if entry.has_long_line_no_lint {
                fmt_fired_rules.insert(format!("fmt_lint_neg::{code}"));
                self.lint_neg_exemptions.insert(code);
            }
        }
    }
}

struct FmtProjectionGroup {
    grammar: Option<String>,
    /// Leg key and manifest index of each projection.
    legs: Vec<(String, usize)>,
}

fn group_fmt_projections(
    target: &Path,
    manifest: &KayoFlowManifest,
    base_core: &CoreProgram,
) -> Result<Vec<FmtProjectionGroup>, crate::lang::LangError> {
    let mut grouped: Vec<FmtProjectionGroup> = Vec::new();
    let projections = manifest.projection.iter().enumerate();
    for (index, proj) in projections.filter(|(_, p)| p.kind == "fmt") {
        let (grammar_key, leg_key) = if let Some(grammar_name) = proj.grammar.as_deref() {
            if !base_core.grammars.iter().any(|g| g.name == grammar_name) {
                return Err(crate::lang::LangError::Io {
                    context: format!(
                        "invalid [[projection]] `{}` in {}",
                        proj.name,
                        target.display()
                    ),
                    detail: format!(
                        "formatter projection references unknown grammar `{grammar_name}`"
                    ),
                });
            }
            (
                Some(grammar_name.to_owned()),
                format!("{}:grammar:{grammar_name}", proj.name),
            )
        } else {
            (None, format!("{}:kayo-dsl-fmt", proj.name))
        };
        if let Some(group) = grouped.iter_mut().find(|g| g.grammar == grammar_key) {
            group.legs.push((leg_key, index));
        } else {
            grouped.push(FmtProjectionGroup {
                grammar: grammar_key,
                legs: vec![(leg_key, index)],
            });
        }
    }
    Ok(grouped)
}

struct FmtModeRun {
    mode: String,
    proj_rules: BTreeSet<String>,
    per_case_rules: BTreeMap<String, BTreeSet<String>>,
    summary: FmtCompletenessSummary,
}

fn qualify_fmt_rule_for_mode(mode: &str, rule: &str) -> Option<String> {
    if rule.starts_with("fmt_2d::") {
        return Some(format!("{mode}::{rule}"));
    }
    for prefix in [
        "fmt_trivia::",
        "fmt_lr_conflict::",
        "fmt_hazard::",
        "fmt::",
        "fmt_prod::",
        "fmt_dir::",
        "fmt_pair::",
        "fmt_pair_idx::",
        "fmt_mutant::",
        "fmt_lint::",
        "fmt_lint_neg::",
    ] {
        if let Some(rest) = rule.strip_prefix(prefix) {
            return Some(format!("{prefix}{mode}::{rest}"));
        }
    }
    None
}

/// Evaluates all `[[projection]] kind = "fmt"` entries on `case_entries`, returning
/// `(fmt_fired_rules, fmt_completeness)`.
///
/// Projections targeting the same formatter backend mode (`kayo-dsl-fmt` or `grammar:<G>`) are
/// grouped into one accumulator so denominators, `missing_*`, and waiver reconciliation stay 1:1
/// without duplicate counts or Catch-22 auto-lapse. Per-case formatter witnesses (constructs,
/// directives, token pairs, trivia, 2D cells, LR conflicts, merge hazards, lints, and killed
/// formatter mutants) are backfilled into `case.rule_hits` so corpus minimization protects every
/// load-bearing formatter witness.
///
/// # Errors
/// Returns [`LangError`] if a `kind = "fmt"` projection names an unknown grammar or cannot read
/// required kayo-lang formatter inputs.
#[expect(
    clippy::too_many_lines,
    reason = "groups fmt projections by mode, runs each backend once, and merges per-case and global rules"
)]
pub(super) fn evaluate_fmt_projections(
    target: &Path,
    manifest: &KayoFlowManifest,
    flow_meta: &FlowAuditMetadata,
    base_core: &CoreProgram,
    case_entries: &mut [CaseAuditEntry],
    observed: &BTreeMap<String, ProjectedOutcome>,
    cache: Option<&dyn ArtifactCache>,
) -> Result<(BTreeSet<String>, Option<FmtCompletenessSummary>), LangError> {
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
    let entries: BTreeMap<&str, &KayoFlowCaseEntry> =
        manifest.cases.iter().map(|p| (p.id.as_str(), p)).collect();
    let fmt_tc = ToolchainId::current();

    let grouped = group_fmt_projections(target, manifest, base_core)?;
    let mut runs: Vec<FmtModeRun> = Vec::new();
    for group in grouped {
        let mut proj_rules = BTreeSet::new();
        let mut per_case_rules: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let summary = if let Some(grammar_name) = group.grammar.as_deref() {
            let grammar = base_core
                .grammars
                .iter()
                .find(|g| g.name == grammar_name)
                .expect("validated grammar");
            run_fmt_audit(
                FmtAuditBackend::Generic(grammar),
                &group.legs,
                &entries,
                &fmt_property_cases,
                case_entries,
                observed,
                &mut proj_rules,
                &mut per_case_rules,
                cache,
                &fmt_tc,
            )?
        } else {
            let spec_root = resolve_spec_root_dir(target, manifest);
            run_fmt_audit(
                FmtAuditBackend::KayoLang {
                    spec_root: &spec_root,
                },
                &group.legs,
                &entries,
                &fmt_property_cases,
                case_entries,
                observed,
                &mut proj_rules,
                &mut per_case_rules,
                cache,
                &fmt_tc,
            )?
        };
        let mode = summary.mode.clone();
        runs.push(FmtModeRun {
            mode,
            proj_rules,
            per_case_rules,
            summary,
        });
    }

    let multi = runs.len() > 1;
    let case_index: BTreeMap<String, usize> = case_entries
        .iter()
        .enumerate()
        .map(|(idx, c)| (c.id.clone(), idx))
        .collect();
    for FmtModeRun {
        mode,
        proj_rules,
        per_case_rules,
        summary,
    } in runs
    {
        for rule in &proj_rules {
            fmt_fired_rules.insert(rule.clone());
            if multi && let Some(q) = qualify_fmt_rule_for_mode(&mode, rule) {
                fmt_fired_rules.insert(q);
            }
        }
        for (cid, rules) in per_case_rules {
            if let Some(&idx) = case_index.get(&cid) {
                let entry_hits = &mut case_entries[idx].rule_hits;
                for rule in rules {
                    let key = if multi {
                        qualify_fmt_rule_for_mode(&mode, &rule).unwrap_or(rule)
                    } else {
                        rule
                    };
                    *entry_hits.entry(key).or_default() += 1;
                }
            }
        }
        if let Some(existing) = fmt_completeness.as_mut() {
            merge_fmt_completeness(existing, summary);
        } else {
            fmt_completeness = Some(summary);
        }
    }

    Ok((fmt_fired_rules, fmt_completeness))
}

#[expect(
    clippy::too_many_lines,
    clippy::too_many_arguments,
    clippy::large_stack_frames,
    reason = "single unified fmt audit pipeline for both kayo-lang and user-defined grammars"
)]
fn run_fmt_audit(
    backend: FmtAuditBackend<'_>,
    proj_legs: &[(String, usize)],
    entries: &BTreeMap<&str, &KayoFlowCaseEntry>,
    fmt_property_cases: &BTreeSet<String>,
    case_entries: &mut [CaseAuditEntry],
    observed: &BTreeMap<String, ProjectedOutcome>,
    fmt_fired_rules: &mut BTreeSet<String>,
    per_case_rules: &mut BTreeMap<String, BTreeSet<String>>,
    cache: Option<&dyn ArtifactCache>,
    fmt_tc: &ToolchainId,
) -> Result<FmtCompletenessSummary, LangError> {
    let mut acc = Fmt2dAccumulator::default();
    let mut mutant_corpus: Vec<(String, String, String)> = Vec::new();
    let mut valid_sources: Vec<String> = Vec::new();
    let combined_fp = backend.fingerprint();
    let combined_key = combined_fp.as_str();
    let prod_prefix = backend.prod_rule_prefix();
    let ctor_map = backend.production_ctor_map();

    for case in case_entries.iter_mut() {
        let entry = entries.get(case.id.as_str());
        let matching_legs: Vec<&str> = proj_legs
            .iter()
            .filter(|(_, index)| entry.is_none_or(|e| e.scope.projection(*index)))
            .map(|(leg_key, _)| leg_key.as_str())
            .collect();
        if matching_legs.is_empty() || !backend.should_visit_case(case) {
            continue;
        }
        let src_b3 = super::review::blake3_hex(&case.source);
        let cache_id = backend.cache_id(&case.id);
        let cached = cache.and_then(|c| {
            Fmt2dCacheEntry::lookup(c, fmt_tc, &cache_id, &src_b3, combined_key)
                .ok()
                .flatten()
        });
        if let Some(entry) = cached {
            valid_sources.push(case.source.clone());
            let mut case_rules = BTreeSet::new();
            acc.apply_entry(&entry, prod_prefix, &ctor_map, true, &mut case_rules);
            for &(t1, t2) in &entry.token_term_pairs_hit {
                case_rules.insert(format!("fmt_pair_idx::{t1}::{t2}"));
            }
            fmt_fired_rules.extend(case_rules.iter().cloned());
            per_case_rules
                .entry(case.id.clone())
                .or_default()
                .extend(case_rules);
            if (fmt_property_cases.contains(&case.id)
                || (!entry.unchanged && mutant_corpus.len() < 48))
                && let Ok(canon) = backend.format_plain(&case.source)
            {
                mutant_corpus.push((case.id.clone(), case.source.clone(), canon));
            }
            for leg_key in &matching_legs {
                case.legs.insert(
                    (*leg_key).to_owned(),
                    LegCell::from_verdict(
                        &LegVerdict::Agree,
                        Some(format!("ok:blake3:{}", entry.formatted_blake3)),
                    ),
                );
            }
            continue;
        }

        let mut case_lr_hits = BTreeSet::new();
        let Some(res) = backend.try_format_detailed(&case.source, &mut case_lr_hits) else {
            let cell = formatter_parse_failure_cell(case, observed.get(&case.id));
            for leg_key in &matching_legs {
                case.legs.insert((*leg_key).to_owned(), cell.clone());
            }
            continue;
        };
        match res {
            Ok(det) => {
                valid_sources.push(case.source.clone());
                let entry = Fmt2dAccumulator::from_parts(
                    combined_key,
                    &det.formatted,
                    det.unchanged,
                    &det.coverage,
                    det.has_lints,
                    case_lr_hits,
                );
                let mut case_rules = BTreeSet::new();
                acc.apply_entry(&entry, prod_prefix, &ctor_map, true, &mut case_rules);
                for &(t1, t2) in &entry.token_term_pairs_hit {
                    case_rules.insert(format!("fmt_pair_idx::{t1}::{t2}"));
                }
                fmt_fired_rules.extend(case_rules.iter().cloned());
                per_case_rules
                    .entry(case.id.clone())
                    .or_default()
                    .extend(case_rules);
                if fmt_property_cases.contains(&case.id)
                    || (!det.unchanged && mutant_corpus.len() < 48)
                {
                    mutant_corpus.push((case.id.clone(), case.source.clone(), det.formatted));
                }
                if let Some(c) = cache {
                    let _ = entry.store(c, fmt_tc, &cache_id, &src_b3);
                }
                for leg_key in &matching_legs {
                    case.legs.insert(
                        (*leg_key).to_owned(),
                        LegCell::from_verdict(
                            &LegVerdict::Agree,
                            Some(format!("ok:blake3:{}", entry.formatted_blake3)),
                        ),
                    );
                }
            }
            Err(err) => {
                case.parity_ok = false;
                for leg_key in &matching_legs {
                    case.legs.insert(
                        (*leg_key).to_owned(),
                        LegCell::from_verdict(
                            &LegVerdict::Disagree {
                                expected: CanonicalOutcome::Finished {
                                    value: backend.expected_leg_tag().to_owned(),
                                },
                                actual: CanonicalOutcome::Error {
                                    message: err.clone(),
                                },
                            },
                            Some(format!("err:{err}")),
                        ),
                    );
                }
            }
        }
    }

    // For `kayo-lang`, fold the spec's own `.kayo` files (e.g. `spec/syntax.kayo`) and multi-file
    // corpus project sources (which exercise bare/selective `import` syntax) into production,
    // directive, LR conflict, and token-pair coverage (leaving 2D trivia/merge hazards strictly
    // owned by the fmt corpus).
    if let FmtAuditBackend::KayoLang { spec_root } = backend {
        let mut extra_paths = kayo_files_in(spec_root)?;
        if let Some(projects_root) = spec_root.parent().map(|p| p.join("corpus/projects")) {
            for dir in project_dirs(&projects_root)? {
                extra_paths.extend(kayo_files_in(&dir)?);
            }
        }
        extra_paths.sort();
        for sp in extra_paths {
            let src = std::fs::read_to_string(&sp).map_err(|err| LangError::Io {
                context: format!("reading fmt-audit source `{}`", sp.display()),
                detail: err.to_string(),
            })?;
            let src_b3 = super::review::blake3_hex(&src);
            let cache_id = format!("kayo-fmt-2d-spec::{}", sp.to_string_lossy());
            if let Some(entry) = cache.and_then(|c| {
                Fmt2dCacheEntry::lookup(c, fmt_tc, &cache_id, &src_b3, combined_key)
                    .ok()
                    .flatten()
            }) {
                acc.apply_entry(&entry, prod_prefix, &ctor_map, false, fmt_fired_rules);
                continue;
            }
            let mut sp_lr_hits = BTreeSet::new();
            let det = match backend.try_format_detailed(&src, &mut sp_lr_hits) {
                Some(Ok(det)) => det,
                Some(Err(err)) => {
                    return Err(LangError::Backend {
                        backend: "fmt-audit",
                        detail: format!(
                            "`{}` failed the kayo-lang formatter oracle: {err}",
                            sp.display()
                        ),
                    });
                }
                None => {
                    return Err(LangError::Backend {
                        backend: "fmt-audit",
                        detail: format!("`{}` does not parse as kayo-lang", sp.display()),
                    });
                }
            };
            let entry = Fmt2dAccumulator::from_parts(
                combined_key,
                &det.formatted,
                det.unchanged,
                &det.coverage,
                det.has_lints,
                sp_lr_hits,
            );
            acc.apply_entry(&entry, prod_prefix, &ctor_map, false, fmt_fired_rules);
            if let Some(c) = cache {
                let _ = entry.store(c, fmt_tc, &cache_id, &src_b3);
            }
        }
    }

    let all_prods = backend.production_labels();
    let missing_constructs: Vec<String> = all_prods
        .iter()
        .filter(|p| !acc.prods_hit_any.contains(*p))
        .cloned()
        .collect();
    let all_dirs = backend.directive_keys();
    let missing_slots: Vec<String> = all_dirs
        .iter()
        .filter(|d| !acc.dirs_hit.contains(*d))
        .cloned()
        .collect();
    let (pairs_total, missing_pairs) =
        backend.spacing_pairs_total_and_missing(&acc.term_pairs_hit, fmt_fired_rules);
    let all_lints = backend.applicable_lint_rules();
    let mut missing_lint_checks = Vec::new();
    for &rule in &all_lints {
        if !acc.lint_pos_rules.contains(rule.code()) {
            missing_lint_checks.push(format!("positive:{}", rule.code()));
        }
        if !acc.lint_neg_exemptions.contains(rule.code()) {
            missing_lint_checks.push(format!("negative-exemption:{}", rule.code()));
        }
    }
    let applicable_mutants = backend.applicable_mutants();
    let mut survived_mutants = Vec::new();
    for &m in &applicable_mutants {
        let mut killed = false;
        for (cid, src, canon) in &mutant_corpus {
            let kills = match backend.format_with_mutant(src, m) {
                Err(_) => true,
                Ok(out) => out != *canon,
            };
            if kills {
                killed = true;
                per_case_rules
                    .entry(cid.clone())
                    .or_default()
                    .insert(format!("fmt_mutant::{}", m.id()));
            }
        }
        if !killed {
            survived_mutants.push(m.id().to_owned());
        }
    }
    let all_trivia_shapes = backend.applicable_trivia_shapes();
    let missing_trivia_shapes: Vec<String> = all_trivia_shapes
        .iter()
        .filter(|sh| !acc.trivia_shapes_hit.contains(sh))
        .map(|sh| sh.name().to_owned())
        .collect();
    let all_dir_trivia = backend.directive_trivia_pairs();
    let missing_directive_trivia: Vec<String> = all_dir_trivia
        .iter()
        .filter(|pair| !acc.directive_trivia_hits.contains(pair))
        .map(|(dk, sh)| format!("fmt_2d::{}::{}", dk.name(), sh.name()))
        .collect();
    let all_lr_conflicts = backend.positive_resolved_conflicts();
    let missing_lr_conflicts: Vec<String> = all_lr_conflicts
        .iter()
        .filter(|k| !acc.lr_conflicts_hit.contains(*k))
        .cloned()
        .collect();
    let missing_lr_set: BTreeSet<String> = missing_lr_conflicts.iter().cloned().collect();
    let lr_conflict_skeletons = backend.lr_conflict_skeletons(&missing_lr_set);
    let all_merge_hazards = backend.formable_merge_hazards();
    let missing_merge_hazards: Vec<String> = all_merge_hazards
        .iter()
        .filter(|h| !acc.merge_hazards_hit.contains(*h))
        .cloned()
        .collect();
    let meta_suite = backend.run_metamorphic_suite(&valid_sources);
    Ok(FmtCompletenessSummary {
        mode: backend.mode_name(),
        dirty_transform_cases: acc.dirty_transform_cases,
        constructs_hit: all_prods.len().saturating_sub(missing_constructs.len()),
        constructs_total: all_prods.len(),
        missing_constructs,
        slots_hit: all_dirs.len().saturating_sub(missing_slots.len()),
        slots_total: all_dirs.len(),
        missing_slots,
        pairs_hit: pairs_total.saturating_sub(missing_pairs.len()),
        pairs_total,
        missing_pairs,
        lint_checks_passed: (all_lints.len() * 2).saturating_sub(missing_lint_checks.len()),
        lint_checks_total: all_lints.len() * 2,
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
        metamorphic_inconclusive: meta_suite.inconclusive(),
    })
}

/// Leg cell for a case the formatter could not parse.
///
/// The formatter agrees with a subject that refused the source before running it. A subject that ran
/// the source accepted it, so the formatter rejecting it is a disagreement. A subject without a
/// result decides nothing.
fn formatter_parse_failure_cell(
    case: &mut CaseAuditEntry,
    observed: Option<&ProjectedOutcome>,
) -> LegCell {
    let rejected = CanonicalOutcome::Refused {
        code: "parse-error".to_owned(),
        phase: RefusalPhase::Static,
    };
    match observed {
        // A specification that returns its refusal states no phase.
        Some(ProjectedOutcome::Refused {
            phase: Some(RefusalPhase::Static) | None,
            ..
        }) => LegCell::from_verdict(
            &LegVerdict::StaticRefusalAgree,
            Some("refused:static:parse-error".to_owned()),
        ),
        Some(
            accepted @ (ProjectedOutcome::Finished { .. }
            | ProjectedOutcome::Refused {
                phase: Some(RefusalPhase::Runtime),
                ..
            }),
        ) => {
            case.parity_ok = false;
            LegCell::from_verdict(
                &LegVerdict::Disagree {
                    expected: accepted.to_canonical(),
                    actual: rejected,
                },
                Some("err:formatter rejected a source the subject accepted".to_owned()),
            )
        }
        Some(ProjectedOutcome::Incomplete { .. }) | None => {
            case.parity_ok = false;
            LegCell::from_verdict(
                &LegVerdict::Incomplete {
                    reason: "formatter rejected a source without a subject result".to_owned(),
                },
                None,
            )
        }
    }
}

fn listing_error(dir: &Path, err: &std::io::Error) -> LangError {
    LangError::Io {
        context: format!("listing fmt-audit sources in `{}`", dir.display()),
        detail: err.to_string(),
    }
}

/// `.kayo` files directly under `dir`; every I/O error is returned.
fn kayo_files_in(dir: &Path) -> Result<Vec<std::path::PathBuf>, LangError> {
    let mut files = Vec::new();
    for entry in std::fs::read_dir(dir).map_err(|e| listing_error(dir, &e))? {
        let path = entry.map_err(|e| listing_error(dir, &e))?.path();
        if path
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("kayo"))
        {
            files.push(path);
        }
    }
    Ok(files)
}

/// Sub-directories of `corpus/projects`; an absent projects root has none, every other I/O error
/// is returned.
fn project_dirs(projects_root: &Path) -> Result<Vec<std::path::PathBuf>, LangError> {
    let entries = match std::fs::read_dir(projects_root) {
        Ok(entries) => entries,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(err) => return Err(listing_error(projects_root, &err)),
    };
    let mut dirs = Vec::new();
    for entry in entries {
        let path = entry.map_err(|e| listing_error(projects_root, &e))?.path();
        if std::fs::metadata(&path)
            .map_err(|e| listing_error(&path, &e))?
            .is_dir()
        {
            dirs.push(path);
        }
    }
    Ok(dirs)
}

fn qualify_missing_vec(prefix: &str, items: Vec<String>) -> Vec<String> {
    items
        .into_iter()
        .map(|item| {
            if item
                .strip_prefix(prefix)
                .is_some_and(|rest| rest.starts_with("::"))
            {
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
    let already_multi = into.mode.contains('+');
    let has_other_mode = into.mode.split('+').any(|m| m == other.mode);
    let distinct_merge = already_multi || !has_other_mode;
    if distinct_merge && !already_multi {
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
    if !has_other_mode {
        into.mode.push('+');
        into.mode.push_str(&other.mode);
    }
    let q = |items: Vec<String>| {
        if distinct_merge {
            qualify_missing_vec(&op, items)
        } else {
            items
        }
    };
    into.dirty_transform_cases += other.dirty_transform_cases;
    into.constructs_hit += other.constructs_hit;
    into.constructs_total += other.constructs_total;
    into.missing_constructs.extend(q(other.missing_constructs));
    into.slots_hit += other.slots_hit;
    into.slots_total += other.slots_total;
    into.missing_slots.extend(q(other.missing_slots));
    into.pairs_hit += other.pairs_hit;
    into.pairs_total += other.pairs_total;
    into.missing_pairs.extend(q(other.missing_pairs));
    into.lint_checks_passed += other.lint_checks_passed;
    into.lint_checks_total += other.lint_checks_total;
    into.missing_lint_checks
        .extend(q(other.missing_lint_checks));
    into.mutants_killed += other.mutants_killed;
    into.mutants_total += other.mutants_total;
    into.survived_mutants.extend(q(other.survived_mutants));
    into.trivia_shapes_hit += other.trivia_shapes_hit;
    into.trivia_shapes_total += other.trivia_shapes_total;
    into.missing_trivia_shapes
        .extend(q(other.missing_trivia_shapes));
    into.directive_trivia_hit += other.directive_trivia_hit;
    into.directive_trivia_total += other.directive_trivia_total;
    into.missing_directive_trivia
        .extend(q(other.missing_directive_trivia));
    into.lr_conflicts_hit += other.lr_conflicts_hit;
    into.lr_conflicts_total += other.lr_conflicts_total;
    into.missing_lr_conflicts
        .extend(q(other.missing_lr_conflicts));
    into.lr_conflict_skeletons
        .extend(other.lr_conflict_skeletons.into_iter().map(|(k, v)| {
            if distinct_merge {
                (format!("{op}::{k}"), v)
            } else {
                (k, v)
            }
        }));
    into.merge_hazards_hit += other.merge_hazards_hit;
    into.merge_hazards_total += other.merge_hazards_total;
    into.missing_merge_hazards
        .extend(q(other.missing_merge_hazards));
    into.metamorphic_passed += other.metamorphic_passed;
    into.metamorphic_total += other.metamorphic_total;
    into.metamorphic_failures.extend(other.metamorphic_failures);
    into.metamorphic_inconclusive
        .extend(other.metamorphic_inconclusive);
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

    let multi_modes: Vec<&str> = if fc.mode.contains('+') {
        fc.mode.split('+').collect()
    } else {
        Vec::new()
    };
    let matches_mode_scope = |key: &str| {
        if multi_modes.is_empty() {
            true
        } else {
            multi_modes
                .iter()
                .any(|m| key.strip_prefix(*m).is_some_and(|r| r.starts_with("::")))
        }
    };

    for rule in fmt_fired_rules {
        if let Some(sh) = rule.strip_prefix("fmt_trivia::") {
            if matches_mode_scope(sh) {
                let id = format!("fmt-trivia:{sh}");
                universe.insert(id.clone());
                hits.insert(id);
            }
        } else if rule.starts_with("fmt_2d::") {
            if multi_modes.is_empty() {
                universe.insert(rule.clone());
                hits.insert(rule.clone());
            }
        } else if rule.contains("::fmt_2d::") {
            if matches_mode_scope(rule) {
                universe.insert(rule.clone());
                hits.insert(rule.clone());
            }
        } else if let Some(lr) = rule.strip_prefix("fmt_lr_conflict::") {
            if matches_mode_scope(lr) {
                let id = format!("fmt-lr:{lr}");
                universe.insert(id.clone());
                hits.insert(id);
            }
        } else if let Some(mh) = rule.strip_prefix("fmt_hazard::") {
            if matches_mode_scope(mh) {
                let id = format!("fmt-hazard:{mh}");
                universe.insert(id.clone());
                hits.insert(id);
            }
        } else if let Some(c) = rule
            .strip_prefix("fmt::")
            .or_else(|| rule.strip_prefix("fmt_prod::"))
        {
            if matches_mode_scope(c) {
                let id = format!("fmt-construct:{c}");
                universe.insert(id.clone());
                hits.insert(id);
            }
        } else if let Some(s) = rule.strip_prefix("fmt_dir::") {
            if matches_mode_scope(s) {
                let id = format!("fmt-slot:{s}");
                universe.insert(id.clone());
                hits.insert(id);
            }
        } else if let Some(p) = rule.strip_prefix("fmt_pair::")
            && matches_mode_scope(p)
        {
            let id = format!("fmt-pair:{p}");
            universe.insert(id.clone());
            hits.insert(id);
        }
    }

    (universe, hits)
}

#[cfg(test)]
mod tests {
    use super::super::LegCellStatus;
    use super::super::review::{CaseReviewInfo, CaseReviewStatus};
    use super::*;

    fn blank_case() -> CaseAuditEntry {
        CaseAuditEntry {
            id: "c".to_owned(),
            path: "c.kayo".to_owned(),
            group_key: "corpus".to_owned(),
            group_label: "Corpus".to_owned(),
            description: String::new(),
            outcome_kind: String::new(),
            outcome_summary: String::new(),
            legs: BTreeMap::new(),
            parity_ok: true,
            mutants_killed: Vec::new(),
            mutants_survived: Vec::new(),
            rule_hits: BTreeMap::new(),
            review: CaseReviewInfo {
                blake3: String::new(),
                short_hash: String::new(),
                status: CaseReviewStatus::Approved,
                approved_commit: None,
                reviewer: None,
                reason: None,
                added_lines: 0,
                removed_lines: 0,
                diff: None,
                outcome_drifted: false,
            },
            source: String::new(),
        }
    }

    #[test]
    fn formatter_parse_failure_on_an_accepted_case_is_a_disagreement() {
        let refused = |phase| ProjectedOutcome::Refused {
            code: "x".to_owned(),
            phase,
        };
        let finished = ProjectedOutcome::Finished {
            value: "ok:1".to_owned(),
        };
        let incomplete = ProjectedOutcome::Incomplete {
            reason: "timeout".to_owned(),
        };
        let runtime = refused(Some(RefusalPhase::Runtime));
        let cell = |observed: Option<&ProjectedOutcome>| {
            let mut case = blank_case();
            let status = formatter_parse_failure_cell(&mut case, observed).status;
            (status, case.parity_ok)
        };
        assert_eq!(cell(Some(&finished)), (LegCellStatus::Disagree, false));
        assert_eq!(cell(Some(&runtime)), (LegCellStatus::Disagree, false));
        for phase in [Some(RefusalPhase::Static), None] {
            assert_eq!(
                cell(Some(&refused(phase))),
                (LegCellStatus::StaticRefusalAgree, true)
            );
        }
        assert_eq!(cell(Some(&incomplete)), (LegCellStatus::Incomplete, false));
        assert_eq!(cell(None), (LegCellStatus::Incomplete, false));
    }

    #[test]
    fn fmt_source_listing_propagates_io_errors() {
        let dir = tempfile::tempdir().expect("tempdir");
        let missing = dir.path().join("missing");
        assert!(matches!(kayo_files_in(&missing), Err(LangError::Io { .. })));
        assert!(project_dirs(&missing).expect("absent projects root").is_empty());

        std::fs::write(dir.path().join("a.kayo"), "").expect("write");
        std::fs::write(dir.path().join("b.txt"), "").expect("write");
        std::fs::create_dir(dir.path().join("proj")).expect("mkdir");
        assert_eq!(
            kayo_files_in(dir.path()).expect("list"),
            [dir.path().join("a.kayo")]
        );
        assert_eq!(
            project_dirs(dir.path()).expect("dirs"),
            [dir.path().join("proj")]
        );

        let file = dir.path().join("a.kayo");
        assert!(matches!(project_dirs(&file), Err(LangError::Io { .. })));
    }

    fn munch_guard_applies(spec: &str) -> bool {
        let core = crate::lang::elaborate_spec(spec).expect("elaborate grammar");
        let kinds = FmtAuditBackend::Generic(&core.grammars[0]).applicable_mutants();
        assert!(kinds.contains(&GenericFmtMutantKind::DropTrailingComment));
        assert!(kinds.contains(&GenericFmtMutantKind::BreakTightPair));
        kinds.contains(&GenericFmtMutantKind::DropMaximalMunchGuard)
    }

    #[test]
    fn munch_guard_mutant_applies_to_literal_merge_hazard() {
        let spec = r#"
enum M { Two(Str), Or(Str) }
tokens MLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] LineComment = "//[^\n]*",
    Ident: Str = "[a-z]+",
}
grammar MergeG: MLex <-> M {
    M {
        "|" "|" Ident(a) <-> M::Two(a);
        "||" Ident(a) <-> M::Or(a);
    }
    format {
        tight M::Two;
    }
}
"#;
        assert!(munch_guard_applies(spec));
        let core = crate::lang::elaborate_spec(spec).expect("elaborate MergeG");
        let backend = FmtAuditBackend::Generic(&core.grammars[0]);
        let canon = backend.format_plain("| | foo\n").expect("canonical format");
        let mutated =
            backend.format_with_mutant("| | foo\n", GenericFmtMutantKind::DropMaximalMunchGuard);
        assert!(mutated.is_err() || mutated.is_ok_and(|out| out != canon));
    }

    #[test]
    fn munch_guard_mutant_applies_when_tokens_spell_a_comment_opener() {
        assert!(munch_guard_applies(
            r#"
enum S { Two(Str) }
tokens SLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] LineComment = "//[^\n]*",
    Ident: Str = "[a-z]+",
}
grammar SlashG: SLex <-> S {
    S {
        "/" "/" Ident(a) <-> S::Two(a);
    }
    format {
        tight S::Two;
    }
}
"#
        ));
    }

    #[test]
    fn munch_guard_mutant_skips_comment_only_hazards() {
        let spec = r#"
enum K { App(Str, KList) }
enum KList { Nil, Cons(K, KList) }
tokens KLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] LineComment = "//[^\n]*",
    #[skip] BlockComment = "/\\*([^*]|\\*+[^*/])*\\*+/",
    Ident: Str = "[a-z]+",
}
grammar KoreLike: KLex <-> K {
    K {
        Ident(f) "(" ks:KList ")" <-> K::App(f, ks);
    }
    KList {
        <-> KList::Nil;
        k:K rest:KList <-> KList::Cons(k, rest);
    }
    format {
        tight_inside "(" ")";
        tight_before "(";
    }
}
"#;
        let core = crate::lang::elaborate_spec(spec).expect("elaborate KoreLike");
        assert_eq!(
            crate::lang::fmt::generic::grammar_formable_merge_hazards(&core.grammars[0]),
            ["/*", "//"]
        );
        assert!(!munch_guard_applies(spec));
    }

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

    #[test]
    fn merge_fmt_completeness_prefix_mode_names_do_not_collide_or_drop_hits() {
        let mut merged = FmtCompletenessSummary {
            mode: "grammar:ExprFull".to_owned(),
            missing_lr_conflicts: vec!["lr_conflict::A".to_owned()],
            ..FmtCompletenessSummary::default()
        };
        merge_fmt_completeness(
            &mut merged,
            FmtCompletenessSummary {
                mode: "grammar:Expr".to_owned(),
                missing_lr_conflicts: vec!["lr_conflict::B".to_owned()],
                ..FmtCompletenessSummary::default()
            },
        );
        merge_fmt_completeness(
            &mut merged,
            FmtCompletenessSummary {
                mode: "grammar:G3".to_owned(),
                missing_lr_conflicts: vec!["lr_conflict::C".to_owned()],
                ..FmtCompletenessSummary::default()
            },
        );
        assert_eq!(merged.mode, "grammar:ExprFull+grammar:Expr+grammar:G3");
        assert_eq!(
            merged.missing_lr_conflicts,
            vec![
                "grammar:ExprFull::lr_conflict::A".to_owned(),
                "grammar:Expr::lr_conflict::B".to_owned(),
                "grammar:G3::lr_conflict::C".to_owned(),
            ]
        );
        let fired: BTreeSet<String> = [
            "fmt_lr_conflict::lr_conflict::Hit".to_owned(),
            "fmt_lr_conflict::grammar:Expr::lr_conflict::Hit".to_owned(),
            "grammar:Expr::fmt_2d::block::own_line_comment".to_owned(),
        ]
        .into_iter()
        .collect();
        let (u, h) = fmt_obligation_universe_and_hits(&merged, &fired);
        assert!(h.contains("fmt-lr:grammar:Expr::lr_conflict::Hit"));
        assert!(h.contains("grammar:Expr::fmt_2d::block::own_line_comment"));
        assert!(!u.contains("fmt-lr:lr_conflict::Hit"));
    }
}
