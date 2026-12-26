#![forbid(unsafe_code)]
//! Real-corpus incremental patching benchmark and digest parity verification against `kore.k` and
//! `MUTATIONS.toml`.

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::time::{Duration, Instant};

use kayo_k_frontend::bundle::NullTelemetrySink;
use kayo_k_frontend::{
    CompileOptions, CompiledWorkspace, PatchFallbackReason, PatchOutcome, RulePatch, SourceFile,
    load_sources_from_disk,
};
use kayo_kore::validate_definition;

fn kore_corpus_dir() -> PathBuf {
    std::env::var_os("KAYO_KORE_CORPUS_DIR").map_or_else(
        || {
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../../semantics/kore")
        },
        PathBuf::from,
    )
}

#[derive(Debug, Clone)]
struct MutationEdit {
    file: String,
    rule: Option<String>,
    find: String,
    replace: String,
}

#[derive(Debug, Clone)]
struct MutationEntry {
    id: String,
    edits: Vec<MutationEdit>,
    has_insert: bool,
}

enum TomlSection {
    None,
    Mutation,
    Edit,
    Insert,
}

fn parse_mutations_toml(input: &str) -> Vec<MutationEntry> {
    let bytes = input.as_bytes();
    let mut pos = 0_usize;
    let mut mutations: Vec<MutationEntry> = Vec::new();
    let mut section = TomlSection::None;

    while pos < bytes.len() {
        skip_ws_and_comments(bytes, &mut pos);
        if pos >= bytes.len() {
            break;
        }
        if bytes[pos] == b'[' {
            let line_end = find_line_end(bytes, pos);
            let header = input[pos..line_end].trim();
            pos = line_end;
            match header {
                "[[mutation]]" => {
                    mutations.push(MutationEntry {
                        id: String::new(),
                        edits: Vec::new(),
                        has_insert: false,
                    });
                    section = TomlSection::Mutation;
                }
                "[[mutation.edit]]" => {
                    if let Some(current) = mutations.last_mut() {
                        current.edits.push(MutationEdit {
                            file: String::new(),
                            rule: None,
                            find: String::new(),
                            replace: String::new(),
                        });
                    }
                    section = TomlSection::Edit;
                }
                "[[mutation.insert]]" => {
                    if let Some(current) = mutations.last_mut() {
                        current.has_insert = true;
                    }
                    section = TomlSection::Insert;
                }
                other => panic!("unexpected TOML section header: {other}"),
            }
            continue;
        }

        let key_start = pos;
        while pos < bytes.len()
            && (bytes[pos].is_ascii_alphanumeric() || matches!(bytes[pos], b'_' | b'-'))
        {
            pos += 1;
        }
        let key = &input[key_start..pos];
        assert!(!key.is_empty(), "expected key at byte offset {pos}");
        skip_inline_ws(bytes, &mut pos);
        assert!(
            pos < bytes.len() && bytes[pos] == b'=',
            "expected '=' after key '{key}' at byte offset {pos}"
        );
        pos += 1;
        skip_inline_ws(bytes, &mut pos);
        let value = parse_toml_string(input, &mut pos);

        if let Some(current) = mutations.last_mut() {
            match section {
                TomlSection::Mutation => {
                    if key == "id" {
                        current.id = value;
                    }
                }
                TomlSection::Edit => {
                    if let Some(edit) = current.edits.last_mut() {
                        match key {
                            "file" => edit.file = value,
                            "rule" => edit.rule = Some(value),
                            "find" => edit.find = value,
                            "replace" => edit.replace = value,
                            _ => {}
                        }
                    }
                }
                TomlSection::Insert | TomlSection::None => {}
            }
        }
    }

    mutations
}

fn skip_inline_ws(bytes: &[u8], pos: &mut usize) {
    while *pos < bytes.len() && matches!(bytes[*pos], b' ' | b'\t') {
        *pos += 1;
    }
}

fn skip_ws_and_comments(bytes: &[u8], pos: &mut usize) {
    loop {
        while *pos < bytes.len() && bytes[*pos].is_ascii_whitespace() {
            *pos += 1;
        }
        if *pos < bytes.len() && bytes[*pos] == b'#' {
            *pos = find_line_end(bytes, *pos);
        } else {
            break;
        }
    }
}

fn find_line_end(bytes: &[u8], mut pos: usize) -> usize {
    while pos < bytes.len() && bytes[pos] != b'\n' {
        pos += 1;
    }
    if pos < bytes.len() {
        pos += 1;
    }
    pos
}

fn parse_toml_string(input: &str, pos: &mut usize) -> String {
    let rest = &input[*pos..];
    if rest.starts_with("\"\"\"") {
        *pos += 3;
        skip_leading_newline(input.as_bytes(), pos);
        parse_basic_string(input, pos, true)
    } else if rest.starts_with("'''") {
        *pos += 3;
        skip_leading_newline(input.as_bytes(), pos);
        let start = *pos;
        let end_rel = input[*pos..]
            .find("'''")
            .expect("unterminated multiline literal string");
        let value = input[start..start + end_rel].to_owned();
        *pos += end_rel + 3;
        value
    } else if rest.starts_with('"') {
        *pos += 1;
        parse_basic_string(input, pos, false)
    } else if rest.starts_with('\'') {
        *pos += 1;
        let start = *pos;
        let end_rel = input[*pos..]
            .find('\'')
            .expect("unterminated literal string");
        let value = input[start..start + end_rel].to_owned();
        *pos += end_rel + 1;
        value
    } else {
        panic!(
            "unsupported TOML value starting with {:?} at offset {}",
            &rest[..rest.len().min(20)],
            *pos
        );
    }
}

fn skip_leading_newline(bytes: &[u8], pos: &mut usize) {
    if bytes[*pos..].starts_with(b"\r\n") {
        *pos += 2;
    } else if bytes[*pos..].starts_with(b"\n") {
        *pos += 1;
    }
}

fn parse_basic_string(input: &str, pos: &mut usize, multiline: bool) -> String {
    let bytes = input.as_bytes();
    let mut out = String::new();
    while *pos < bytes.len() {
        if multiline && bytes[*pos..].starts_with(b"\"\"\"") {
            *pos += 3;
            return out;
        }
        if !multiline && bytes[*pos] == b'"' {
            *pos += 1;
            return out;
        }
        if bytes[*pos] == b'\\' {
            *pos += 1;
            assert!(*pos < bytes.len(), "truncated escape sequence");
            match bytes[*pos] {
                b'n' => {
                    out.push('\n');
                    *pos += 1;
                }
                b'r' => {
                    out.push('\r');
                    *pos += 1;
                }
                b't' => {
                    out.push('\t');
                    *pos += 1;
                }
                b'\\' => {
                    out.push('\\');
                    *pos += 1;
                }
                b'"' => {
                    out.push('"');
                    *pos += 1;
                }
                b'b' => {
                    out.push('\u{0008}');
                    *pos += 1;
                }
                b'f' => {
                    out.push('\u{000C}');
                    *pos += 1;
                }
                b'u' => {
                    let hex = &input[*pos + 1..*pos + 5];
                    let cp = u32::from_str_radix(hex, 16).expect("valid \\uXXXX escape");
                    out.push(char::from_u32(cp).expect("valid unicode scalar"));
                    *pos += 5;
                }
                b'U' => {
                    let hex = &input[*pos + 1..*pos + 9];
                    let cp = u32::from_str_radix(hex, 16).expect("valid \\UXXXXXXXX escape");
                    out.push(char::from_u32(cp).expect("valid unicode scalar"));
                    *pos += 9;
                }
                b'\n' | b'\r' | b' ' | b'\t' if multiline => {
                    while *pos < bytes.len() && bytes[*pos].is_ascii_whitespace() {
                        *pos += 1;
                    }
                }
                other => panic!("unsupported TOML escape \\{}", other as char),
            }
        } else {
            let ch = input[*pos..].chars().next().expect("valid UTF-8 char");
            out.push(ch);
            *pos += ch.len_utf8();
        }
    }
    panic!("unterminated TOML basic string");
}

#[derive(Debug, Clone, Copy)]
struct RuleSpanEntry {
    sentence_index: u32,
    start: usize,
    end: usize,
    pad_start: usize,
    pad_end: usize,
}

enum MappedMutation {
    RulePatches {
        patches: Vec<RulePatch>,
        patched_source: String,
    },
    SourceLevelFallback {
        reason: &'static str,
    },
}

fn build_kore_rule_spans(workspace: &CompiledWorkspace, kore_src: &str) -> Vec<RuleSpanEntry> {
    let bytes = kore_src.as_bytes();
    let mut raw: Vec<(u32, usize, usize)> = workspace
        .lowered_sentences()
        .iter()
        .filter(|sent| sent.provenance.file_index == 0)
        .map(|sent| {
            (
                sent.provenance.sentence_index,
                sent.provenance.span.start as usize,
                sent.provenance.span.end as usize,
            )
        })
        .collect();
    raw.sort_unstable_by_key(|&(_, start, _)| start);

    let mut spans = Vec::with_capacity(raw.len());
    for (idx, &(sentence_index, start, end)) in raw.iter().enumerate() {
        let min_bound = if idx > 0 { raw[idx - 1].2 } else { 0 };
        let max_bound = if idx + 1 < raw.len() {
            raw[idx + 1].1
        } else {
            bytes.len()
        };

        let mut pad_start = start;
        while pad_start > min_bound && bytes[pad_start - 1].is_ascii_whitespace() {
            pad_start -= 1;
        }
        let mut pad_end = end;
        while pad_end < max_bound && bytes[pad_end].is_ascii_whitespace() {
            pad_end += 1;
        }

        spans.push(RuleSpanEntry {
            sentence_index,
            start,
            end,
            pad_start,
            pad_end,
        });
    }
    spans
}

fn find_containing_rule(spans: &[RuleSpanEntry], start: usize, end: usize) -> Option<RuleSpanEntry> {
    let idx = spans.partition_point(|entry| entry.pad_start <= start);
    if idx == 0 {
        return None;
    }
    let candidate = spans[idx - 1];
    if start >= candidate.pad_start
        && end <= candidate.pad_end
        && start < candidate.end
        && end > candidate.start
    {
        Some(candidate)
    } else {
        None
    }
}

struct RuleEditBucket<'a> {
    entry: RuleSpanEntry,
    edits: Vec<(usize, usize, &'a str)>,
}

fn locate_edit_span(
    mutation_id: &str,
    edit: &MutationEdit,
    kore_src: &str,
    workspace: &CompiledWorkspace,
) -> (usize, usize) {
    assert_eq!(edit.file, "kore.k", "unexpected target file {}", edit.file);
    if let Some(rule_label) = &edit.rule {
        let sent = workspace
            .lowered_sentences()
            .iter()
            .find(|s| {
                s.provenance.file_index == 0
                    && s.provenance.label.as_deref() == Some(rule_label.as_str())
            })
            .unwrap_or_else(|| {
                panic!("mutation {mutation_id} references unknown rule label '{rule_label}'")
            });
        let r_start = sent.provenance.span.start as usize;
        let r_end = sent.provenance.span.end as usize;
        let matches: Vec<(usize, &str)> = kore_src[r_start..r_end]
            .match_indices(&edit.find)
            .collect();
        assert_eq!(
            matches.len(),
            1,
            "mutation {mutation_id} rule '{rule_label}' expected 1 match for find, got {}",
            matches.len()
        );
        let rel_start = matches[0].0;
        (r_start + rel_start, r_start + rel_start + edit.find.len())
    } else {
        let matches: Vec<(usize, &str)> = kore_src.match_indices(&edit.find).collect();
        assert_eq!(
            matches.len(),
            1,
            "mutation {mutation_id} expected 1 global match for find, got {}",
            matches.len()
        );
        let m_start = matches[0].0;
        (m_start, m_start + edit.find.len())
    }
}

fn apply_sorted_edits(source: &str, edits: &[(usize, usize, &str)], mutation_id: &str) -> String {
    let mut rebuilt = String::with_capacity(source.len());
    let mut cursor = 0_usize;
    for &(start, end, repl) in edits {
        assert!(start >= cursor, "overlapping edits in mutation {mutation_id}");
        rebuilt.push_str(&source[cursor..start]);
        rebuilt.push_str(repl);
        cursor = end;
    }
    rebuilt.push_str(&source[cursor..]);
    rebuilt
}

fn map_mutation_to_rule_patches(
    mutation: &MutationEntry,
    kore_src: &str,
    workspace: &CompiledWorkspace,
    rule_spans: &[RuleSpanEntry],
) -> MappedMutation {
    if mutation.has_insert || mutation.edits.is_empty() {
        return MappedMutation::SourceLevelFallback {
            reason: "insert_new_declarations_or_rules",
        };
    }

    let mut per_rule_edits: BTreeMap<u32, RuleEditBucket<'_>> = BTreeMap::new();
    let mut global_edits: Vec<(usize, usize, &str)> = Vec::with_capacity(mutation.edits.len());

    for edit in &mutation.edits {
        let (abs_start, abs_end) = locate_edit_span(&mutation.id, edit, kore_src, workspace);
        global_edits.push((abs_start, abs_end, edit.replace.as_str()));

        let Some(rule_entry) = find_containing_rule(rule_spans, abs_start, abs_end) else {
            return MappedMutation::SourceLevelFallback {
                reason: "edit_outside_or_spanning_rule_span",
            };
        };

        per_rule_edits
            .entry(rule_entry.sentence_index)
            .or_insert_with(|| RuleEditBucket {
                entry: rule_entry,
                edits: Vec::new(),
            })
            .edits
            .push((
                abs_start - rule_entry.pad_start,
                abs_end - rule_entry.pad_start,
                edit.replace.as_str(),
            ));
    }

    let mut patches = Vec::with_capacity(per_rule_edits.len());
    for (sentence_index, mut bucket) in per_rule_edits {
        bucket.edits.sort_unstable_by_key(|&(s, _, _)| s);
        let orig_rule = &kore_src[bucket.entry.pad_start..bucket.entry.pad_end];
        let rebuilt = apply_sorted_edits(orig_rule, &bucket.edits, &mutation.id);
        patches.push(RulePatch {
            sentence_index,
            replacement_source: rebuilt,
        });
    }

    global_edits.sort_unstable_by_key(|&(s, _, _)| s);
    let patched_source = apply_sorted_edits(kore_src, &global_edits, &mutation.id);

    MappedMutation::RulePatches {
        patches,
        patched_source,
    }
}

fn format_ms(d: Duration) -> String {
    format!("{:.3} ms", d.as_secs_f64() * 1_000.0)
}

fn percentile(sorted: &[Duration], pct: f64) -> Duration {
    assert!(!sorted.is_empty());
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        clippy::cast_precision_loss,
        reason = "percentile index computation over non-empty benchmark timings"
    )]
    let idx = (((sorted.len() - 1) as f64) * pct).round() as usize;
    sorted[idx.min(sorted.len() - 1)]
}

struct ParityCase {
    category: &'static str,
    id: String,
    patches: Vec<RulePatch>,
    patched_source: String,
}

struct SweepReport {
    incremental_ok: usize,
    total_reemitted: usize,
    single_rule_latencies: Vec<Duration>,
    all_applied_latencies: Vec<Duration>,
    fallback_reasons: BTreeMap<String, usize>,
    fallback_samples: BTreeMap<String, Vec<String>>,
    patch_errors: Vec<(String, String)>,
    parity_cases: Vec<ParityCase>,
    sweep_elapsed: Duration,
}

#[derive(Default)]
struct ParityCollector {
    non_owise_no_sibling: Vec<ParityCase>,
    non_owise_with_sibling: Vec<ParityCase>,
    owise: Vec<ParityCase>,
    multi_rule: Vec<ParityCase>,
}

impl ParityCollector {
    fn maybe_push(
        &mut self,
        mutation_id: &str,
        patches: Vec<RulePatch>,
        patched_source: String,
        is_owise_target: bool,
        reemitted_sentences: usize,
    ) {
        let is_single_rule = patches.len() == 1;
        let (bucket, category, limit) = if !is_single_rule {
            (&mut self.multi_rule, "multi-rule", 2)
        } else if is_owise_target {
            (&mut self.owise, "owise-rule", 3)
        } else if reemitted_sentences > 1 {
            (
                &mut self.non_owise_with_sibling,
                "non-owise-with-owise-sibling",
                3,
            )
        } else {
            (&mut self.non_owise_no_sibling, "non-owise-no-sibling", 2)
        };
        if bucket.len() < limit {
            bucket.push(ParityCase {
                category,
                id: mutation_id.to_owned(),
                patches,
                patched_source,
            });
        }
    }

    fn into_vec(self) -> Vec<ParityCase> {
        let mut out = Vec::new();
        out.extend(self.non_owise_no_sibling);
        out.extend(self.non_owise_with_sibling);
        out.extend(self.owise);
        out.extend(self.multi_rule);
        out
    }
}

fn run_mutation_sweep(
    mutations: &[MutationEntry],
    kore_src: &str,
    workspace: &CompiledWorkspace,
    rule_spans: &[RuleSpanEntry],
) -> SweepReport {
    let mut incremental_ok = 0_usize;
    let mut single_rule_latencies: Vec<Duration> = Vec::new();
    let mut all_applied_latencies: Vec<Duration> = Vec::new();
    let mut fallback_reasons: BTreeMap<String, usize> = BTreeMap::new();
    let mut fallback_samples: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut patch_errors: Vec<(String, String)> = Vec::new();
    let mut total_reemitted = 0_usize;
    let mut parity = ParityCollector::default();

    let t_all = Instant::now();
    for mutation in mutations {
        match map_mutation_to_rule_patches(mutation, kore_src, workspace, rule_spans) {
            MappedMutation::SourceLevelFallback { reason } => {
                record_fallback(
                    &mut fallback_reasons,
                    &mut fallback_samples,
                    format!("SourceLevel({reason})"),
                    &mutation.id,
                );
            }
            MappedMutation::RulePatches {
                patches,
                patched_source,
            } => {
                let is_single_rule = patches.len() == 1;
                let is_owise_target = patches.iter().any(|p| {
                    workspace
                        .lowered_sentences()
                        .iter()
                        .find(|s| s.provenance.sentence_index == p.sentence_index)
                        .is_some_and(|s| s.is_otherwise)
                });
                let t_patch = Instant::now();
                let res = workspace.patch_rules_to_workspace(&patches, &NullTelemetrySink);
                let elapsed = t_patch.elapsed();
                match res {
                    Ok((PatchOutcome::Applied { reemitted_sentences }, Some(_))) => {
                        incremental_ok += 1;
                        total_reemitted += reemitted_sentences;
                        all_applied_latencies.push(elapsed);
                        if is_single_rule {
                            single_rule_latencies.push(elapsed);
                        }
                        parity.maybe_push(
                            &mutation.id,
                            patches,
                            patched_source,
                            is_owise_target,
                            reemitted_sentences,
                        );
                    }
                    Ok((PatchOutcome::Applied { .. }, None)) => {
                        panic!("PatchOutcome::Applied returned None workspace for {}", mutation.id);
                    }
                    Ok((PatchOutcome::FallbackRequired(reason), _)) => {
                        record_fallback(
                            &mut fallback_reasons,
                            &mut fallback_samples,
                            format_fallback_reason(reason).to_owned(),
                            &mutation.id,
                        );
                    }
                    Err(err) => {
                        patch_errors.push((mutation.id.clone(), err.to_string()));
                    }
                }
            }
        }
    }
    let sweep_elapsed = t_all.elapsed();

    SweepReport {
        incremental_ok,
        total_reemitted,
        single_rule_latencies,
        all_applied_latencies,
        fallback_reasons,
        fallback_samples,
        patch_errors,
        parity_cases: parity.into_vec(),
        sweep_elapsed,
    }
}

fn record_fallback(
    counts: &mut BTreeMap<String, usize>,
    samples: &mut BTreeMap<String, Vec<String>>,
    key: String,
    mutation_id: &str,
) {
    *counts.entry(key.clone()).or_default() += 1;
    let bucket = samples.entry(key).or_default();
    if bucket.len() < 8 {
        bucket.push(mutation_id.to_owned());
    }
}

const fn format_fallback_reason(reason: PatchFallbackReason) -> &'static str {
    match reason {
        PatchFallbackReason::DeclarationChanged => "Fallback(DeclarationChanged)",
        PatchFallbackReason::MacroOrInitializerChanged => "Fallback(MacroOrInitializerChanged)",
        PatchFallbackReason::GlobalAttributeChanged => "Fallback(GlobalAttributeChanged)",
        PatchFallbackReason::SymbolPropertyWithdrawn => "Fallback(SymbolPropertyWithdrawn)",
    }
}

fn print_sweep_summary(total_mutants: usize, report: &mut SweepReport) {
    eprintln!(
        "Classification across {} mutants: incremental={}, fallback={}, errors={}",
        total_mutants,
        report.incremental_ok,
        total_mutants - report.incremental_ok - report.patch_errors.len(),
        report.patch_errors.len(),
    );
    for (reason, count) in &report.fallback_reasons {
        let samples = report
            .fallback_samples
            .get(reason)
            .map(Vec::as_slice)
            .unwrap_or_default();
        eprintln!("  {reason}: {count} (samples: {samples:?})");
    }
    if !report.patch_errors.is_empty() {
        eprintln!("Patch errors (showing up to 10):");
        for (id, err) in report.patch_errors.iter().take(10) {
            eprintln!("  {id}: {err}");
        }
    }

    let cold_first_latency = report.all_applied_latencies.first().copied();
    let mut warm_single_latencies: Vec<Duration> = report
        .single_rule_latencies
        .iter()
        .skip(1)
        .copied()
        .collect();
    report.single_rule_latencies.sort_unstable();
    warm_single_latencies.sort_unstable();
    report.all_applied_latencies.sort_unstable();
    let total_applied_sum: Duration = report.all_applied_latencies.iter().copied().sum();

    eprintln!(
        "Total sweep time (map + patch all {} mutants): {}",
        total_mutants,
        format_ms(report.sweep_elapsed)
    );
    eprintln!(
        "Total incremental patch_rules time ({} applied, {} sentences re-emitted): {}",
        report.incremental_ok,
        report.total_reemitted,
        format_ms(total_applied_sum)
    );
    if let Some(cold) = cold_first_latency {
        eprintln!(
            "Cold first patch_rules (includes lazy DefinitionDigestIndex build): {}",
            format_ms(cold)
        );
    }
    if !warm_single_latencies.is_empty() {
        eprintln!(
            "Warm single-rule patch_rules latency (n={}): min={}, median={}, p95={}, max={}",
            warm_single_latencies.len(),
            format_ms(warm_single_latencies[0]),
            format_ms(percentile(&warm_single_latencies, 0.50)),
            format_ms(percentile(&warm_single_latencies, 0.95)),
            format_ms(*warm_single_latencies.last().expect("non-empty")),
        );
    }
    if !report.single_rule_latencies.is_empty() {
        eprintln!(
            "All single-rule patch_rules latency (n={}): min={}, median={}, p95={}, max={}",
            report.single_rule_latencies.len(),
            format_ms(report.single_rule_latencies[0]),
            format_ms(percentile(&report.single_rule_latencies, 0.50)),
            format_ms(percentile(&report.single_rule_latencies, 0.95)),
            format_ms(*report.single_rule_latencies.last().expect("non-empty")),
        );
    }
    if !report.all_applied_latencies.is_empty() {
        eprintln!(
            "All-applied patch_rules latency (n={}): min={}, median={}, p95={}, max={}",
            report.all_applied_latencies.len(),
            format_ms(report.all_applied_latencies[0]),
            format_ms(percentile(&report.all_applied_latencies, 0.50)),
            format_ms(percentile(&report.all_applied_latencies, 0.95)),
            format_ms(*report.all_applied_latencies.last().expect("non-empty")),
        );
    }
}

fn verify_fresh_compile_parity(
    workspace: &CompiledWorkspace,
    baseline_sources: &[SourceFile],
    options: &CompileOptions,
    parity_cases: &[ParityCase],
) {
    eprintln!(
        "=== Fresh-Compile Digest & Validation Parity ({} representative real mutants) ===",
        parity_cases.len()
    );
    for case in parity_cases {
        let t_inc = Instant::now();
        let (outcome, patched_opt) = workspace
            .patch_rules_to_workspace(&case.patches, &NullTelemetrySink)
            .expect("incremental patch succeeds in parity check");
        let inc_elapsed = t_inc.elapsed();
        let patched_ws = patched_opt.expect("patched workspace present");
        validate_definition(patched_ws.definition())
            .unwrap_or_else(|err| panic!("patched KORE failed validation for {}: {err}", case.id));

        let mut fresh_sources: Vec<SourceFile> = baseline_sources.to_vec();
        fresh_sources[0].contents.clone_from(&case.patched_source);
        let t_fresh = Instant::now();
        let fresh_ws = CompiledWorkspace::compile_from_sources(
            &fresh_sources,
            options,
            &NullTelemetrySink,
        )
        .unwrap_or_else(|err| panic!("fresh compile failed for {}: {err}", case.id));
        let fresh_elapsed = t_fresh.elapsed();

        let digest_eq = patched_ws.definition_digest() == fresh_ws.definition_digest();
        let def_eq = patched_ws.definition() == fresh_ws.definition();
        let changed_from_baseline = patched_ws.definition_digest() != workspace.definition_digest();
        eprintln!(
            "  [{}] {}: outcome={outcome:?}, inc={}, fresh={}, digest_eq={digest_eq}, def_eq={def_eq}, changed={changed_from_baseline}",
            case.category,
            case.id,
            format_ms(inc_elapsed),
            format_ms(fresh_elapsed),
        );
        assert!(
            changed_from_baseline,
            "mutated definition digest should differ from baseline for {}",
            case.id
        );
        assert_eq!(
            patched_ws.definition(),
            fresh_ws.definition(),
            "patched KORE AST differed from fresh compile for {}",
            case.id
        );
        assert_eq!(
            patched_ws.definition_digest(),
            fresh_ws.definition_digest(),
            "patched BLAKE3 digest differed from fresh compile for {}",
            case.id
        );
    }
}

#[test]
#[ignore = "real kore.k x MUTATIONS.toml incremental patch speed and parity benchmark"]
fn kore_native_mutations_incremental_patch_benchmark_and_parity() {
    let corpus_dir = kore_corpus_dir();
    let options = CompileOptions {
        main_file: corpus_dir.join("kore.k"),
        main_module: "KORE-NATIVE".to_owned(),
        syntax_module: Some("KORE-NATIVE-SYNTAX".to_owned()),
        include_dirs: vec![corpus_dir.clone()],
        emit_standard_kore: false,
    };

    let baseline_sources =
        load_sources_from_disk(&options).expect("load kore.k and transitive requires");
    let kore_src = baseline_sources[0].contents.clone();

    let t_compile = Instant::now();
    let workspace =
        CompiledWorkspace::compile_from_sources(&baseline_sources, &options, &NullTelemetrySink)
            .expect("baseline kore.k compiles");
    let baseline_compile_elapsed = t_compile.elapsed();

    let mutations_toml =
        fs::read_to_string(corpus_dir.join("MUTATIONS.toml")).expect("read MUTATIONS.toml");
    let mutations = parse_mutations_toml(&mutations_toml);
    assert!(
        mutations.len() >= 1000,
        "expected full MUTATIONS.toml entries, got {}",
        mutations.len()
    );

    let rule_spans = build_kore_rule_spans(&workspace, &kore_src);
    eprintln!("=== M5-5 kore.k x MUTATIONS.toml Incremental Patch Benchmark ===");
    eprintln!(
        "Baseline compile: {} ({} lowered rules, {} total kore.k spans, {} total sentences)",
        format_ms(baseline_compile_elapsed),
        workspace.lowered_sentences().len(),
        rule_spans.len(),
        workspace.bundle().manifest.sentence_count,
    );

    let mut report = run_mutation_sweep(&mutations, &kore_src, &workspace, &rule_spans);
    print_sweep_summary(mutations.len(), &mut report);
    verify_fresh_compile_parity(&workspace, &baseline_sources, &options, &report.parity_cases);

    assert!(
        report.patch_errors.is_empty(),
        "expected zero patch errors on real MUTATIONS.toml, got {}",
        report.patch_errors.len()
    );
    let single_p95 = percentile(&report.single_rule_latencies, 0.95);
    assert!(
        single_p95 < Duration::from_millis(50),
        "B-03 speed gate violated: single-rule p95 latency {} >= 50 ms",
        format_ms(single_p95)
    );
}
