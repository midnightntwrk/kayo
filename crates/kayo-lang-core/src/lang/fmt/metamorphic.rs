#![forbid(unsafe_code)]
//! Universal metamorphic formatter verification operators.
//!
//! Exercises five grammar-agnostic properties over any compiled CST runtime & format policy:
//! 1. Prefix-truncation & token-deletion sweep (lossless CST + resilient formatter idempotence)
//! 2. Product-space trivia injection (comments, block comments, `fmt: off` own-line/trailing, CRLF)
//! 3. Declaration-isolation monotonicity (`fmt(A + "\n\n" + B)` preserves isolated `fmt(A)` and `fmt(B)`)
//! 4. `format_range` boundary sweep (bounds, char boundaries, `fmt: off` respect, broken files)
//! 5. Adversarial non-C synthetic DSL suite (`#`/`--` comments, `|`/`:`/`.` seps, non-C list names)

use crate::lang::cst::{GrammarCstResult, parse_grammar_cst_with_runtime};
use crate::lang::cst_runtime::CompiledGrammarRuntime;
use crate::lang::fmt::generic::{
    CompiledFormatPolicy, PF_EBNF_SEP, PF_STEERABLE, format_grammar_range,
    format_grammar_resilient, format_grammar_source, format_parsed_with_runtime,
    format_range_from_parsed, format_resilient_from_parsed,
};
use crate::lang::fmt::oracle::{
    check_comment_attachment_fidelity_arena, check_resilient_token_preservation_arena,
};
use crate::lang::syntax_tree::NodeId;

/// Result of running one universal metamorphic operator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MetamorphicOpResult {
    /// Stable operator identifier (e.g. `"metamorphic::prefix-deletion-sweep"`).
    pub id: &'static str,
    /// Number of synthetic probes executed.
    pub probes: usize,
    /// `None` on pass, or concise diagnostic of the first violation.
    pub failure: Option<String>,
}

/// Summary of all 5 universal metamorphic formatter operators.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct MetamorphicSuiteResult {
    /// Per-operator outcomes in deterministic order.
    pub results: Vec<MetamorphicOpResult>,
}

impl MetamorphicSuiteResult {
    /// Number of operators that passed.
    #[must_use]
    pub fn passed(&self) -> usize {
        self.results.iter().filter(|r| r.failure.is_none()).count()
    }

    /// Total number of operators executed.
    #[must_use]
    pub fn total(&self) -> usize {
        self.results.len()
    }

    /// Failure messages for all failing operators.
    #[must_use]
    pub fn failures(&self) -> Vec<String> {
        self.results
            .iter()
            .filter_map(|r| r.failure.as_ref().map(|f| format!("{}: {f}", r.id)))
            .collect()
    }
}

/// Runs all 5 universal metamorphic formatter operators against `(rt, policy)` and a corpus of
/// valid source strings (sorted deterministically by caller or internally).
#[must_use]
pub(crate) fn run_metamorphic_suite(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    corpus_sources: &[String],
) -> MetamorphicSuiteResult {
    let mut sample: Vec<&str> = corpus_sources
        .iter()
        .map(String::as_str)
        .filter(|s| !s.trim().is_empty() && s.len() <= 16_384)
        .collect();
    sample.sort_unstable();
    sample.dedup();
    // Pick up to 8 evenly-spaced deterministic representatives so runtime stays <50ms.
    let picked = select_deterministic(&sample, 8);

    let results = vec![
        op_prefix_and_deletion_sweep(rt, policy, &picked),
        op_trivia_product_injection(rt, policy, &picked),
        op_decl_isolation_monotonicity(rt, policy, &picked),
        op_format_range_boundary_sweep(rt, policy, &picked),
        op_steerable_multiline_sweep(rt, policy, &picked),
        op_adversarial_non_c_synthetic_suite(),
    ];
    MetamorphicSuiteResult { results }
}

fn select_deterministic<'a>(items: &[&'a str], max: usize) -> Vec<&'a str> {
    if items.len() <= max || max == 0 {
        return items.to_vec();
    }
    let mut out = Vec::with_capacity(max);
    for i in 0..max {
        let idx = i * (items.len() - 1) / (max - 1).max(1);
        out.push(items[idx]);
    }
    out
}

/// Operator 1: Prefix-truncation & single-token-deletion sweep over resilient parsing/formatting.
fn op_prefix_and_deletion_sweep(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    sources: &[&str],
) -> MetamorphicOpResult {
    const ID: &str = "metamorphic::prefix-deletion-sweep";
    let mut probes = 0usize;
    for &src in sources.iter().take(6) {
        let parsed = parse_grammar_cst_with_runtime(rt, src, false);
        let mut token_ranges: Vec<(usize, usize)> = Vec::new();
        for tok in &parsed.arena.tokens {
            let s = tok.text_start as usize;
            let e = s + tok.text_len as usize;
            if tok.text_len > 0 && e <= src.len() && src.is_char_boundary(s) && src.is_char_boundary(e)
            {
                token_ranges.push((s, e));
            }
        }
        if token_ranges.is_empty() {
            continue;
        }
        // Up to 5 prefix truncations at evenly spaced token boundaries.
        let n_pref = token_ranges.len().min(5);
        for k in 0..n_pref {
            let idx = (k + 1) * token_ranges.len() / (n_pref + 1);
            let cut = token_ranges[idx.min(token_ranges.len() - 1)].1;
            let snippet = &src[..cut];
            probes += 1;
            if let Err(err) = check_resilient_invariants(rt, policy, snippet) {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    failure: Some(format!("prefix truncation at byte {cut}: {err}")),
                };
            }
        }
        // Up to 3 single-token deletions.
        let n_del = token_ranges.len().min(3);
        for k in 0..n_del {
            let idx = (k + 1) * token_ranges.len() / (n_del + 1);
            let (s, e) = token_ranges[idx.min(token_ranges.len() - 1)];
            let mut snippet = String::with_capacity(src.len());
            snippet.push_str(&src[..s]);
            snippet.push_str(&src[e..]);
            probes += 1;
            if let Err(err) = check_resilient_invariants(rt, policy, &snippet) {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    failure: Some(format!("token deletion [{s}..{e}]: {err}")),
                };
            }
        }
        // Up to 3 single-token insertions (exercises CPCT+ `Delete` recovery and catches
        // `fn foo bar()` -> `fn foobar()` token-gluing bugs across any grammar!).
        let sample_word = token_ranges
            .iter()
            .map(|&(s, e)| &src[s..e])
            .find(|tok| tok.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
            .unwrap_or("extra");
        let n_ins = token_ranges.len().min(3);
        for k in 0..n_ins {
            let idx = (k + 1) * token_ranges.len() / (n_ins + 1);
            let (_, e) = token_ranges[idx.min(token_ranges.len() - 1)];
            let mut snippet = String::with_capacity(src.len() + sample_word.len() + 2);
            snippet.push_str(&src[..e]);
            snippet.push(' ');
            snippet.push_str(sample_word);
            snippet.push(' ');
            snippet.push_str(&src[e..]);
            probes += 1;
            if let Err(err) = check_resilient_invariants(rt, policy, &snippet) {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    failure: Some(format!("token insertion at byte {e}: {err}")),
                };
            }
        }
    }
    MetamorphicOpResult {
        id: ID,
        probes,
        failure: None,
    }
}

fn check_resilient_invariants(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    snippet: &str,
) -> Result<(), String> {
    let p1 = parse_grammar_cst_with_runtime(rt, snippet, false);
    if p1.arena.full_text() != snippet {
        return Err("lossless CST invariant violated (arena.full_text() != input)".to_owned());
    }
    let r1 = format_resilient_from_parsed(rt, policy, snippet, &p1);
    let p2 = parse_grammar_cst_with_runtime(rt, &r1.formatted, false);
    if p2.arena.full_text() != r1.formatted {
        return Err("second-pass lossless CST invariant violated".to_owned());
    }
    if let Err(detail) =
        check_resilient_token_preservation_arena(&p1.arena, &p2.arena, policy.separators())
    {
        return Err(format!(
            "resilient formatter altered or glued tokens: {detail}"
        ));
    }
    let r2 = format_resilient_from_parsed(rt, policy, &r1.formatted, &p2);
    if r2.formatted != r1.formatted {
        return Err("resilient formatter is not idempotent".to_owned());
    }
    Ok(())
}

fn detect_all_line_comment_prefixes(rt: &CompiledGrammarRuntime) -> Vec<&'static str> {
    let mut out = Vec::new();
    for prefix in ["//", "#", "--", ";", "%"] {
        let probe = format!("{prefix} c");
        if rt
            .comment_skips
            .iter()
            .any(|c| c.dfa.longest_prefix(probe.as_bytes()).is_some())
        {
            out.push(prefix);
        }
    }
    out
}

fn detect_line_comment_prefix(rt: &CompiledGrammarRuntime) -> Option<&'static str> {
    detect_all_line_comment_prefixes(rt).into_iter().next()
}

fn detect_all_block_comment_delims(rt: &CompiledGrammarRuntime) -> Vec<(&'static str, &'static str)> {
    let mut out = Vec::new();
    for (open, close) in [("/*", "*/"), ("(*", "*)"), ("{-", "-}")] {
        let probe = format!("{open} c {close}");
        if rt
            .comment_skips
            .iter()
            .any(|c| c.dfa.longest_prefix(probe.as_bytes()).is_some())
        {
            out.push((open, close));
        }
    }
    out
}

fn detect_block_comment_delims(rt: &CompiledGrammarRuntime) -> Option<(&'static str, &'static str)> {
    detect_all_block_comment_delims(rt).into_iter().next()
}

/// Operator 2: Product-space trivia injection (own-line/trailing comments, newline block comments,
/// own-line & trailing `kayo-fmt: off`, CRLF inside & outside `fmt: off`).
#[expect(
    clippy::too_many_lines,
    reason = "generates outer + token-span-guided interior trivia probes for metamorphic verification"
)]
fn op_trivia_product_injection(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    sources: &[&str],
) -> MetamorphicOpResult {
    const ID: &str = "metamorphic::trivia-product-injection";
    let mut probes = 0usize;
    let line_prefix = detect_line_comment_prefix(rt);
    let block_delims = detect_block_comment_delims(rt);

    for &src in sources.iter().take(4) {
        let base_parsed = parse_grammar_cst_with_runtime(rt, src, false);
        if !base_parsed.is_ok() {
            continue;
        }
        let mut variants: Vec<(&str, String)> = Vec::new();
        if let Some(lp) = line_prefix {
            // 1. Own-line leading + EOF comment.
            variants.push((
                "own-line+eof-comment",
                format!("{lp} metamorphic header\n{src}\n{lp} metamorphic eof\n"),
            ));
            // 2. Trailing line comment on first non-empty line.
            if let Some((first, rest)) = src.split_once('\n')
                && !first.trim().is_empty()
                && !first.contains(lp)
            {
                variants.push((
                    "trailing-line-comment",
                    format!("{first} {lp} trailing\n{rest}"),
                ));
            }
            // 4. Own-line fmt: off + CRLF verbatim preservation inside off region.
            let crlf_body = src.replace("\r\n", "\n").replace('\n', "\r\n");
            let off_block = format!(
                "{lp} kayo-fmt: off\r\n{crlf_body}\r\n{lp} kayo-fmt: on\n"
            );
            variants.push(("fmt-off-own-line-crlf", off_block));
        }
        // 3. Newline block comment when grammar defines block comments.
        if let Some((bo, bc)) = block_delims {
            variants.push((
                "newline-block-comment",
                format!("{bo} metamorphic block {bc}\n{src}"),
            ));
        }
        // 5. Full CRLF normalization outside fmt: off.
        let crlf_body = src.replace("\r\n", "\n").replace('\n', "\r\n");
        variants.push(("crlf-outside-fmt-off", crlf_body));

        // 6. Token-span-guided INTERIOR trivia injections (never inside strings/comments!):
        //    (a) newline block comment right before `;`, `,`, or `)`
        //    (b) own-line comment right before closing `}`, `]`, or `)`
        //    (c) trailing `// kayo-fmt: off` before an interior newline / statement
        let mut injected_before_sep = false;
        let mut injected_before_close = false;
        let mut injected_interior_fmt_off = false;
        for tok in &base_parsed.arena.tokens {
            let s = tok.text_start as usize;
            let e = s + tok.text_len as usize;
            if tok.text_len == 0 || e > src.len() || !src.is_char_boundary(s) || !src.is_char_boundary(e) {
                continue;
            }
            let text = &src[s..e];
            if !injected_before_sep
                && matches!(text, ";" | "," | ")")
                && let Some((bo, bc)) = block_delims
            {
                injected_before_sep = true;
                variants.push((
                    "interior-newline-block-before-sep",
                    format!("{}\n{bo} interior-block {bc} {}", &src[..s], &src[s..]),
                ));
            }
            if !injected_before_close
                && matches!(text, "}" | "]" | ")")
                && let Some(lp) = line_prefix
            {
                injected_before_close = true;
                variants.push((
                    "interior-comment-before-close-delim",
                    format!("{}\n{lp} before-close\n{}", &src[..s], &src[s..]),
                ));
            }
            if !injected_interior_fmt_off
                && matches!(text, ";" | ",")
                && let Some(lp) = line_prefix
            {
                let rest = &src[e..];
                let ws_len = rest
                    .bytes()
                    .take_while(|&b| b == b' ' || b == b'\t')
                    .count();
                let after_ws = &rest[ws_len..];
                let nl_len = if after_ws.starts_with("\r\n") {
                    2
                } else {
                    usize::from(after_ws.starts_with('\n'))
                };
                if nl_len > 0 {
                    injected_interior_fmt_off = true;
                    let nl = &after_ws[..nl_len];
                    let tail = &after_ws[nl_len..];
                    variants.push((
                        "interior-trailing-fmt-off",
                        format!("{} {lp} kayo-fmt: off{nl}{tail}", &src[..e]),
                    ));
                }
            }
            if injected_before_sep && injected_before_close && injected_interior_fmt_off {
                break;
            }
        }

        for (label, candidate) in variants {
            let parsed = parse_grammar_cst_with_runtime(rt, &candidate, false);
            if !parsed.is_ok() {
                continue;
            }
            probes += 1;
            if let Err(err) = format_parsed_with_runtime(rt, policy, &candidate, &parsed, None, false)
            {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    failure: Some(format!("variant `{label}` failed oracle: {err}")),
                };
            }
        }

        // 7. Verbatim `kayo-fmt: off` payload preservation probe across EVERY comment style
        //    supported by `rt.comment_skips`: inject intentionally messy 3-space gaps between
        //    adjacent tokens and ASSERT the messy payload actually survives verbatim!
        if !src.contains("kayo-fmt:") {
            let messy = widen_token_gaps(&base_parsed, src);
            if messy != src {
                for lp in detect_all_line_comment_prefixes(rt) {
                    let wrapped = format!("{lp} kayo-fmt: off\n{messy}\n{lp} kayo-fmt: on\n");
                    let p = parse_grammar_cst_with_runtime(rt, &wrapped, false);
                    if p.is_ok() {
                        probes += 1;
                        match format_parsed_with_runtime(rt, policy, &wrapped, &p, None, false) {
                            Err(err) => {
                                return MetamorphicOpResult {
                                    id: ID,
                                    probes,
                                    failure: Some(format!(
                                        "verbatim fmt-off ({lp}) failed oracle: {err}"
                                    )),
                                };
                            }
                            Ok(det) if !det.formatted.contains(messy.trim()) => {
                                return MetamorphicOpResult {
                                    id: ID,
                                    probes,
                                    failure: Some(format!(
                                        "verbatim fmt-off ({lp}) silently reformatted messy payload"
                                    )),
                                };
                            }
                            Ok(_) => {}
                        }
                    }
                }
                for (bo, bc) in detect_all_block_comment_delims(rt) {
                    let wrapped =
                        format!("{bo} kayo-fmt: off {bc}\n{messy}\n{bo} kayo-fmt: on {bc}\n");
                    let p = parse_grammar_cst_with_runtime(rt, &wrapped, false);
                    if p.is_ok() {
                        probes += 1;
                        match format_parsed_with_runtime(rt, policy, &wrapped, &p, None, false) {
                            Err(err) => {
                                return MetamorphicOpResult {
                                    id: ID,
                                    probes,
                                    failure: Some(format!(
                                        "verbatim fmt-off ({bo}..{bc}) failed oracle: {err}"
                                    )),
                                };
                            }
                            Ok(det) if !det.formatted.contains(messy.trim()) => {
                                return MetamorphicOpResult {
                                    id: ID,
                                    probes,
                                    failure: Some(format!(
                                        "verbatim fmt-off ({bo}..{bc}) silently reformatted messy payload"
                                    )),
                                };
                            }
                            Ok(_) => {}
                        }
                    }
                }
            }
        }
    }
    MetamorphicOpResult {
        id: ID,
        probes,
        failure: None,
    }
}

fn widen_token_gaps(parsed: &GrammarCstResult, src: &str) -> String {
    let mut out = String::with_capacity(src.len() + 32);
    let mut pos = 0usize;
    let mut widened = 0usize;
    for tok in &parsed.arena.tokens {
        let s = tok.text_start as usize;
        let e = s + tok.text_len as usize;
        if tok.text_len == 0 || e > src.len() || s < pos {
            continue;
        }
        let gap = &src[pos..s];
        if widened < 4 && gap == " " {
            out.push_str("   ");
            widened += 1;
        } else {
            out.push_str(gap);
        }
        out.push_str(&src[s..e]);
        pos = e;
    }
    if pos < src.len() {
        out.push_str(&src[pos..]);
    }
    out
}

/// Operator 3: Declaration-isolation monotonicity (`fmt(A + "\n\n" + B)` preserves isolated
/// `fmt(A)` and `fmt(B)` when neither declaration belongs to a compact `group` family).
#[expect(
    clippy::too_many_lines,
    reason = "checks both clean and interior-commented declaration isolation monotonicity"
)]
fn op_decl_isolation_monotonicity(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    sources: &[&str],
) -> MetamorphicOpResult {
    const ID: &str = "metamorphic::decl-isolation-monotonicity";
    let mut probes = 0usize;
    let mut decls: Vec<String> = Vec::new();
    for &src in sources.iter().take(6) {
        let parsed = parse_grammar_cst_with_runtime(rt, src, false);
        if !parsed.is_ok() {
            continue;
        }
        let mut items = Vec::new();
        collect_top_decls(&parsed, parsed.arena.root, &mut items);
        for nid in items {
            let n = parsed.arena.node(nid);
            if n.has_comments() || n.full_len == 0 {
                continue;
            }
            let s = n.full_start as usize;
            let e = s + n.full_len as usize;
            let Some(slice) = src.get(s..e) else {
                continue;
            };
            let trimmed = slice.trim();
            if trimmed.is_empty() || trimmed.len() > 512 {
                continue;
            }
            // Skip group-directive declarations (e.g. `import`, `const`), which intentionally
            // collapse blank lines between adjacent members of the same group.
            if policy
                .prod_info_for(n.kind)
                .is_some_and(|(_, pf)| pf.group_mask != 0)
            {
                continue;
            }
            let p_single = parse_grammar_cst_with_runtime(rt, trimmed, false);
            if !p_single.is_ok() {
                continue;
            }
            if let Ok(det) = format_parsed_with_runtime(rt, policy, trimmed, &p_single, None, false) {
                decls.push(det.formatted);
                if decls.len() >= 4 {
                    break;
                }
            }
        }
        if decls.len() >= 4 {
            break;
        }
    }

    // Also synthesize one interior-commented variant of `decls[0]` (injecting a comment before an
    // interior `;` or `}` token inside a clean decl) so comment-induced cross-declaration state
    // leaks are caught without slicing comments from original file headers!
    if let (Some(lp), Some(first_decl)) = (detect_line_comment_prefix(rt), decls.first().cloned()) {
        let p0 = parse_grammar_cst_with_runtime(rt, &first_decl, false);
        if p0.is_ok() {
            for tok in &p0.arena.tokens {
                let s = tok.text_start as usize;
                let e = s + tok.text_len as usize;
                if tok.text_len > 0
                    && s > 0
                    && e < first_decl.len()
                    && first_decl.is_char_boundary(s)
                    && first_decl.is_char_boundary(e)
                    && matches!(&first_decl[s..e], ";" | "}")
                {
                    let commented = format!(
                        "{}\n{lp} interior-isolation-probe\n{}",
                        &first_decl[..s],
                        &first_decl[s..]
                    );
                    let pc = parse_grammar_cst_with_runtime(rt, &commented, false);
                    if pc.is_ok()
                        && let Ok(det) =
                            format_parsed_with_runtime(rt, policy, &commented, &pc, None, false)
                    {
                        // Insert at index 0 so the interior-commented decl is tested in position A
                        // (before clean decl B) — catching forward cross-declaration state leaks!
                        decls.insert(0, det.formatted);
                    }
                    break;
                }
            }
        }
    }

    for i in 0..decls.len() {
        for j in (i + 1)..decls.len() {
            let a = decls[i].trim_end_matches('\n');
            let b = decls[j].trim_end_matches('\n');
            let combined = format!("{a}\n\n{b}\n");
            let parsed = parse_grammar_cst_with_runtime(rt, &combined, false);
            if !parsed.is_ok() {
                continue;
            }
            probes += 1;
            match format_parsed_with_runtime(rt, policy, &combined, &parsed, None, false) {
                Err(err) => {
                    return MetamorphicOpResult {
                        id: ID,
                        probes,
                        failure: Some(format!("combined decl pair ({i}, {j}) failed: {err}")),
                    };
                }
                Ok(det) => {
                    let expected_blank = format!("{a}\n\n{b}\n");
                    let expected_line = format!("{a}\n{b}\n");
                    if det.formatted != expected_blank && det.formatted != expected_line {
                        return MetamorphicOpResult {
                            id: ID,
                            probes,
                            failure: Some(format!(
                                "declaration pair ({i}, {j}) broke isolation monotonicity"
                            )),
                        };
                    }
                }
            }
        }
    }

    MetamorphicOpResult {
        id: ID,
        probes,
        failure: None,
    }
}

fn collect_top_decls(cst: &GrammarCstResult, node: NodeId, out: &mut Vec<NodeId>) {
    for &el in cst.arena.node_children(node) {
        if let Some(child) = el.as_node() {
            let cn = cst.arena.node(child);
            let is_wrapper = cst.prod_info(cn.kind).is_some_and(|m| {
                m.is_recursive_list
                    || (node == cst.arena.root
                        && cn.child_len <= 2
                        && cst.arena.node_children(child).iter().any(|&gc| {
                            gc.as_node().is_some_and(|gcn| {
                                cst.prod_info(cst.arena.node(gcn).kind)
                                    .is_some_and(|gm| gm.is_recursive_list)
                            })
                        }))
            });
            if is_wrapper {
                collect_top_decls(cst, child, out);
            } else if cn.full_len > 0 {
                out.push(child);
            }
        }
    }
}

/// Operator 5 (new in `FMT-25b`): All-Steerable-List Multiline Sweep — discovers distinct
/// steerable list kinds across sample sources, forces each single-line list multi-line by
/// injecting a newline after its first separator (or first token), and runs the full 5-oracle
/// (catching non-brace closer bugs like `Map<\n Int,\n Str\n>` and `forall a: Int,\n b: Int.`).
fn op_steerable_multiline_sweep(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    sources: &[&str],
) -> MetamorphicOpResult {
    const ID: &str = "metamorphic::steerable-multiline-sweep";
    let mut probes = 0usize;
    let mut seen_kinds = std::collections::BTreeSet::new();

    for &src in sources {
        if seen_kinds.len() >= 12 {
            break;
        }
        let parsed = parse_grammar_cst_with_runtime(rt, src, false);
        if !parsed.is_ok() {
            continue;
        }
        for (nid_idx, nd) in parsed.arena.nodes.iter().enumerate() {
            if seen_kinds.len() >= 12 {
                break;
            }
            let Some((_, pf)) = policy.prod_info_for(nd.kind) else {
                continue;
            };
            if (pf.flags & (PF_STEERABLE | PF_EBNF_SEP)) == 0
                || nd.has_any_newline()
                || nd.full_len == 0
                || seen_kinds.contains(&nd.kind)
            {
                continue;
            }
            let nid = NodeId(u32::try_from(nid_idx).unwrap_or(0));
            let Some(first_tok) = parsed.arena.first_token(nid) else {
                continue;
            };
            let Some(last_tok) = parsed.arena.last_token(nid) else {
                continue;
            };
            let sep = pf.sep_str.as_deref().unwrap_or(",");
            // Find the first separator inside `[first_tok..=last_tok]` to break right after it.
            let mut break_at = None;
            for tid_u32 in first_tok.0..=last_tok.0 {
                let tid = crate::lang::syntax_tree::TokenId(tid_u32);
                if parsed.arena.token_text(tid) == sep {
                    let t = parsed.arena.token(tid);
                    let pos = (t.text_start + t.text_len) as usize;
                    if pos < src.len() && src.is_char_boundary(pos) {
                        break_at = Some(pos);
                        break;
                    }
                }
            }
            let Some(pos) = break_at else {
                continue;
            };
            let mut candidate = String::with_capacity(src.len() + 2);
            candidate.push_str(&src[..pos]);
            candidate.push('\n');
            candidate.push_str(&src[pos..]);
            let p_cand = parse_grammar_cst_with_runtime(rt, &candidate, false);
            if !p_cand.is_ok() {
                continue;
            }
            seen_kinds.insert(nd.kind);
            probes += 1;
            if let Err(err) =
                format_parsed_with_runtime(rt, policy, &candidate, &p_cand, None, false)
            {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    failure: Some(format!(
                        "multiline steerable `{}` failed oracle: {err}",
                        parsed.kind_name(nd.kind)
                    )),
                };
            }
        }
    }

    MetamorphicOpResult {
        id: ID,
        probes,
        failure: None,
    }
}

/// Operator 4: `format_range` boundary sweep over valid, `fmt: off`, and broken inputs.
fn op_format_range_boundary_sweep(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    sources: &[&str],
) -> MetamorphicOpResult {
    const ID: &str = "metamorphic::format-range-boundary-sweep";
    let mut probes = 0usize;
    let line_prefix = detect_line_comment_prefix(rt);

    for &src in sources.iter().take(4) {
        let mut cases: Vec<(&str, String, bool)> = vec![("valid", src.to_owned(), true)];
        let half = src.len() / 2;
        let cut = (0..=half)
            .rev()
            .find(|&i| src.is_char_boundary(i))
            .unwrap_or(0);
        if cut > 0 {
            cases.push(("truncated", src[..cut].to_owned(), false));
        }
        if let Some(lp) = line_prefix {
            cases.push((
                "with-fmt-off",
                format!("{lp} kayo-fmt: off\n{src}\n{lp} kayo-fmt: on\n"),
                true,
            ));
        }

        for (label, text, expect_valid) in cases {
            let parsed = parse_grammar_cst_with_runtime(rt, &text, false);
            let mid = (0..=(text.len() / 2))
                .rev()
                .find(|&i| text.is_char_boundary(i))
                .unwrap_or(0);
            let ranges = [
                (0usize, 0usize),
                (0, text.len()),
                (mid, mid),
                (text.len(), text.len()),
            ];
            for (rs, re) in ranges {
                probes += 1;
                if let Some((s, e, repl)) =
                    format_range_from_parsed(rt, policy, &text, &parsed, rs, re)
                {
                    if s > e || e > text.len() || !text.is_char_boundary(s) || !text.is_char_boundary(e)
                    {
                        return MetamorphicOpResult {
                            id: ID,
                            probes,
                            failure: Some(format!(
                                "invalid edit span ({s}..{e}) for len {} in `{label}`",
                                text.len()
                            )),
                        };
                    }
                    if label == "with-fmt-off" {
                        return MetamorphicOpResult {
                            id: ID,
                            probes,
                            failure: Some(
                                "format_range modified content inside `kayo-fmt: off` region"
                                    .to_owned(),
                            ),
                        };
                    }
                    if expect_valid && parsed.is_ok() {
                        let mut edited = String::with_capacity(text.len() + repl.len());
                        edited.push_str(&text[..s]);
                        edited.push_str(&repl);
                        edited.push_str(&text[e..]);
                        let after = parse_grammar_cst_with_runtime(rt, &edited, false);
                        if !after.is_ok() {
                            return MetamorphicOpResult {
                                id: ID,
                                probes,
                                failure: Some(format!(
                                    "format_range edit broke valid parse in `{label}`"
                                )),
                            };
                        }
                        if let Err(err) =
                            check_comment_attachment_fidelity_arena(&parsed.arena, &after.arena)
                        {
                            return MetamorphicOpResult {
                                id: ID,
                                probes,
                                failure: Some(format!(
                                    "format_range broke comment fidelity in `{label}`: {err}"
                                )),
                            };
                        }
                    }
                }
            }
        }
    }

    MetamorphicOpResult {
        id: ID,
        probes,
        failure: None,
    }
}

/// Operator 5: Adversarial non-C synthetic DSL suite (`#`/`--` comments, `|`/`:`/`.` separators,
/// non-C production names, nested same-delimiter productions).
#[expect(clippy::too_many_lines, reason = "exercises two distinct synthetic non-C grammars end-to-end")]
fn op_adversarial_non_c_synthetic_suite() -> MetamorphicOpResult {
    const ID: &str = "metamorphic::adversarial-non-c-dsls";
    let mut probes = 0usize;

    let specs: &[(&str, &str, &str, &str)] = &[
        (
            "hash-pipe-dsl",
            r##"
enum Row { Pair(Str, Str) }
enum RowSeq { One(Row), More(Row, RowSeq) }
enum Sheet { Rows(RowSeq) }
tokens PipeLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] HashComment = "#[^\n]*",
    Ident: Str = "[a-zA-Z_][a-zA-Z0-9_]*",
    Num: Str = "[0-9]+",
}
grammar PipeLang: PipeLex <-> Sheet {
    Sheet -> Sheet {
        rs:RowSeq <-> Sheet::Rows(rs);
    }
    RowSeq -> RowSeq {
        r:Row <-> RowSeq::One(r);
        r:Row "|" rest:RowSeq <-> RowSeq::More(r, rest);
    }
    Row -> Row {
        Ident(k) ":" Num(v) <-> Row::Pair(k, v);
    }
    format {
        tight_before ":";
        space_after ":";
        steerable(no_trailing_sep) RowSeq;
    }
}
"##,
            "PipeLang",
            "# header comment\na : 1 | b : 2\n# trailing eof\n",
        ),
        (
            "dash-dot-nested-dsl",
            r#"
enum DExpr { Atom(Str), Wrap(DExpr), Dot(DExpr, Str) }
tokens DotLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] DashComment = "--[^\n]*",
    Ident: Str = "[a-zA-Z_][a-zA-Z0-9_]*",
}
grammar DotLang: DotLex <-> DExpr {
    Ident(x) <-> DExpr::Atom(x);
    "(" inner:DExpr ")" <-> DExpr::Wrap(inner);
    lhs:DExpr "." Ident(rhs) <-> DExpr::Dot(lhs, rhs);
    format {
        tight_around ".";
        tight_inside "(" ")";
    }
}
"#,
            "DotLang",
            "-- nested same-delimiter check\n( ( foo . bar ) . baz )\n",
        ),
        (
            "ocaml-comment-and-float-merge-dsl",
            r#"
enum OExpr { Num(Str), Flt(Str), Star(OExpr), Wrap(OExpr), Dot(OExpr, OExpr) }
tokens OLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] BlockComment = "\(\*([^*]|\*[^)])*\*\)",
    FloatLit: Str = "[0-9]+\.[0-9]+",
    IntLit: Str = "[0-9]+",
}
grammar OLang: OLex <-> OExpr {
    IntLit(n) <-> OExpr::Num(n);
    FloatLit(f) <-> OExpr::Flt(f);
    "*" e:OExpr <-> OExpr::Star(e);
    "(" e:OExpr ")" <-> OExpr::Wrap(e);
    a:OExpr "." b:OExpr <-> OExpr::Dot(a, b);
    format {
        tight_around ".";
        tight_after "*";
        tight_inside "(" ")";
    }
}
"#,
            "OLang",
            "(* ocaml block *) ( * 1 . 0 )\n",
        ),
    ];

    for &(label, spec_src, grammar_name, sample_input) in specs {
        probes += 1;
        let parsed_prog = match crate::lang::parser::parse_program(spec_src) {
            Ok(p) => p,
            Err(e) => {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    failure: Some(format!("synthetic DSL `{label}` failed to parse: {e}")),
                };
            }
        };
        let compiled = match crate::lang::check_and_elaborate(&parsed_prog) {
            Ok(p) => p,
            Err(e) => {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    failure: Some(format!("synthetic DSL `{label}` failed to elaborate: {e}")),
                };
            }
        };
        let Some(g) = compiled.grammars.iter().find(|g| g.name == grammar_name) else {
            return MetamorphicOpResult {
                id: ID,
                probes,
                failure: Some(format!("grammar `{grammar_name}` missing in `{label}`")),
            };
        };
        let formatted = match format_grammar_source(g, sample_input) {
            Ok(f) => f,
            Err(e) => {
                return MetamorphicOpResult {
                    id: ID,
                    probes,
                    failure: Some(format!("synthetic DSL `{label}` format failed: {e}")),
                };
            }
        };
        // Resilient & range formatting must also succeed cleanly on non-C DSLs.
        let cut = sample_input.len() / 2;
        let cut = (0..=cut)
            .rev()
            .find(|&i| sample_input.is_char_boundary(i))
            .unwrap_or(0);
        let r1 = format_grammar_resilient(g, &sample_input[..cut]);
        let r2 = format_grammar_resilient(g, &r1.formatted);
        if r1.formatted != r2.formatted {
            return MetamorphicOpResult {
                id: ID,
                probes,
                failure: Some(format!(
                    "synthetic DSL `{label}` resilient formatter not idempotent"
                )),
            };
        }
        let _ = format_grammar_range(g, &formatted, 0, formatted.len());
    }

    MetamorphicOpResult {
        id: ID,
        probes,
        failure: None,
    }
}
