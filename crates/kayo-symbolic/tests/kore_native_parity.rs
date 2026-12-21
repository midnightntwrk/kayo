//! Real-world parity and benchmark tests against the frozen 28.8 MB `kore.k` `definition.kore`
//! and `kore/native/controls/` corpus.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;

use kayo_hooks::lookup_hook;
use kayo_kore::{
    Definition, KastTerm, Sentence, parse_definition, parse_definition_to_kast, parse_pattern,
    parse_pattern_to_kast,
};
use kayo_symbolic::native::native_engine::{NativeSymbolicEngine, internalize_kore_definition};
use kayo_symbolic::native::rewrite::RewriteEngine;
use kayo_symbolic::native::symbol::{SortId, Symbol, SymbolTable};
use kayo_symbolic::native::term::{Term, TermKind};
use kayo_symbolic::native::{PatternState, term_to_kore_pattern};
use kayo_symbolic::{
    CoverageConfig, ExecutionBudget, ReadingPolicy, RunRequest, RuntimeConfig, SearchMode, SmtMode,
    StopReason, SymbolicEngine, TheoryKind,
};
use kayo_telemetry::NullTelemetrySink;

fn controls_dir_path() -> PathBuf {
    std::env::var_os("KAYO_CONTROLS_DIR").map_or_else(
        || {
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../../semantics/kore/controls")
        },
        PathBuf::from,
    )
}

fn frozen_definition_path() -> PathBuf {
    std::env::var_os("KAYO_DEFINITION_PATH").map_or_else(
        || {
            let home = std::env::var_os("HOME").unwrap_or_default();
            PathBuf::from(home).join(".cache/kayo/frozen/kore-native-definition.kore")
        },
        PathBuf::from,
    )
}

fn build_kast_label_map(def: &Definition, table: &SymbolTable) -> HashMap<String, Symbol> {
    let mut map = HashMap::new();
    for module in &def.modules {
        for sentence in &module.sentences {
            let (sym_name, attrs) = match sentence {
                Sentence::SymbolDecl {
                    symbol, attributes, ..
                }
                | Sentence::HookedSymbolDecl {
                    symbol, attributes, ..
                } => (symbol.as_str(), attributes),
                _ => continue,
            };
            if let Some(lbl) = attrs
                .string_arg("symbol'Kywd'")
                .or_else(|| attrs.string_arg("klabel"))
                && let Some(sym) = table.symbol_by_name(sym_name)
            {
                map.insert(lbl.to_owned(), sym.clone());
            }
        }
    }
    let nil_lists = [
        (
            ".List{\"kore'Sorts\"}",
            "Lbl'Stop'List'LBraQuot'kore'Apos'Sorts'QuotRBra'",
        ),
        (
            ".List{\"kore'SortVars\"}",
            "Lbl'Stop'List'LBraQuot'kore'Apos'SortVars'QuotRBra'",
        ),
        (
            ".List{\"kore'Patterns\"}",
            "Lbl'Stop'List'LBraQuot'kore'Apos'Patterns'QuotRBra'",
        ),
        (
            ".List{\"kore'AppList\"}",
            "Lbl'Stop'List'LBraQuot'kore'Apos'AppList'QuotRBra'",
        ),
        (
            ".List{\"kore'Sentences\"}",
            "Lbl'Stop'List'LBraQuot'kore'Apos'Sentences'QuotRBra'",
        ),
        (
            ".List{\"kore'Modules\"}",
            "Lbl'Stop'List'LBraQuot'kore'Apos'Modules'QuotRBra'",
        ),
    ];
    for (kast_lbl, kore_name) in nil_lists {
        if let Some(sym) = table.symbol_by_name(kore_name) {
            map.insert(kast_lbl.to_owned(), sym.clone());
        }
    }
    map
}

fn build_kore_to_kast_label_map(def: &Definition) -> HashMap<String, String> {
    let mut map = HashMap::new();
    for module in &def.modules {
        for sentence in &module.sentences {
            let (sym_name, attrs) = match sentence {
                Sentence::SymbolDecl {
                    symbol, attributes, ..
                }
                | Sentence::HookedSymbolDecl {
                    symbol, attributes, ..
                } => (symbol.as_str(), attributes),
                _ => continue,
            };
            if let Some(lbl) = attrs
                .string_arg("symbol'Kywd'")
                .or_else(|| attrs.string_arg("klabel"))
            {
                map.insert(sym_name.to_owned(), lbl.to_owned());
            }
        }
    }
    let nil_lists = [
        (
            "Lbl'Stop'List'LBraQuot'kore'Apos'Sorts'QuotRBra'",
            ".List{\"kore'Sorts\"}",
        ),
        (
            "Lbl'Stop'List'LBraQuot'kore'Apos'SortVars'QuotRBra'",
            ".List{\"kore'SortVars\"}",
        ),
        (
            "Lbl'Stop'List'LBraQuot'kore'Apos'Patterns'QuotRBra'",
            ".List{\"kore'Patterns\"}",
        ),
        (
            "Lbl'Stop'List'LBraQuot'kore'Apos'AppList'QuotRBra'",
            ".List{\"kore'AppList\"}",
        ),
        (
            "Lbl'Stop'List'LBraQuot'kore'Apos'Sentences'QuotRBra'",
            ".List{\"kore'Sentences\"}",
        ),
        (
            "Lbl'Stop'List'LBraQuot'kore'Apos'Modules'QuotRBra'",
            ".List{\"kore'Modules\"}",
        ),
    ];
    for (kore_name, kast_lbl) in nil_lists {
        map.insert(kore_name.to_owned(), kast_lbl.to_owned());
    }
    map
}

fn kast_to_native_term(
    kast: &KastTerm,
    expected_sort: SortId,
    label_map: &HashMap<String, Symbol>,
    table: &SymbolTable,
) -> Result<Term, String> {
    let raw = match kast {
        KastTerm::Token { value, sort } => {
            let sort_name = format!("Sort{sort}");
            let sort_id = table
                .sort_by_name(&sort_name)
                .ok_or_else(|| format!("missing sort `{sort_name}`"))?
                .id();
            Term::canonical_domain_value(sort_id, value.as_str(), table)
        }
        KastTerm::Apply { label, args } => {
            let sym = label_map
                .get(label)
                .ok_or_else(|| format!("missing KORE symbol for KAST label `{label}`"))?;
            if sym.arity() != args.len() {
                return Err(format!(
                    "arity mismatch for `{label}`: expected {}, got {}",
                    sym.arity(),
                    args.len()
                ));
            }
            let mut converted = Vec::with_capacity(args.len());
            for (arg, &arg_sort) in args.iter().zip(sym.arg_sorts().iter()) {
                converted.push(kast_to_native_term(arg, arg_sort, label_map, table)?);
            }
            Term::application(sym.clone(), converted)
        }
    };

    if raw.sort() == expected_sort {
        Ok(raw)
    } else if table.is_strict_subsort(raw.sort(), expected_sort) {
        Ok(Term::injection(raw.sort(), expected_sort, raw))
    } else {
        Err(format!(
            "cannot coerce term of sort `{}` to `{}`",
            table
                .sort(raw.sort())
                .map_or("?", |s| s.name()),
            table
                .sort(expected_sort)
                .map_or("?", |s| s.name()),
        ))
    }
}

fn wrap_config_value(val: Term, table: &SymbolTable) -> Term {
    let sort_kitem = table.sort_by_name("SortKItem").expect("SortKItem").id();
    let kseq = table.symbol_by_name("kseq").expect("kseq").clone();
    let dotk = table.symbol_by_name("dotk").expect("dotk").clone();
    let box_sym = table
        .symbol_by_name("Lbl'Hash'KConfigValue")
        .expect("#KConfigValue")
        .clone();

    let item = if val.sort() == sort_kitem {
        val
    } else {
        Term::injection(val.sort(), sort_kitem, val)
    };
    let k_val = Term::application(kseq, [item, Term::application(dotk, [])]);
    Term::application(box_sym, [k_val])
}

fn build_init_config(
    def_src: &str,
    pgm_src: &str,
    module_name: &str,
    readings_src: &str,
    label_map: &HashMap<String, Symbol>,
    table: &SymbolTable,
) -> Result<Term, String> {
    let sort_def = table
        .sort_by_name("SortKoreDefinition")
        .expect("SortKoreDefinition")
        .id();
    let sort_pat = table
        .sort_by_name("SortKorePattern")
        .expect("SortKorePattern")
        .id();
    let sort_id = table.sort_by_name("SortKoreId").expect("SortKoreId").id();
    let sort_cfg_var = table
        .sort_by_name("SortKConfigVar")
        .expect("SortKConfigVar")
        .id();
    let sort_kitem = table.sort_by_name("SortKItem").expect("SortKItem").id();
    let sort_map = table.sort_by_name("SortMap").expect("SortMap").id();

    let def_kast = parse_definition_to_kast(def_src).map_err(|e| format!("DEF parse: {e}"))?;
    let pgm_kast = parse_pattern_to_kast(pgm_src).map_err(|e| format!("PGM parse: {e}"))?;
    let rd_kast =
        parse_pattern_to_kast(readings_src).map_err(|e| format!("READINGS parse: {e}"))?;

    let def_term = kast_to_native_term(&def_kast, sort_def, label_map, table)?;
    let pgm_term = kast_to_native_term(&pgm_kast, sort_pat, label_map, table)?;
    let mod_term = Term::canonical_domain_value(sort_id, module_name, table);
    let rd_term = kast_to_native_term(&rd_kast, sort_pat, label_map, table)?;

    let make_key = |name: &str| {
        Term::injection(
            sort_cfg_var,
            sort_kitem,
            Term::canonical_domain_value(sort_cfg_var, name, table),
        )
    };

    let mut entries = vec![
        (make_key("$DEF"), wrap_config_value(def_term, table)),
        (make_key("$PGM"), wrap_config_value(pgm_term, table)),
        (make_key("$MODULE"), wrap_config_value(mod_term, table)),
        (make_key("$READINGS"), wrap_config_value(rd_term, table)),
    ];
    entries.sort_by(|(ka, _), (kb, _)| kayo_symbolic::native::term::cmp_term(ka, kb));

    let init_map = Term::builtin_map(sort_map, entries);
    let init_top = table
        .symbol_by_name("LblinitGeneratedTopCell")
        .expect("LblinitGeneratedTopCell")
        .clone();
    Ok(Term::application(init_top, [init_map]))
}

fn extract_answer_cell(state: &Term) -> Option<&Term> {
    let mut stack = vec![state];
    while let Some(node) = stack.pop() {
        match node.kind() {
            TermKind::Application { symbol, args } => {
                if symbol.name() == "Lbl'-LT-'answer'-GT-'" && args.len() == 1 {
                    return Some(&args[0]);
                }
                for arg in args.iter().rev() {
                    stack.push(arg);
                }
            }
            TermKind::Injection { child, .. } => stack.push(child),
            _ => {}
        }
    }
    None
}

fn extract_k_cell(state: &Term) -> Option<&Term> {
    let mut stack = vec![state];
    while let Some(node) = stack.pop() {
        match node.kind() {
            TermKind::Application { symbol, args } => {
                if symbol.name() == "Lbl'-LT-'k'-GT-'" && args.len() == 1 {
                    return Some(&args[0]);
                }
                for arg in args.iter().rev() {
                    stack.push(arg);
                }
            }
            TermKind::Injection { child, .. } => stack.push(child),
            _ => {}
        }
    }
    None
}

fn unwrap_kseq_single(term: &Term) -> &Term {
    if let TermKind::Application { symbol, args } = term.kind()
        && symbol.name() == "kseq"
        && args.len() == 2
        && let TermKind::Application { symbol: tail, .. } = args[1].kind()
        && tail.name() == "dotk"
    {
        if let TermKind::Injection { child, .. } = args[0].kind() {
            return child;
        }
        return &args[0];
    }
    term
}

fn escape_k_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn format_kast_label(lbl: &str) -> String {
    let needs_backtick = !lbl
        .chars()
        .all(|c| c.is_ascii_alphanumeric());
    if needs_backtick || lbl.contains('\'') || lbl.starts_with('.') || lbl.starts_with('_') {
        format!("`{lbl}`")
    } else if matches!(
        lbl,
        "done" | "open" | "nomodel" | "refused" | "unsupported" | "unwritable" | "undetermined"
    ) {
        lbl.to_owned()
    } else {
        format!("`{lbl}`")
    }
}

fn render_term_as_kast(
    term: &Term,
    kore_to_kast: &HashMap<String, String>,
    table: &SymbolTable,
) -> String {
    match term.kind() {
        TermKind::Injection { child, .. } => render_term_as_kast(child, kore_to_kast, table),
        TermKind::String(s) => {
            let quoted = escape_k_string(s);
            format!("#token({},\"String\")", escape_k_string(&quoted))
        }
        TermKind::Int(n) => format!("#token(\"{n}\",\"Int\")"),
        TermKind::Bool(b) => format!("#token(\"{b}\",\"Bool\")"),
        TermKind::DomainValue { sort, value } => {
            let sort_name = table
                .sort(*sort)
                .map_or("Unknown", |s| s.name())
                .strip_prefix("Sort")
                .unwrap_or("Unknown");
            format!(
                "#token({},\"{}\")",
                escape_k_string(value),
                sort_name
            )
        }
        TermKind::BuiltinSet { elements, .. } => {
            if elements.is_empty() {
                "`.Set`(.KList)".to_owned()
            } else {
                let mut rendered: Vec<String> = elements
                    .iter()
                    .map(|e| format!("`SetItem`({})", render_term_as_kast(e, kore_to_kast, table)))
                    .collect();
                if rendered.len() == 1 {
                    rendered.pop().expect("single element present")
                } else {
                    let mut acc = rendered.pop().expect("non-empty set");
                    while let Some(item) = rendered.pop() {
                        acc = format!("`_Set_`({item},{acc})");
                    }
                    acc
                }
            }
        }
        TermKind::Application { symbol, args } => {
            let lbl = kore_to_kast
                .get(symbol.name())
                .map_or(symbol.name(), String::as_str);
            let head = format_kast_label(lbl);
            if args.is_empty() {
                format!("{head}(.KList)")
            } else {
                let rendered_args: Vec<String> = args
                    .iter()
                    .map(|a| render_term_as_kast(a, kore_to_kast, table))
                    .collect();
                format!("{head}({})", rendered_args.join(","))
            }
        }
        other => format!("<other:{other:?}>"),
    }
}

struct ControlCase {
    name: String,
    def_src: String,
    pgm_src: String,
    module: String,
    readings: String,
    expected_answers: Vec<String>,
}

fn parse_toml_string_value(raw: &str) -> Option<String> {
    let trimmed = raw.trim();
    if let Some(inner) = trimmed.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
        let mut out = String::with_capacity(inner.len());
        let mut chars = inner.chars();
        while let Some(c) = chars.next() {
            if c == '\\' {
                match chars.next() {
                    Some('"') => out.push('"'),
                    Some('\\') | None => out.push('\\'),
                    Some('n') => out.push('\n'),
                    Some('r') => out.push('\r'),
                    Some('t') => out.push('\t'),
                    Some(other) => {
                        out.push('\\');
                        out.push(other);
                    }
                }
            } else {
                out.push(c);
            }
        }
        return Some(out);
    }
    None
}

fn load_control_case(case_dir: &Path) -> Option<ControlCase> {
    let toml_path = case_dir.join("kore-k.toml");
    let content = std::fs::read_to_string(&toml_path).ok()?;
    let mut def_src = None;
    let mut pgm_src = None;
    let mut module = None;
    let mut readings = None;
    let mut expected_answers = Vec::new();

    for line in content.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("DEF = ") {
            if let Some(idx) = rest.find("\"$file\" = ") {
                let after = &rest[idx + "\"$file\" = ".len()..];
                let fname = after.trim().trim_end_matches('}').trim();
                if let Some(f) = parse_toml_string_value(fname) {
                    def_src = std::fs::read_to_string(case_dir.join(f)).ok();
                }
            } else if let Some(s) = parse_toml_string_value(rest) {
                def_src = Some(s);
            }
        } else if let Some(rest) = trimmed.strip_prefix("PGM = ") {
            if let Some(idx) = rest.find("\"$file\" = ") {
                let after = &rest[idx + "\"$file\" = ".len()..];
                let fname = after.trim().trim_end_matches('}').trim();
                if let Some(f) = parse_toml_string_value(fname) {
                    pgm_src = std::fs::read_to_string(case_dir.join(f)).ok();
                }
            } else if let Some(s) = parse_toml_string_value(rest) {
                pgm_src = Some(s);
            }
        } else if let Some(rest) = trimmed.strip_prefix("MODULE = ") {
            module = parse_toml_string_value(rest);
        } else if let Some(rest) = trimmed.strip_prefix("READINGS = ") {
            readings = parse_toml_string_value(rest);
        } else if let Some(rest) = trimmed.strip_prefix("ends = ") {
            // Extract every `answer = "..."` inside ends = [...]
            let mut cursor = rest;
            while let Some(pos) = cursor.find("answer = \"") {
                let after = &cursor[pos + "answer = ".len()..];
                // find matching unescaped closing quote
                let mut end_idx = None;
                let mut escaped = false;
                for (i, ch) in after.char_indices().skip(1) {
                    if escaped {
                        escaped = false;
                    } else if ch == '\\' {
                        escaped = true;
                    } else if ch == '"' {
                        end_idx = Some(i);
                        break;
                    }
                }
                if let Some(ei) = end_idx {
                    if let Some(ans) = parse_toml_string_value(&after[..=ei]) {
                        expected_answers.push(ans);
                    }
                    cursor = &after[ei + 1..];
                } else {
                    break;
                }
            }
        }
    }

    Some(ControlCase {
        name: case_dir.file_name()?.to_string_lossy().into_owned(),
        def_src: def_src?,
        pgm_src: pgm_src?,
        module: module?,
        readings: readings?,
        expected_answers,
    })
}

fn split_kast_args(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut in_str = false;
    let mut escaped = false;
    let mut start = 0usize;
    for (i, ch) in s.char_indices() {
        if in_str {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        match ch {
            '"' => in_str = true,
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                parts.push(s[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    let tail = s[start..].trim();
    if !tail.is_empty() {
        parts.push(tail);
    }
    parts
}

fn extract_kast_set_items(expr: &str) -> Option<BTreeSet<String>> {
    let trimmed = expr.trim();
    if trimmed == "`.Set`(.KList)" {
        return Some(BTreeSet::new());
    }
    if let Some(inner) = trimmed
        .strip_prefix("`SetItem`(")
        .and_then(|s| s.strip_suffix(')'))
    {
        let mut set = BTreeSet::new();
        set.insert(inner.to_owned());
        return Some(set);
    }
    if let Some(inner) = trimmed
        .strip_prefix("`_Set_`(")
        .and_then(|s| s.strip_suffix(')'))
    {
        let args = split_kast_args(inner);
        if args.len() != 2 {
            return None;
        }
        let mut left = extract_kast_set_items(args[0])?;
        let right = extract_kast_set_items(args[1])?;
        left.extend(right);
        return Some(left);
    }
    None
}

fn set_wrapped_answer_eq(actual: &str, expected: &str) -> bool {
    for prefix in ["done(", "open(", "nomodel("] {
        if let (Some(a_in), Some(e_in)) = (
            actual.strip_prefix(prefix).and_then(|s| s.strip_suffix(')')),
            expected
                .strip_prefix(prefix)
                .and_then(|s| s.strip_suffix(')')),
        ) && let (Some(a_set), Some(e_set)) =
            (extract_kast_set_items(a_in), extract_kast_set_items(e_in))
        {
            return a_set == e_set;
        }
    }
    false
}

fn answer_matches_expected(actual: &str, expected_list: &[String]) -> bool {
    for exp in expected_list {
        if actual == exp || set_wrapped_answer_eq(actual, exp) {
            return true;
        }
        if (exp == "unsupported(_)" || exp == "unsupported(T)")
            && actual.starts_with("unsupported(")
        {
            return true;
        }
        if exp == "done(_)" && actual.starts_with("done(") {
            return true;
        }
        if (exp == "open(_)" || exp == "open(S)") && actual.starts_with("open(") {
            return true;
        }
        if (exp == "refused(_)" || exp == "refused(R)") && actual.starts_with("refused(") {
            return true;
        }
        if (exp == "nomodel(_)" || exp == "nomodel(S)") && actual.starts_with("nomodel(") {
            return true;
        }
    }
    false
}

#[test]
#[ignore = "loads 28.8 MB frozen kore.k definition.kore"]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end load, hook audit, and internalization benchmark test"
)]
fn benchmark_load_and_internalize_kore_native_definition() {
    let source = std::fs::read_to_string(frozen_definition_path())
        .expect("frozen kore-native-definition.kore must be readable");

    let parse_start = Instant::now();
    let def = parse_definition(&source).expect("definition.kore must parse");
    let parse_elapsed = parse_start.elapsed();

    let mut total_axioms = 0usize;
    let mut total_symbols = 0usize;
    let mut total_hooked_symbols = 0usize;
    let mut total_sorts = 0usize;
    let mut total_hooked_sorts = 0usize;
    let mut declared_hooks: BTreeSet<String> = BTreeSet::new();
    let mut unresolved_hooks: BTreeSet<String> = BTreeSet::new();
    let mut param_sorts: BTreeSet<String> = BTreeSet::new();

    for module in &def.modules {
        for sentence in &module.sentences {
            match sentence {
                Sentence::SortDecl {
                    name, sort_vars, ..
                } => {
                    total_sorts += 1;
                    if !sort_vars.is_empty() {
                        param_sorts.insert(format!("{name}/{}", sort_vars.len()));
                    }
                }
                Sentence::HookedSortDecl {
                    name,
                    sort_vars,
                    attributes,
                } => {
                    total_hooked_sorts += 1;
                    if !sort_vars.is_empty() {
                        param_sorts.insert(format!("hooked:{name}/{}", sort_vars.len()));
                    }
                    if let Some(h) = attributes.string_arg("hook") {
                        declared_hooks.insert(h.to_owned());
                        if lookup_hook(h).is_none() {
                            unresolved_hooks.insert(h.to_owned());
                        }
                    }
                }
                Sentence::SymbolDecl { .. } => {
                    total_symbols += 1;
                }
                Sentence::HookedSymbolDecl { attributes, .. } => {
                    total_hooked_symbols += 1;
                    if let Some(h) = attributes.string_arg("hook") {
                        declared_hooks.insert(h.to_owned());
                        if lookup_hook(h).is_none() {
                            unresolved_hooks.insert(h.to_owned());
                        }
                    }
                }
                Sentence::Axiom { .. } => {
                    total_axioms += 1;
                }
                _ => {}
            }
        }
    }

    println!(
        "Parsed {} bytes in {:.3}s: {} modules, {} sorts ({} hooked, param={:?}), {} symbols ({} hooked), {} axioms",
        source.len(),
        parse_elapsed.as_secs_f64(),
        def.modules.len(),
        total_sorts + total_hooked_sorts,
        total_hooked_sorts,
        param_sorts,
        total_symbols + total_hooked_symbols,
        total_hooked_symbols,
        total_axioms
    );
    println!(
        "Hooks declared: {}, unresolved in kayo-hooks registry: {} ({:?})",
        declared_hooks.len(),
        unresolved_hooks.len(),
        unresolved_hooks
    );

    let intern_start = Instant::now();
    let theory = internalize_kore_definition(&def, "KORE-NATIVE")
        .expect("internalize_kore_definition must succeed");
    let intern_elapsed = intern_start.elapsed();

    let mut by_theory = [0usize; 6];
    for rule in theory.rules.as_ref() {
        let idx = match rule.theory {
            TheoryKind::Rewrite => 0,
            TheoryKind::Function => 1,
            TheoryKind::Simplification => 2,
            TheoryKind::Ceil => 3,
            TheoryKind::Predicate => 4,
            TheoryKind::Anywhere => 5,
        };
        by_theory[idx] += 1;
    }

    println!(
        "Internalized in {:.3}s: {} sorts, {} symbols, {} compiled rules (rewrite={}, function={}, simplification={}, ceil={}, predicate={}, anywhere={})",
        intern_elapsed.as_secs_f64(),
        theory.symbol_table.sort_count(),
        theory.symbol_table.symbol_count(),
        theory.rules.len(),
        by_theory[0],
        by_theory[1],
        by_theory[2],
        by_theory[3],
        by_theory[4],
        by_theory[5],
    );

    let _engine = NativeSymbolicEngine::new(Arc::new(theory), Arc::new(RuntimeConfig::default()));
}

#[test]
#[ignore = "executes real kore/native/controls cases against frozen definition.kore"]
#[expect(
    clippy::too_many_lines,
    reason = "real-corpus parity suite harness reporting throughput and diagnostics"
)]
fn parity_kore_native_controls_suite() {
    let def_path = frozen_definition_path();
    let source = std::fs::read_to_string(&def_path)
        .expect("definition.kore must be readable");
    let def = parse_definition(&source).expect("definition.kore must parse");
    let theory = Arc::new(
        internalize_kore_definition(&def, "KORE-NATIVE")
            .expect("internalize_kore_definition must succeed"),
    );
    let label_map = build_kast_label_map(&def, &theory.symbol_table);
    let kore_to_kast = build_kore_to_kast_label_map(&def);
    let rewriter = RewriteEngine::new(Arc::clone(&theory));

    let limit: usize = std::env::var("KAYO_PARITY_LIMIT")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(10);
    let filter = std::env::var("KAYO_PARITY_FILTER").ok();

    let mut case_dirs: Vec<PathBuf> = std::fs::read_dir(controls_dir_path())
        .expect("controls dir readable")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| {
            p.is_dir()
                && p.join("kore-k.toml").exists()
                && filter.as_ref().is_none_or(|needle| {
                    p.file_name()
                        .and_then(|n| n.to_str())
                        .is_some_and(|name| name.contains(needle.as_str()))
                })
        })
        .collect();
    case_dirs.sort();

    let mut tested = 0usize;
    let mut matched = 0usize;
    let mut skipped_parse = 0usize;
    let mut total_polls = 0u64;
    let mut total_steps = 0u64;
    let mut failure_reasons: BTreeMap<String, usize> = BTreeMap::new();
    let suite_start = Instant::now();

    for case_dir in case_dirs {
        if tested >= limit {
            break;
        }
        let Some(case) = load_control_case(&case_dir) else {
            continue;
        };
        let init_term = match build_init_config(
            &case.def_src,
            &case.pgm_src,
            &case.module,
            &case.readings,
            &label_map,
            &theory.symbol_table,
        ) {
            Ok(term) => term,
            Err(err) => {
                if skipped_parse < 3 {
                    eprintln!("SKIP {} -> {err}", case.name);
                }
                skipped_parse += 1;
                continue;
            }
        };

        tested += 1;
        let case_start = Instant::now();
        let budget = ExecutionBudget {
            max_steps: Some(1_000),
            max_polls: Some(2_500_000),
            max_memory_bytes: None,
            wall_deadline: None,
        };
        let outcome = rewriter
            .search_bfs(
                PatternState::from_term(init_term),
                SearchMode::SinglePath,
                &[],
                ReadingPolicy::strict(),
                budget,
                CoverageConfig::default(),
            )
            .expect("execution must not error");
        let case_ms = case_start.elapsed().as_secs_f64() * 1000.0;
        total_polls += outcome.polls;
        total_steps += outcome.steps;

        let final_state = outcome.states.first();
        let actual_answer = final_state
            .and_then(|s| extract_answer_cell(&s.term))
            .map_or_else(
                || "<no-answer>".to_owned(),
                |cell| render_term_as_kast(unwrap_kseq_single(cell), &kore_to_kast, &theory.symbol_table),
            );

        let is_ok = outcome.stop_reason == StopReason::Finished
            && answer_matches_expected(&actual_answer, &case.expected_answers);
        if is_ok {
            matched += 1;
            if limit <= 20 {
                println!(
                    "PASS {:35} steps={:3} polls={:7} ({:.1} ms) => {}",
                    case.name,
                    outcome.steps,
                    outcome.polls,
                    case_ms,
                    &actual_answer[..actual_answer.len().min(90)]
                );
            }
        } else {
            let reason_key = format!("{:?}", outcome.stop_reason);
            *failure_reasons.entry(reason_key).or_default() += 1;
            let k_preview = final_state
                .and_then(|s| extract_k_cell(&s.term))
                .map(|k| {
                    let rendered = render_term_as_kast(k, &kore_to_kast, &theory.symbol_table);
                    rendered[..rendered.len().min(180)].to_owned()
                })
                .unwrap_or_default();
            println!(
                "FAIL {:35} stop={:?} steps={} polls={} ({:.1} ms)\n  actual:   {}\n  expected: {:?}\n  <k>:      {}",
                case.name,
                outcome.stop_reason,
                outcome.steps,
                outcome.polls,
                case_ms,
                &actual_answer[..actual_answer.len().min(160)],
                case.expected_answers,
                k_preview,
            );
        }
    }

    let elapsed = suite_start.elapsed().as_secs_f64();
    #[expect(clippy::cast_precision_loss, reason = "throughput display metric")]
    let polls_per_sec = if elapsed > 0.0 {
        (total_polls as f64) / elapsed
    } else {
        0.0
    };
    #[expect(clippy::cast_precision_loss, reason = "pass-rate percentage display metric")]
    let pass_pct = if tested > 0 {
        (matched as f64) * 100.0 / (tested as f64)
    } else {
        0.0
    };
    println!(
        "\nSummary: {matched}/{tested} matched ({pass_pct:.1}%), skipped_parse={skipped_parse}, total_steps={total_steps}, total_polls={total_polls}, elapsed={elapsed:.3}s, throughput={polls_per_sec:.0} polls/s, failures={failure_reasons:?}"
    );
}

#[test]
#[ignore = "exercises live Z3 subprocess discharge through NativeSymbolicEngine and real kore.k case"]
#[expect(
    clippy::too_many_lines,
    reason = "inline KORE fixture and end-to-end live Z3 test"
)]
fn live_z3_symbolic_guard_discharge_and_kore_native_end_to_end() {
    let smt_def_src = r#"
    []
    module SMT-TEST
      hooked-sort SortInt{} [hook{}("INT.Int")]
      hooked-sort SortBool{} [hook{}("BOOL.Bool")]
      sort SortState{} []
      hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.gt")]
      hooked-symbol ltInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.lt")]
      symbol sign{}(SortInt{}) : SortInt{} [function{}(), total{}()]
      symbol wrap{}(SortInt{}) : SortState{} [constructor{}()]
      symbol res{}(SortInt{}) : SortState{} [constructor{}()]

      axiom{R}
        \implies{R}(
          \and{R}(
            \equals{SortBool{}, R}(ltInt{}(X:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true")),
            \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())
          ),
          \equals{SortInt{}, R}(
            sign{}(X0:SortInt{}),
            \and{SortInt{}}(\dv{SortInt{}}("-1"), \top{SortInt{}}())
          )
        )
        [priority{}("40")]

      axiom{R}
        \implies{R}(
          \and{R}(
            \equals{SortBool{}, R}(gtInt{}(X:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true")),
            \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())
          ),
          \equals{SortInt{}, R}(
            sign{}(X0:SortInt{}),
            \and{SortInt{}}(\dv{SortInt{}}("1"), \top{SortInt{}}())
          )
        )
        [priority{}("50")]

      axiom{R}
        \implies{R}(
          \and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())),
          \equals{SortInt{}, R}(
            sign{}(X0:SortInt{}),
            \and{SortInt{}}(\dv{SortInt{}}("0"), \top{SortInt{}}())
          )
        )
        [owise{}()]

      axiom{}
        \rewrites{SortState{}}(
          wrap{}(X:SortInt{}),
          res{}(sign{}(X:SortInt{}))
        )
        []
    endmodule []
    "#;

    let smt_def = parse_definition(smt_def_src).expect("smt test def parses");
    let config = RuntimeConfig::new()
        .with_smt_mode(SmtMode::Z3 {
            rlimit: 500_000,
            timeout_ms: Some(5_000),
        })
        .into_arc();
    let engine = NativeSymbolicEngine::from_kore_definition(&smt_def, "SMT-TEST", config)
        .expect("engine initializes");

    // Symbolic state: wrap(X) /\ (gtInt(X, 5) == true)
    // Z3 refutes (X < 0) at priority 40 AND proves (X > 0) at priority 50 -> res(1)!
    let initial_sym = parse_pattern(
        r#"\and{SortState{}}(wrap{}(X:SortInt{}), \equals{SortBool{}, SortState{}}(gtInt{}(X:SortInt{}, \dv{SortInt{}}("5")), \dv{SortBool{}}("true")))"#,
    )
    .expect("symbolic pattern parses");
    let out = engine
        .run(&RunRequest::single_path(initial_sym), &NullTelemetrySink)
        .expect("symbolic Z3 run succeeds");
    assert_eq!(out.stop_reason, StopReason::Finished);
    assert_eq!(out.steps, 1);
    let printed = kayo_kore::print_pattern(&out.states[0], &mut String::new()).is_ok();
    assert!(printed);
    let mut text = String::new();
    let _ = kayo_kore::print_pattern(&out.states[0], &mut text);
    assert!(
        text.contains(r#"res{}(\dv{SortInt{}}("1"))"#),
        "expected Z3 to refute X < 0 and entail X > 0 yielding res(1), got: {text}"
    );
    println!("Live Z3 symbolic guard discharge PASS => {text}");

    // Also run a real kore/native/controls case through full NativeSymbolicEngine::run with Z3 mode!
    let kore_src = std::fs::read_to_string(frozen_definition_path())
        .expect("frozen definition readable");
    let kore_def = parse_definition(&kore_src).expect("frozen definition parses");
    let kore_config = RuntimeConfig::new()
        .with_smt_mode(SmtMode::Z3 {
            rlimit: 500_000,
            timeout_ms: Some(5_000),
        })
        .into_arc();
    let kore_engine =
        NativeSymbolicEngine::from_kore_definition(&kore_def, "KORE-NATIVE", kore_config)
            .expect("kore engine initializes");
    let label_map = build_kast_label_map(&kore_def, &kore_engine.theory().symbol_table);
    let kore_to_kast = build_kore_to_kast_label_map(&kore_def);

    let case_dir = controls_dir_path().join("c1-t409-alone");
    let case = load_control_case(&case_dir).expect("baseline control loads");
    let init_term = build_init_config(
        &case.def_src,
        &case.pgm_src,
        &case.module,
        &case.readings,
        &label_map,
        &kore_engine.theory().symbol_table,
    )
    .expect("init config builds");
    let init_pat = term_to_kore_pattern(&init_term, &kore_engine.theory().symbol_table)
        .expect("init term externalizes");
    let req = RunRequest::single_path(init_pat).with_budget(ExecutionBudget {
        max_steps: Some(1_000),
        max_polls: Some(2_500_000),
        max_memory_bytes: None,
        wall_deadline: None,
    });
    let kore_out = kore_engine
        .run(&req, &NullTelemetrySink)
        .expect("NativeSymbolicEngine::run succeeds");
    assert_eq!(kore_out.stop_reason, StopReason::Finished);
    let final_native = kayo_symbolic::native::native_engine::internalize_kore_pattern(
        &kore_out.states[0],
        &kore_engine.theory().symbol_table,
    )
    .expect("final state re-internalizes");
    let ans = extract_answer_cell(&final_native)
        .map(|cell| {
            render_term_as_kast(
                unwrap_kseq_single(cell),
                &kore_to_kast,
                &kore_engine.theory().symbol_table,
            )
        })
        .expect("answer cell present");
    assert!(
        answer_matches_expected(&ans, &case.expected_answers),
        "mismatch: actual={ans}, expected={:?}",
        case.expected_answers
    );
    println!(
        "NativeSymbolicEngine::run (Z3 enabled) on baseline control PASS: steps={}, polls={}, answer={ans}",
        kore_out.steps, kore_out.polls
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "inline KORE fixture covering short-circuit ite, as-patterns, subsort inj, and maps"
)]
fn short_circuit_ite_as_pattern_subsort_inj_and_collections_symbolic_soundness() {
    let def_src = r#"
    []
    module FAST-NATIVE-TEST
      hooked-sort SortInt{} [hook{}("INT.Int")]
      hooked-sort SortBool{} [hook{}("BOOL.Bool")]
      hooked-sort SortMap{} [hook{}("MAP.Map"), element{}(Lbl'UndsPipe'-'-GT-Unds'{}()), unit{}(Lbl'Stop'Map{}()), concat{}(Lbl'Unds'Map'Unds'{}())]
      sort SortSub{} []
      sort SortMid{} []
      sort SortTop{} []
      symbol inj{From, To}(From) : To [sortInjection{}()]
      axiom{} \exists{SortMid{}}(X:SortSub{}, \equals{SortMid{}, SortMid{}}(inj{SortSub{}, SortMid{}}(X:SortSub{}), Y:SortMid{})) [subsort{SortSub{}, SortMid{}}()]
      axiom{} \exists{SortTop{}}(X:SortMid{}, \equals{SortTop{}, SortTop{}}(inj{SortMid{}, SortTop{}}(X:SortMid{}), Y:SortTop{})) [subsort{SortMid{}, SortTop{}}()]

      hooked-symbol Lblite{S}(SortBool{}, S, S) : S [function{}(), total{}(), hook{}("KEQUAL.ite")]
      hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.eq")]
      hooked-symbol subInt{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.sub")]
      hooked-symbol addInt{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.add")]
      hooked-symbol Lbl'Stop'Map{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
      hooked-symbol Lbl'UndsPipe'-'-GT-Unds'{}(SortInt{}, SortInt{}) : SortMap{} [function{}(), total{}(), hook{}("MAP.element")]
      hooked-symbol Lbl'Unds'Map'Unds'{}(SortMap{}, SortMap{}) : SortMap{} [function{}(), total{}(), hook{}("MAP.concat")]

      symbol leaf{}(SortInt{}) : SortSub{} [constructor{}()]
      symbol fact{}(SortInt{}) : SortInt{} [function{}(), total{}()]
      symbol unwrapMid{}(SortTop{}) : SortInt{} [function{}(), total{}()]
      symbol sumEntry{}(SortMap{}) : SortInt{} [function{}(), total{}()]
      symbol go{}(SortInt{}, SortTop{}, SortMap{}) : SortInt{} [constructor{}()]
      symbol done{}(SortInt{}, SortInt{}, SortInt{}) : SortInt{} [constructor{}()]

      // Recursive function relying on KEQUAL.ite short-circuiting to terminate.
      axiom{R}
        \implies{R}(
          \and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, N:SortInt{}), \top{R}())),
          \equals{SortInt{}, R}(
            fact{}(X0:SortInt{}),
            \and{SortInt{}}(
              Lblite{SortInt{}}(
                eqInt{}(N:SortInt{}, \dv{SortInt{}}("0")),
                \dv{SortInt{}}("1"),
                addInt{}(N:SortInt{}, fact{}(subInt{}(N:SortInt{}, \dv{SortInt{}}("1"))))
              ),
              \top{SortInt{}}()
            )
          )
        )
        [priority{}("50")]

      // Transitive subsort injection match: inj{SortSub, SortTop}(leaf(V)) matches inj{SortMid, SortTop}(M).
      axiom{R}
        \implies{R}(
          \and{R}(\top{R}(), \and{R}(\in{SortTop{}, R}(X0:SortTop{}, inj{SortMid{}, SortTop{}}(M:SortMid{})), \top{R}())),
          \equals{SortInt{}, R}(
            unwrapMid{}(X0:SortTop{}),
            \and{SortInt{}}(
              \dv{SortInt{}}("42"),
              \top{SortInt{}}()
            )
          )
        )
        [priority{}("50")]

      // Map element + rest pattern matching with as-pattern binding.
      axiom{R}
        \implies{R}(
          \and{R}(
            \top{R}(),
            \and{R}(
              \in{SortMap{}, R}(
                X0:SortMap{},
                \and{SortMap{}}(
                  Lbl'Unds'Map'Unds'{}(
                    Lbl'UndsPipe'-'-GT-Unds'{}(\dv{SortInt{}}("1"), V:SortInt{}),
                    Rest:SortMap{}
                  ),
                  Whole:SortMap{}
                )
              ),
              \top{R}()
            )
          ),
          \equals{SortInt{}, R}(
            sumEntry{}(X0:SortMap{}),
            \and{SortInt{}}(V:SortInt{}, \top{SortInt{}}())
          )
        )
        [priority{}("50")]

      axiom{}
        \rewrites{SortInt{}}(
          go{}(N:SortInt{}, T:SortTop{}, M:SortMap{}),
          done{}(fact{}(N:SortInt{}), unwrapMid{}(T:SortTop{}), sumEntry{}(M:SortMap{}))
        )
        []
    endmodule []
    "#;

    let def = parse_definition(def_src).expect("fast test def parses");
    let engine = NativeSymbolicEngine::from_kore_definition(
        &def,
        "FAST-NATIVE-TEST",
        RuntimeConfig::default().into_arc(),
    )
    .expect("engine initializes");

    // Concrete case: fact(4) = 1+4+3+2+1 = 11, unwrapMid(inj{Sub,Top}(leaf(7))) = 42, sumEntry({1->99, 2->5}) = 99.
    let init = parse_pattern(
        r#"go{}(\dv{SortInt{}}("4"), inj{SortSub{}, SortTop{}}(leaf{}(\dv{SortInt{}}("7"))), Lbl'Unds'Map'Unds'{}(Lbl'UndsPipe'-'-GT-Unds'{}(\dv{SortInt{}}("2"), \dv{SortInt{}}("5")), Lbl'UndsPipe'-'-GT-Unds'{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("99"))))"#,
    )
    .expect("init pattern parses");
    let out = engine
        .run(&RunRequest::single_path(init), &NullTelemetrySink)
        .expect("concrete run succeeds");
    assert_eq!(out.stop_reason, StopReason::Finished);
    let mut rendered = String::new();
    kayo_kore::print_pattern(&out.states[0], &mut rendered).expect("print");
    assert_eq!(
        rendered,
        r#"done{}(\dv{SortInt{}}("11"), \dv{SortInt{}}("42"), \dv{SortInt{}}("99"))"#
    );

    // Symbolic preservation: symbolic N in fact(N) stays symbolic and never fabricates concrete values.
    let sym_init = parse_pattern(
        r#"go{}(N:SortInt{}, inj{SortSub{}, SortTop{}}(leaf{}(\dv{SortInt{}}("7"))), Lbl'UndsPipe'-'-GT-Unds'{}(\dv{SortInt{}}("1"), Y:SortInt{}))"#,
    )
    .expect("symbolic pattern parses");
    let sym_out = engine
        .run(&RunRequest::single_path(sym_init), &NullTelemetrySink)
        .expect("symbolic run succeeds");
    assert_eq!(sym_out.stop_reason, StopReason::Finished);
    let mut sym_rendered = String::new();
    kayo_kore::print_pattern(&sym_out.states[0], &mut sym_rendered).expect("print");
    assert!(
        sym_rendered.contains(r#"Lblite{SortInt{}}(eqInt{}(N:SortInt{}, \dv{SortInt{}}("0"))"#)
            && sym_rendered.contains(r#", \dv{SortInt{}}("42"), "#)
            && !sym_rendered.contains("sumEntry"),
        "symbolic state must preserve symbolic N and reduce resolved components: {sym_rendered}"
    );
}
