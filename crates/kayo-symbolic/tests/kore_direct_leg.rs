//! KORE-in-K direct-leg parity runner across all `controls/*.kore` cases.

use std::cmp::Ordering as CmpOrdering;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use kayo_kore::{
    Definition, Identifier, Pattern, Sentence, Sort as KoreSort, Variable, parse_definition,
    parse_pattern, print_pattern, validate_definition, validate_pattern_in_module,
};
use kayo_symbolic::native::SubprocessSmtConfig;
use kayo_symbolic::{
    ExecutionBudget, NativeSymbolicEngine, ReadingPolicy, RunRequest, RuntimeConfig, SmtMode,
    StopReason, SymbolicEngine,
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

fn answers_krust_dir_path() -> Option<PathBuf> {
    std::env::var_os("KAYO_KRUST_ANSWERS_DIR").map(PathBuf::from)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum KrustEndKind {
    Done,
    NoModel,
    Refused,
    Unsupported,
    CouldNotApply,
    Other,
}

#[expect(
    clippy::many_single_char_names,
    reason = "standard FIPS 180-4 SHA-256 register names a..h and schedule w"
)]
fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5, 0x3956_c25b, 0x59f1_11f1, 0x923f_82a4,
        0xab1c_5ed5, 0xd807_aa98, 0x1283_5b01, 0x2431_85be, 0x550c_7dc3, 0x72be_5d74, 0x80de_b1fe,
        0x9bdc_06a7, 0xc19b_f174, 0xe49b_69c1, 0xefbe_4786, 0x0fc1_9dc6, 0x240c_a1cc, 0x2de9_2c6f,
        0x4a74_84aa, 0x5cb0_a9dc, 0x76f9_88da, 0x983e_5152, 0xa831_c66d, 0xb003_27c8, 0xbf59_7fc7,
        0xc6e0_0bf3, 0xd5a7_9147, 0x06ca_6351, 0x1429_2967, 0x27b7_0a85, 0x2e1b_2138, 0x4d2c_6dfc,
        0x5338_0d13, 0x650a_7354, 0x766a_0abb, 0x81c2_c92e, 0x9272_2c85, 0xa2bf_e8a1, 0xa81a_664b,
        0xc24b_8b70, 0xc76c_51a3, 0xd192_e819, 0xd699_0624, 0xf40e_3585, 0x106a_a070, 0x19a4_c116,
        0x1e37_6c08, 0x2748_774c, 0x34b0_bcb5, 0x391c_0cb3, 0x4ed8_aa4a, 0x5b9c_ca4f, 0x682e_6ff3,
        0x748f_82ee, 0x78a5_636f, 0x84c8_7814, 0x8cc7_0208, 0x90be_fffa, 0xa450_6ceb, 0xbef9_a3f7,
        0xc671_78f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = data.to_vec();
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in msg.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (dst, add) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *dst = dst.wrapping_add(add);
        }
    }
    let mut out = String::with_capacity(64);
    for word in h {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{word:08x}");
    }
    out
}

fn push_json_escaped(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                use std::fmt::Write as _;
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn compute_kink_request_sha256(def: &str, module: &str, pgm: &str, readings: &str) -> String {
    let mut json = String::with_capacity(def.len() + pgm.len() + 128);
    json.push_str("{\"inputs\":{\"DEF\":{\"$text\":");
    push_json_escaped(&mut json, def);
    json.push_str("},\"MODULE\":{\"$text\":");
    push_json_escaped(&mut json, module);
    json.push_str("},\"PGM\":{\"$text\":");
    push_json_escaped(&mut json, pgm);
    json.push_str("},\"READINGS\":{\"$text\":");
    push_json_escaped(&mut json, readings);
    json.push_str("}},\"protocol\":\"kink-implementation/6\"}");
    sha256_hex(json.as_bytes())
}

fn load_answers_krust_index() -> BTreeMap<String, KrustEndKind> {
    let mut map = BTreeMap::new();
    let Some(answers_dir) = answers_krust_dir_path() else {
        return map;
    };
    let Ok(entries) = std::fs::read_dir(&answers_dir) else {
        return map;
    };
    for entry in entries.filter_map(Result::ok) {
        let path = entry.path();
        if path.extension().and_then(|e| e.to_str()) != Some("json") {
            continue;
        }
        let Ok(raw) = std::fs::read_to_string(&path) else {
            continue;
        };
        let Some(req_pos) = raw.find("\"request_sha256\":\"") else {
            continue;
        };
        let rest = &raw[req_pos + 18..];
        let Some(end_q) = rest.find('"') else {
            continue;
        };
        let req_hash = rest[..end_q].to_owned();
        let kind = if raw.contains("\\\"answer\\\":\\\"done(") {
            KrustEndKind::Done
        } else if raw.contains("\\\"answer\\\":\\\"nomodel(") {
            KrustEndKind::NoModel
        } else if raw.contains("\\\"end\\\":\\\"answerRefused\\\"") {
            KrustEndKind::Refused
        } else if raw.contains("\\\"end\\\":\\\"answerUnsupported\\\"") {
            KrustEndKind::Unsupported
        } else if raw.contains("\\\"end\\\":\\\"could-not-apply\\\"") {
            KrustEndKind::CouldNotApply
        } else {
            KrustEndKind::Other
        };
        map.insert(req_hash, kind);
    }
    map
}

#[derive(Clone, Debug)]
enum ExpectedOutcome {
    Finals(Vec<String>),
    NoModel,
    Refused,
    Undetermined,
    Unwritable,
    Unsupported,
}

#[derive(Clone, Debug)]
struct DirectControlCase {
    name: String,
    dir: PathBuf,
    def_file: String,
    pgm_file: String,
    module: String,
    readings: String,
    expected: ExpectedOutcome,
}

fn parse_quoted_toml_string(raw: &str) -> Option<(String, &str)> {
    if let Some(after_open) = raw.strip_prefix("'''") {
        let content = after_open.strip_prefix('\n').unwrap_or(after_open);
        let close = content.find("'''")?;
        return Some((content[..close].to_owned(), &content[close + 3..]));
    }
    if let Some(after_open) = raw.strip_prefix("\"\"\"") {
        let content = after_open.strip_prefix('\n').unwrap_or(after_open);
        let close = content.find("\"\"\"")?;
        return Some((content[..close].to_owned(), &content[close + 3..]));
    }
    let mut chars = raw.char_indices();
    let (_, quote) = chars.next()?;
    if quote != '"' && quote != '\'' {
        return None;
    }
    let mut out = String::new();
    let mut escaped = false;
    for (idx, ch) in chars {
        if quote == '"' {
            if escaped {
                match ch {
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    '\\' => out.push('\\'),
                    '"' => out.push('"'),
                    other => {
                        out.push('\\');
                        out.push(other);
                    }
                }
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                return Some((out, &raw[idx + 1..]));
            } else {
                out.push(ch);
            }
        } else if ch == '\'' {
            return Some((out, &raw[idx + 1..]));
        } else {
            out.push(ch);
        }
    }
    None
}

fn parse_string_array(raw: &str) -> Option<Vec<String>> {
    let mut s = raw.trim_start();
    if !s.starts_with('[') {
        return None;
    }
    s = &s[1..];
    let mut items = Vec::new();
    loop {
        s = skip_toml_ws_and_comments(s);
        if s.starts_with(']') {
            return Some(items);
        }
        let (item, rest) = parse_quoted_toml_string(s)?;
        items.push(item);
        s = skip_toml_ws_and_comments(rest);
        if let Some(after_comma) = s.strip_prefix(',') {
            s = after_comma;
        }
    }
}

fn skip_toml_ws_and_comments(mut s: &str) -> &str {
    loop {
        s = s.trim_start();
        if let Some(rest) = s.strip_prefix('#') {
            if let Some(nl) = rest.find('\n') {
                s = &rest[nl + 1..];
            } else {
                return "";
            }
        } else {
            return s;
        }
    }
}

fn strip_argument_triple_quotes(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    let mut rest = input;
    while !rest.is_empty() {
        let Some(pos) = rest.find("argument = '''") else {
            out.push_str(rest);
            break;
        };
        out.push_str(&rest[..pos]);
        out.push_str("argument = \"\"");
        let after_open = &rest[pos + 14..];
        if let Some(close) = after_open.find("'''") {
            rest = &after_open[close + 3..];
        } else {
            break;
        }
    }
    out
}

fn extract_section_fields(section_body: &str) -> BTreeMap<String, String> {
    let mut fields = BTreeMap::new();
    let bytes = section_body.as_bytes();
    let mut i = 0usize;
    let len = bytes.len();
    while i < len {
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len {
            break;
        }
        if bytes[i] == b'#' {
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        let key_start = i;
        while i < len && bytes[i] != b'=' && bytes[i] != b'\n' {
            i += 1;
        }
        if i >= len || bytes[i] != b'=' {
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        let key = section_body[key_start..i].trim().to_owned();
        i += 1;
        while i < len && (bytes[i] == b' ' || bytes[i] == b'\t') {
            i += 1;
        }
        let val_start = i;
        let mut depth = 0i32;
        let mut in_str: Option<(u8, bool)> = None;
        let mut escaped = false;
        while i < len {
            let b = bytes[i];
            if let Some((q, triple)) = in_str {
                if triple {
                    if i + 2 < len && bytes[i] == q && bytes[i + 1] == q && bytes[i + 2] == q {
                        in_str = None;
                        i += 3;
                        continue;
                    }
                } else if q == b'"' && escaped {
                    escaped = false;
                } else if q == b'"' && b == b'\\' {
                    escaped = true;
                } else if b == q {
                    in_str = None;
                }
            } else {
                match b {
                    b'"' | b'\'' => {
                        if i + 2 < len && bytes[i + 1] == b && bytes[i + 2] == b {
                            in_str = Some((b, true));
                            i += 3;
                            continue;
                        }
                        in_str = Some((b, false));
                    }
                    b'[' | b'{' => depth += 1,
                    b']' | b'}' => depth -= 1,
                    b'#' if depth == 0 => break,
                    b'\n' if depth <= 0 => break,
                    _ => {}
                }
            }
            i += 1;
        }
        let val = section_body[val_start..i].trim().to_owned();
        fields.insert(key, val);
        while i < len && bytes[i] != b'\n' {
            i += 1;
        }
    }
    fields
}

fn classify_end_section(fields: &BTreeMap<String, String>) -> Option<ExpectedOutcome> {
    if let Some(raw_finals) = fields.get("finals") {
        return parse_string_array(raw_finals).map(ExpectedOutcome::Finals);
    }
    if fields.contains_key("nomodel") {
        return Some(ExpectedOutcome::NoModel);
    }
    if fields.contains_key("refused") {
        return Some(ExpectedOutcome::Refused);
    }
    if fields.contains_key("undetermined") {
        return Some(ExpectedOutcome::Undetermined);
    }
    if fields.contains_key("unwritable") {
        return Some(ExpectedOutcome::Unwritable);
    }
    if fields.contains_key("unsupported") {
        return Some(ExpectedOutcome::Unsupported);
    }
    None
}

fn parse_end_toml(src: &str) -> Option<(String, ExpectedOutcome)> {
    let cleaned = strip_argument_triple_quotes(src);
    let mut sections: Vec<(String, String)> = Vec::new();
    let mut cur_name = String::new();
    let mut cur_body = String::new();

    for line in cleaned.lines() {
        let trimmed = line.trim();
        if (trimmed.starts_with("[[") && trimmed.ends_with("]]"))
            || (trimmed.starts_with('[') && trimmed.ends_with(']') && !trimmed.starts_with("[["))
        {
            sections.push((std::mem::take(&mut cur_name), std::mem::take(&mut cur_body)));
            trimmed.clone_into(&mut cur_name);
        } else {
            cur_body.push_str(line);
            cur_body.push('\n');
        }
    }
    sections.push((cur_name, cur_body));

    let top_fields = extract_section_fields(&sections[0].1);
    let (module, _) = parse_quoted_toml_string(top_fields.get("module")?)?;

    for (hdr, body) in &sections {
        if hdr == "[default_end]" {
            let fields = extract_section_fields(body);
            if let Some(outcome) = classify_end_section(&fields) {
                return Some((module, outcome));
            }
        }
    }

    let mut fallback: Option<ExpectedOutcome> = None;
    for (hdr, body) in &sections {
        if hdr == "[[end]]" {
            let fields = extract_section_fields(body);
            if let Some(outcome) = classify_end_section(&fields) {
                if !fields.contains_key("readings") {
                    return Some((module, outcome));
                }
                if fallback.is_none() {
                    fallback = Some(outcome);
                }
            }
        }
    }
    fallback.map(|out| (module, out))
}

fn parse_kore_k_inputs(src: &str) -> Option<(String, String, String, String)> {
    let mut def_file = None;
    let mut pgm_file = None;
    let mut module = None;
    let mut readings = String::from("readings{}()");
    for line in src.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("DEF =")
            && let Some(pos) = rest.find("\"$file\"")
        {
            let after = rest[pos + 7..].trim_start().strip_prefix('=')?.trim_start();
            def_file = parse_quoted_toml_string(after).map(|(s, _)| s);
        } else if let Some(rest) = t.strip_prefix("PGM =")
            && let Some(pos) = rest.find("\"$file\"")
        {
            let after = rest[pos + 7..].trim_start().strip_prefix('=')?.trim_start();
            pgm_file = parse_quoted_toml_string(after).map(|(s, _)| s);
        } else if let Some(rest) = t.strip_prefix("MODULE =") {
            module = parse_quoted_toml_string(rest.trim_start()).map(|(s, _)| s);
        } else if let Some(rest) = t.strip_prefix("READINGS =")
            && let Some((r, _)) = parse_quoted_toml_string(rest.trim_start())
        {
            readings = r;
        }
    }
    Some((def_file?, pgm_file?, module?, readings))
}

fn load_direct_case(dir: &Path) -> Option<DirectControlCase> {
    let name = dir.file_name()?.to_str()?.to_owned();
    let end_src = std::fs::read_to_string(dir.join("end.toml")).ok()?;
    let kore_k_src = std::fs::read_to_string(dir.join("kore-k.toml")).ok()?;
    let (end_module, expected) = parse_end_toml(&end_src)?;
    let (def_file, pgm_file, kore_k_module, readings) = parse_kore_k_inputs(&kore_k_src)?;
    let module = if kore_k_module.is_empty() {
        end_module
    } else {
        kore_k_module
    };
    Some(DirectControlCase {
        name,
        dir: dir.to_path_buf(),
        def_file,
        pgm_file,
        module,
        readings,
        expected,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CollKind {
    List,
    Set,
    Map,
}

#[derive(Default)]
struct CollNormTable {
    concat_info: BTreeMap<String, (CollKind, Option<String>)>,
}

fn collect_coll_norm_table(def: &Definition) -> CollNormTable {
    let mut sort_kind: BTreeMap<String, CollKind> = BTreeMap::new();
    let mut sort_unit: BTreeMap<String, String> = BTreeMap::new();
    let mut sort_concat: BTreeMap<String, String> = BTreeMap::new();
    let mut concat_by_hook: Vec<(String, CollKind, String)> = Vec::new();
    let mut unit_by_hook: BTreeMap<String, String> = BTreeMap::new();

    for module in &def.modules {
        for sentence in &module.sentences {
            match sentence {
                Sentence::HookedSortDecl {
                    name,
                    sort_vars,
                    attributes,
                } if sort_vars.is_empty() => {
                    if let Some(hook) = attributes.string_arg("hook") {
                        let kind = match hook {
                            "LIST.List" => Some(CollKind::List),
                            "SET.Set" => Some(CollKind::Set),
                            "MAP.Map" => Some(CollKind::Map),
                            _ => None,
                        };
                        if let Some(k) = kind {
                            sort_kind.insert(name.as_str().to_owned(), k);
                        }
                    }
                }
                Sentence::HookedSymbolDecl {
                    symbol,
                    sort_vars,
                    result_sort,
                    attributes,
                    ..
                } if sort_vars.is_empty() => {
                    let KoreSort::Actual {
                        name: res_sort_name,
                        args,
                    } = result_sort
                    else {
                        continue;
                    };
                    if !args.is_empty() {
                        continue;
                    }
                    let Some(hook) = attributes.string_arg("hook") else {
                        continue;
                    };
                    match hook {
                        "LIST.concat" => concat_by_hook.push((
                            symbol.as_str().to_owned(),
                            CollKind::List,
                            res_sort_name.as_str().to_owned(),
                        )),
                        "SET.concat" => concat_by_hook.push((
                            symbol.as_str().to_owned(),
                            CollKind::Set,
                            res_sort_name.as_str().to_owned(),
                        )),
                        "MAP.concat" => concat_by_hook.push((
                            symbol.as_str().to_owned(),
                            CollKind::Map,
                            res_sort_name.as_str().to_owned(),
                        )),
                        "LIST.unit" | "SET.unit" | "MAP.unit" => {
                            unit_by_hook.insert(
                                res_sort_name.as_str().to_owned(),
                                symbol.as_str().to_owned(),
                            );
                        }
                        _ => {}
                    }
                    if matches!(hook, "LIST.concat" | "SET.concat" | "MAP.concat") {
                        sort_concat.insert(
                            res_sort_name.as_str().to_owned(),
                            symbol.as_str().to_owned(),
                        );
                    }
                    if matches!(hook, "LIST.unit" | "SET.unit" | "MAP.unit") {
                        sort_unit.insert(
                            res_sort_name.as_str().to_owned(),
                            symbol.as_str().to_owned(),
                        );
                    }
                }
                _ => {}
            }
        }
    }

    let mut table = CollNormTable::default();
    for (concat_sym, kind, sort_name) in concat_by_hook {
        if sort_kind.get(&sort_name) == Some(&kind) {
            let unit = unit_by_hook
                .get(&sort_name)
                .or_else(|| sort_unit.get(&sort_name))
                .cloned();
            table.concat_info.insert(concat_sym, (kind, unit));
        }
    }
    table
}

fn collect_free_var_names(pat: &Pattern, bound: &BTreeSet<(String, bool)>, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::ElementVariable { name, .. } => {
            if !bound.contains(&(name.as_str().to_owned(), false)) {
                out.insert(name.as_str().to_owned());
            }
        }
        Pattern::SetVariable { name, .. } => {
            if !bound.contains(&(name.as_str().to_owned(), true)) {
                out.insert(name.as_str().to_owned());
            }
        }
        Pattern::Application { args, .. }
        | Pattern::And { args, .. }
        | Pattern::Or { args, .. }
        | Pattern::LeftAssoc { args, .. }
        | Pattern::RightAssoc { args, .. } => {
            for a in args {
                collect_free_var_names(a, bound, out);
            }
        }
        Pattern::Not { arg, .. }
        | Pattern::Next { arg, .. }
        | Pattern::Ceil { arg, .. }
        | Pattern::Floor { arg, .. } => collect_free_var_names(arg, bound, out),
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Rewrites { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. } => {
            collect_free_var_names(left, bound, out);
            collect_free_var_names(right, bound, out);
        }
        Pattern::Exists { variable, body, .. } | Pattern::Forall { variable, body, .. } => {
            let mut next = bound.clone();
            next.insert((variable.name.as_str().to_owned(), false));
            collect_free_var_names(body, &next, out);
        }
        Pattern::Mu { variable, body } | Pattern::Nu { variable, body } => {
            let mut next = bound.clone();
            next.insert((variable.name.as_str().to_owned(), true));
            collect_free_var_names(body, &next, out);
        }
        Pattern::Top { .. }
        | Pattern::Bottom { .. }
        | Pattern::DomainValue { .. }
        | Pattern::StringLiteral(_) => {}
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "SCHEMA 2.3 alpha renaming traverses all KORE Pattern binder and connective variants"
)]
fn alpha_rename_bound(
    pat: &Pattern,
    fixed_free: &BTreeSet<String>,
    env: &BTreeMap<(String, bool), String>,
    next_idx: &mut usize,
) -> Pattern {
    let alloc_name = |is_set: bool, next_idx: &mut usize| -> String {
        loop {
            let candidate = if is_set {
                format!("@VarAlpha{}", *next_idx)
            } else {
                format!("VarAlpha{}", *next_idx)
            };
            *next_idx += 1;
            if !fixed_free.contains(&candidate) {
                return candidate;
            }
        }
    };
    match pat {
        Pattern::ElementVariable { name, sort } => {
            let new_name = env
                .get(&(name.as_str().to_owned(), false))
                .map_or_else(|| name.clone(), |s| Identifier::new(s.as_str()));
            Pattern::ElementVariable {
                name: new_name,
                sort: sort.clone(),
            }
        }
        Pattern::SetVariable { name, sort } => {
            let new_name = env
                .get(&(name.as_str().to_owned(), true))
                .map_or_else(|| name.clone(), |s| Identifier::new(s.as_str()));
            Pattern::SetVariable {
                name: new_name,
                sort: sort.clone(),
            }
        }
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } => Pattern::Application {
            symbol: symbol.clone(),
            sort_args: sort_args.clone(),
            args: args
                .iter()
                .map(|a| alpha_rename_bound(a, fixed_free, env, next_idx))
                .collect(),
        },
        Pattern::And { sort, args } => Pattern::And {
            sort: sort.clone(),
            args: args
                .iter()
                .map(|a| alpha_rename_bound(a, fixed_free, env, next_idx))
                .collect(),
        },
        Pattern::Or { sort, args } => Pattern::Or {
            sort: sort.clone(),
            args: args
                .iter()
                .map(|a| alpha_rename_bound(a, fixed_free, env, next_idx))
                .collect(),
        },
        Pattern::Not { sort, arg } => Pattern::Not {
            sort: sort.clone(),
            arg: Box::new(alpha_rename_bound(arg, fixed_free, env, next_idx)),
        },
        Pattern::Next { sort, arg } => Pattern::Next {
            sort: sort.clone(),
            arg: Box::new(alpha_rename_bound(arg, fixed_free, env, next_idx)),
        },
        Pattern::Ceil {
            operand_sort,
            result_sort,
            arg,
        } => Pattern::Ceil {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            arg: Box::new(alpha_rename_bound(arg, fixed_free, env, next_idx)),
        },
        Pattern::Floor {
            operand_sort,
            result_sort,
            arg,
        } => Pattern::Floor {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            arg: Box::new(alpha_rename_bound(arg, fixed_free, env, next_idx)),
        },
        Pattern::Implies { sort, left, right } => Pattern::Implies {
            sort: sort.clone(),
            left: Box::new(alpha_rename_bound(left, fixed_free, env, next_idx)),
            right: Box::new(alpha_rename_bound(right, fixed_free, env, next_idx)),
        },
        Pattern::Iff { sort, left, right } => Pattern::Iff {
            sort: sort.clone(),
            left: Box::new(alpha_rename_bound(left, fixed_free, env, next_idx)),
            right: Box::new(alpha_rename_bound(right, fixed_free, env, next_idx)),
        },
        Pattern::Rewrites { sort, left, right } => Pattern::Rewrites {
            sort: sort.clone(),
            left: Box::new(alpha_rename_bound(left, fixed_free, env, next_idx)),
            right: Box::new(alpha_rename_bound(right, fixed_free, env, next_idx)),
        },
        Pattern::Equals {
            operand_sort,
            result_sort,
            left,
            right,
        } => Pattern::Equals {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            left: Box::new(alpha_rename_bound(left, fixed_free, env, next_idx)),
            right: Box::new(alpha_rename_bound(right, fixed_free, env, next_idx)),
        },
        Pattern::In {
            operand_sort,
            result_sort,
            left,
            right,
        } => Pattern::In {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            left: Box::new(alpha_rename_bound(left, fixed_free, env, next_idx)),
            right: Box::new(alpha_rename_bound(right, fixed_free, env, next_idx)),
        },
        Pattern::Exists {
            sort,
            variable,
            body,
        } => {
            let fresh = alloc_name(false, next_idx);
            let mut next_env = env.clone();
            next_env.insert((variable.name.as_str().to_owned(), false), fresh.clone());
            Pattern::Exists {
                sort: sort.clone(),
                variable: Box::new(Variable {
                    kind: variable.kind,
                    name: Identifier::new(fresh.as_str()),
                    sort: variable.sort.clone(),
                }),
                body: Box::new(alpha_rename_bound(body, fixed_free, &next_env, next_idx)),
            }
        }
        Pattern::Forall {
            sort,
            variable,
            body,
        } => {
            let fresh = alloc_name(false, next_idx);
            let mut next_env = env.clone();
            next_env.insert((variable.name.as_str().to_owned(), false), fresh.clone());
            Pattern::Forall {
                sort: sort.clone(),
                variable: Box::new(Variable {
                    kind: variable.kind,
                    name: Identifier::new(fresh.as_str()),
                    sort: variable.sort.clone(),
                }),
                body: Box::new(alpha_rename_bound(body, fixed_free, &next_env, next_idx)),
            }
        }
        Pattern::Mu { variable, body } => {
            let fresh = alloc_name(true, next_idx);
            let mut next_env = env.clone();
            next_env.insert((variable.name.as_str().to_owned(), true), fresh.clone());
            Pattern::Mu {
                variable: Box::new(Variable {
                    kind: variable.kind,
                    name: Identifier::new(fresh.as_str()),
                    sort: variable.sort.clone(),
                }),
                body: Box::new(alpha_rename_bound(body, fixed_free, &next_env, next_idx)),
            }
        }
        Pattern::Nu { variable, body } => {
            let fresh = alloc_name(true, next_idx);
            let mut next_env = env.clone();
            next_env.insert((variable.name.as_str().to_owned(), true), fresh.clone());
            Pattern::Nu {
                variable: Box::new(Variable {
                    kind: variable.kind,
                    name: Identifier::new(fresh.as_str()),
                    sort: variable.sort.clone(),
                }),
                body: Box::new(alpha_rename_bound(body, fixed_free, &next_env, next_idx)),
            }
        }
        other => other.clone(),
    }
}

fn schema_cmp_sort(a: &KoreSort, b: &KoreSort) -> CmpOrdering {
    match (a, b) {
        (KoreSort::Variable(na), KoreSort::Variable(nb)) => na.as_str().cmp(nb.as_str()),
        (KoreSort::Variable(_), KoreSort::Actual { .. }) => CmpOrdering::Less,
        (KoreSort::Actual { .. }, KoreSort::Variable(_)) => CmpOrdering::Greater,
        (
            KoreSort::Actual { name: na, args: aa },
            KoreSort::Actual { name: nb, args: ab },
        ) => na
            .as_str()
            .cmp(nb.as_str())
            .then_with(|| schema_cmp_sorts(aa, ab)),
    }
}

fn schema_cmp_sorts(a: &[KoreSort], b: &[KoreSort]) -> CmpOrdering {
    for (sa, sb) in a.iter().zip(b.iter()) {
        let ord = schema_cmp_sort(sa, sb);
        if ord != CmpOrdering::Equal {
            return ord;
        }
    }
    a.len().cmp(&b.len())
}

fn schema_variant_rank(p: &Pattern) -> u8 {
    match p {
        Pattern::StringLiteral(_) => 0,
        Pattern::ElementVariable { .. } | Pattern::SetVariable { .. } => 1,
        Pattern::Application { .. } => 2,
        Pattern::Top { .. } => 3,
        Pattern::Bottom { .. } => 4,
        Pattern::And { .. } => 5,
        Pattern::Or { .. } => 6,
        Pattern::Not { .. } => 7,
        Pattern::Next { .. } => 8,
        Pattern::Implies { .. } => 9,
        Pattern::Iff { .. } => 10,
        Pattern::Rewrites { .. } => 11,
        Pattern::Exists { .. } => 12,
        Pattern::Forall { .. } => 13,
        Pattern::Mu { .. } => 14,
        Pattern::Nu { .. } => 15,
        Pattern::Ceil { .. } => 16,
        Pattern::Floor { .. } => 17,
        Pattern::Equals { .. } => 18,
        Pattern::In { .. } => 19,
        Pattern::DomainValue { .. } => 20,
        Pattern::LeftAssoc { .. } => 21,
        Pattern::RightAssoc { .. } => 22,
    }
}

fn schema_cmp_var(a: &Variable, b: &Variable) -> CmpOrdering {
    let ka = matches!(a.kind, kayo_kore::VariableKind::Set);
    let kb = matches!(b.kind, kayo_kore::VariableKind::Set);
    ka.cmp(&kb)
        .then_with(|| a.name.as_str().cmp(b.name.as_str()))
        .then_with(|| schema_cmp_sort(&a.sort, &b.sort))
}

fn schema_cmp_patterns(a: &[Pattern], b: &[Pattern]) -> CmpOrdering {
    for (pa, pb) in a.iter().zip(b.iter()) {
        let ord = schema_cmp_pattern(pa, pb);
        if ord != CmpOrdering::Equal {
            return ord;
        }
    }
    a.len().cmp(&b.len())
}

#[expect(
    clippy::too_many_lines,
    reason = "SCHEMA.md 2.3 total order across all KORE Pattern AST variants"
)]
fn schema_cmp_pattern(a: &Pattern, b: &Pattern) -> CmpOrdering {
    let ra = schema_variant_rank(a);
    let rb = schema_variant_rank(b);
    if ra != rb {
        return ra.cmp(&rb);
    }
    match (a, b) {
        (Pattern::StringLiteral(sa), Pattern::StringLiteral(sb)) => sa.as_bytes().cmp(sb.as_bytes()),
        (
            Pattern::ElementVariable {
                name: na,
                sort: sa,
            },
            Pattern::ElementVariable {
                name: nb,
                sort: sb,
            },
        ) => na
            .as_str()
            .cmp(nb.as_str())
            .then_with(|| schema_cmp_sort(sa, sb)),
        (Pattern::ElementVariable { .. }, Pattern::SetVariable { .. }) => CmpOrdering::Less,
        (Pattern::SetVariable { .. }, Pattern::ElementVariable { .. }) => CmpOrdering::Greater,
        (
            Pattern::SetVariable {
                name: na,
                sort: sa,
            },
            Pattern::SetVariable {
                name: nb,
                sort: sb,
            },
        ) => na
            .as_str()
            .cmp(nb.as_str())
            .then_with(|| schema_cmp_sort(sa, sb)),
        (
            Pattern::Application {
                symbol: sa,
                sort_args: ssa,
                args: aa,
            },
            Pattern::Application {
                symbol: sb,
                sort_args: ssb,
                args: ab,
            },
        ) => sa
            .as_str()
            .as_bytes()
            .cmp(sb.as_str().as_bytes())
            .then_with(|| schema_cmp_sorts(ssa, ssb))
            .then_with(|| schema_cmp_patterns(aa, ab)),
        (Pattern::Top { sort: sa }, Pattern::Top { sort: sb })
        | (Pattern::Bottom { sort: sa }, Pattern::Bottom { sort: sb }) => schema_cmp_sort(sa, sb),
        (
            Pattern::And { sort: sa, args: aa },
            Pattern::And { sort: sb, args: ab },
        )
        | (
            Pattern::Or { sort: sa, args: aa },
            Pattern::Or { sort: sb, args: ab },
        ) => schema_cmp_sort(sa, sb).then_with(|| schema_cmp_patterns(aa, ab)),
        (
            Pattern::Not { sort: sa, arg: aa },
            Pattern::Not { sort: sb, arg: ab },
        )
        | (
            Pattern::Next { sort: sa, arg: aa },
            Pattern::Next { sort: sb, arg: ab },
        ) => schema_cmp_sort(sa, sb).then_with(|| schema_cmp_pattern(aa, ab)),
        (
            Pattern::Implies {
                sort: sa,
                left: la,
                right: ra,
            },
            Pattern::Implies {
                sort: sb,
                left: lb,
                right: rb,
            },
        )
        | (
            Pattern::Iff {
                sort: sa,
                left: la,
                right: ra,
            },
            Pattern::Iff {
                sort: sb,
                left: lb,
                right: rb,
            },
        )
        | (
            Pattern::Rewrites {
                sort: sa,
                left: la,
                right: ra,
            },
            Pattern::Rewrites {
                sort: sb,
                left: lb,
                right: rb,
            },
        ) => schema_cmp_sort(sa, sb)
            .then_with(|| schema_cmp_pattern(la, lb))
            .then_with(|| schema_cmp_pattern(ra, rb)),
        (
            Pattern::Exists {
                sort: sa,
                variable: va,
                body: ba,
            },
            Pattern::Exists {
                sort: sb,
                variable: vb,
                body: bb,
            },
        )
        | (
            Pattern::Forall {
                sort: sa,
                variable: va,
                body: ba,
            },
            Pattern::Forall {
                sort: sb,
                variable: vb,
                body: bb,
            },
        ) => schema_cmp_sort(sa, sb)
            .then_with(|| schema_cmp_var(va, vb))
            .then_with(|| schema_cmp_pattern(ba, bb)),
        (
            Pattern::Mu {
                variable: va,
                body: ba,
            },
            Pattern::Mu {
                variable: vb,
                body: bb,
            },
        )
        | (
            Pattern::Nu {
                variable: va,
                body: ba,
            },
            Pattern::Nu {
                variable: vb,
                body: bb,
            },
        ) => schema_cmp_var(va, vb).then_with(|| schema_cmp_pattern(ba, bb)),
        (
            Pattern::Ceil {
                operand_sort: osa,
                result_sort: rsa,
                arg: aa,
            },
            Pattern::Ceil {
                operand_sort: osb,
                result_sort: rsb,
                arg: ab,
            },
        )
        | (
            Pattern::Floor {
                operand_sort: osa,
                result_sort: rsa,
                arg: aa,
            },
            Pattern::Floor {
                operand_sort: osb,
                result_sort: rsb,
                arg: ab,
            },
        ) => schema_cmp_sort(osa, osb)
            .then_with(|| schema_cmp_sort(rsa, rsb))
            .then_with(|| schema_cmp_pattern(aa, ab)),
        (
            Pattern::Equals {
                operand_sort: osa,
                result_sort: rsa,
                left: la,
                right: ra,
            },
            Pattern::Equals {
                operand_sort: osb,
                result_sort: rsb,
                left: lb,
                right: rb,
            },
        )
        | (
            Pattern::In {
                operand_sort: osa,
                result_sort: rsa,
                left: la,
                right: ra,
            },
            Pattern::In {
                operand_sort: osb,
                result_sort: rsb,
                left: lb,
                right: rb,
            },
        ) => schema_cmp_sort(osa, osb)
            .then_with(|| schema_cmp_sort(rsa, rsb))
            .then_with(|| schema_cmp_pattern(la, lb))
            .then_with(|| schema_cmp_pattern(ra, rb)),
        (
            Pattern::DomainValue {
                sort: sa,
                value: va,
            },
            Pattern::DomainValue {
                sort: sb,
                value: vb,
            },
        ) => schema_cmp_sort(sa, sb).then_with(|| va.cmp(vb)),
        _ => CmpOrdering::Equal,
    }
}

fn is_schema_term_operand(pat: &Pattern) -> bool {
    matches!(
        pat,
        Pattern::Application { .. }
            | Pattern::ElementVariable { .. }
            | Pattern::DomainValue { .. }
    )
}

fn term_contains_through_apps(haystack: &Pattern, needle: &Pattern) -> bool {
    if haystack == needle {
        return true;
    }
    if let Pattern::Application { args, .. } = haystack {
        return args.iter().any(|a| term_contains_through_apps(a, needle));
    }
    false
}

fn flatten_concat_operands(pat: &Pattern, concat_sym: &str, out: &mut Vec<Pattern>) {
    if let Pattern::Application {
        symbol,
        sort_args,
        args,
    } = pat
        && symbol.as_str() == concat_sym
        && sort_args.is_empty()
        && args.len() == 2
    {
        flatten_concat_operands(&args[0], concat_sym, out);
        flatten_concat_operands(&args[1], concat_sym, out);
    } else {
        out.push(pat.clone());
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "SCHEMA.md 2.3 bottom-up end normalizer (C, A1-A6, N1, E1, Absorption)"
)]
fn normalize_schema_pattern(
    pat: &Pattern,
    coll: &CollNormTable,
    fixed_free: &BTreeSet<String>,
) -> Pattern {
    let key_of = |p: &Pattern| -> Pattern {
        let mut idx = 0;
        alpha_rename_bound(p, fixed_free, &BTreeMap::new(), &mut idx)
    };
    match pat {
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } => {
            let norm_args: Vec<Pattern> = args
                .iter()
                .map(|a| normalize_schema_pattern(a, coll, fixed_free))
                .collect();
            if sort_args.is_empty()
                && norm_args.len() == 2
                && let Some((kind, unit_opt)) = coll.concat_info.get(symbol.as_str())
            {
                let mut operands = Vec::new();
                for arg in &norm_args {
                    flatten_concat_operands(arg, symbol.as_str(), &mut operands);
                }
                if let Some(unit_sym) = unit_opt {
                    operands.retain(|op| {
                        !matches!(
                            op,
                            Pattern::Application {
                                symbol: s,
                                sort_args: sa,
                                args: a,
                            } if s.as_str() == unit_sym && sa.is_empty() && a.is_empty()
                        )
                    });
                }
                if operands.is_empty() {
                    if let Some(unit_sym) = unit_opt {
                        return Pattern::Application {
                            symbol: Identifier::new(unit_sym.as_str()),
                            sort_args: Box::new([]),
                            args: Box::new([]),
                        };
                    }
                } else if operands.len() == 1 {
                    return operands.pop().expect("len 1");
                }
                if matches!(kind, CollKind::Set | CollKind::Map) {
                    let mut keyed: Vec<(bool, Pattern, Pattern)> = operands
                        .into_iter()
                        .map(|op| {
                            let is_rest = matches!(op, Pattern::ElementVariable { .. });
                            let k = key_of(&op);
                            (is_rest, k, op)
                        })
                        .collect();
                    keyed.sort_by(|(ra, ka, _), (rb, kb, _)| {
                        ra.cmp(rb).then_with(|| schema_cmp_pattern(ka, kb))
                    });
                    operands = keyed.into_iter().map(|(_, _, op)| op).collect();
                }
                let mut iter = operands.into_iter().rev();
                let mut acc = iter.next().expect("nonempty");
                for left in iter {
                    acc = Pattern::Application {
                        symbol: symbol.clone(),
                        sort_args: Box::new([]),
                        args: Box::new([left, acc]),
                    };
                }
                return acc;
            }
            Pattern::Application {
                symbol: symbol.clone(),
                sort_args: sort_args.clone(),
                args: norm_args.into_boxed_slice(),
            }
        }
        Pattern::Not { sort, arg } => {
            let inner = normalize_schema_pattern(arg, coll, fixed_free);
            match &inner {
                Pattern::Not { sort: s2, arg: a2 } if s2 == sort => (**a2).clone(),
                Pattern::Top { sort: s2 } if s2 == sort => Pattern::Bottom { sort: sort.clone() },
                Pattern::Bottom { sort: s2 } if s2 == sort => Pattern::Top { sort: sort.clone() },
                _ => Pattern::Not {
                    sort: sort.clone(),
                    arg: Box::new(inner),
                },
            }
        }
        Pattern::Equals {
            operand_sort,
            result_sort,
            left,
            right,
        } => {
            let l = normalize_schema_pattern(left, coll, fixed_free);
            let r = normalize_schema_pattern(right, coll, fixed_free);
            if l == r {
                return Pattern::Top {
                    sort: result_sort.clone(),
                };
            }
            let (first, second) =
                if schema_cmp_pattern(&key_of(&l), &key_of(&r)) == CmpOrdering::Greater {
                    (r, l)
                } else {
                    (l, r)
                };
            Pattern::Equals {
                operand_sort: operand_sort.clone(),
                result_sort: result_sort.clone(),
                left: Box::new(first),
                right: Box::new(second),
            }
        }
        Pattern::And { sort, args } => {
            let mut flat = Vec::new();
            for a in args {
                let na = normalize_schema_pattern(a, coll, fixed_free);
                match &na {
                    Pattern::And {
                        sort: s2,
                        args: inner,
                    } if s2 == sort => flat.extend(inner.iter().cloned()),
                    Pattern::Bottom { sort: s2 } if s2 == sort => {
                        return Pattern::Bottom { sort: sort.clone() };
                    }
                    Pattern::Top { sort: s2 } if s2 == sort => {}
                    _ => flat.push(na),
                }
            }
            let term_ops: Vec<Pattern> = flat
                .iter()
                .filter(|p| is_schema_term_operand(p))
                .cloned()
                .collect();
            if !term_ops.is_empty() {
                flat.retain(|op| {
                    if let Pattern::Ceil { arg, .. } = op {
                        !term_ops
                            .iter()
                            .any(|t| term_contains_through_apps(t, arg))
                    } else {
                        true
                    }
                });
            }
            let mut keyed: Vec<(Pattern, Pattern)> =
                flat.into_iter().map(|op| (key_of(&op), op)).collect();
            keyed.sort_by(|(ka, _), (kb, _)| schema_cmp_pattern(ka, kb));
            let mut deduped: Vec<Pattern> = Vec::with_capacity(keyed.len());
            for (_, op) in keyed {
                if !deduped.contains(&op) {
                    deduped.push(op);
                }
            }
            match deduped.len() {
                0 => Pattern::Top { sort: sort.clone() },
                1 => deduped.pop().expect("len 1"),
                _ => Pattern::And {
                    sort: sort.clone(),
                    args: deduped.into_boxed_slice(),
                },
            }
        }
        Pattern::Or { sort, args } => {
            let mut flat = Vec::new();
            for a in args {
                let na = normalize_schema_pattern(a, coll, fixed_free);
                match &na {
                    Pattern::Or {
                        sort: s2,
                        args: inner,
                    } if s2 == sort => flat.extend(inner.iter().cloned()),
                    Pattern::Top { sort: s2 } if s2 == sort => {
                        return Pattern::Top { sort: sort.clone() };
                    }
                    Pattern::Bottom { sort: s2 } if s2 == sort => {}
                    _ => flat.push(na),
                }
            }
            let mut keyed: Vec<(Pattern, Pattern)> =
                flat.into_iter().map(|op| (key_of(&op), op)).collect();
            keyed.sort_by(|(ka, _), (kb, _)| schema_cmp_pattern(ka, kb));
            let mut deduped: Vec<Pattern> = Vec::with_capacity(keyed.len());
            for (_, op) in keyed {
                if !deduped.contains(&op) {
                    deduped.push(op);
                }
            }
            match deduped.len() {
                0 => Pattern::Bottom { sort: sort.clone() },
                1 => deduped.pop().expect("len 1"),
                _ => Pattern::Or {
                    sort: sort.clone(),
                    args: deduped.into_boxed_slice(),
                },
            }
        }
        Pattern::Ceil {
            operand_sort,
            result_sort,
            arg,
        } => Pattern::Ceil {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            arg: Box::new(normalize_schema_pattern(arg, coll, fixed_free)),
        },
        Pattern::Floor {
            operand_sort,
            result_sort,
            arg,
        } => Pattern::Floor {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            arg: Box::new(normalize_schema_pattern(arg, coll, fixed_free)),
        },
        Pattern::In {
            operand_sort,
            result_sort,
            left,
            right,
        } => Pattern::In {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            left: Box::new(normalize_schema_pattern(left, coll, fixed_free)),
            right: Box::new(normalize_schema_pattern(right, coll, fixed_free)),
        },
        Pattern::Implies { sort, left, right } => Pattern::Implies {
            sort: sort.clone(),
            left: Box::new(normalize_schema_pattern(left, coll, fixed_free)),
            right: Box::new(normalize_schema_pattern(right, coll, fixed_free)),
        },
        Pattern::Iff { sort, left, right } => Pattern::Iff {
            sort: sort.clone(),
            left: Box::new(normalize_schema_pattern(left, coll, fixed_free)),
            right: Box::new(normalize_schema_pattern(right, coll, fixed_free)),
        },
        Pattern::Next { sort, arg } => Pattern::Next {
            sort: sort.clone(),
            arg: Box::new(normalize_schema_pattern(arg, coll, fixed_free)),
        },
        Pattern::Rewrites { sort, left, right } => Pattern::Rewrites {
            sort: sort.clone(),
            left: Box::new(normalize_schema_pattern(left, coll, fixed_free)),
            right: Box::new(normalize_schema_pattern(right, coll, fixed_free)),
        },
        Pattern::Exists {
            sort,
            variable,
            body,
        } => Pattern::Exists {
            sort: sort.clone(),
            variable: variable.clone(),
            body: Box::new(normalize_schema_pattern(body, coll, fixed_free)),
        },
        Pattern::Forall {
            sort,
            variable,
            body,
        } => Pattern::Forall {
            sort: sort.clone(),
            variable: variable.clone(),
            body: Box::new(normalize_schema_pattern(body, coll, fixed_free)),
        },
        Pattern::Mu { variable, body } => Pattern::Mu {
            variable: variable.clone(),
            body: Box::new(normalize_schema_pattern(body, coll, fixed_free)),
        },
        Pattern::Nu { variable, body } => Pattern::Nu {
            variable: variable.clone(),
            body: Box::new(normalize_schema_pattern(body, coll, fixed_free)),
        },
        other => other.clone(),
    }
}

fn canonical_pattern_key(pat: &Pattern) -> String {
    let mut buf = String::new();
    print_pattern(pat, &mut buf).expect("pattern prints");
    buf
}

fn push_normalized_final(
    pat: &Pattern,
    coll: &CollNormTable,
    fixed_free: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    let norm = normalize_schema_pattern(pat, coll, fixed_free);
    match &norm {
        Pattern::Bottom { .. } => {}
        Pattern::Or { args, .. } => {
            for disjunct in args {
                if !matches!(disjunct, Pattern::Bottom { .. }) {
                    let mut idx = 0;
                    let renamed =
                        alpha_rename_bound(disjunct, fixed_free, &BTreeMap::new(), &mut idx);
                    out.insert(canonical_pattern_key(&renamed));
                }
            }
        }
        _ => {
            let mut idx = 0;
            let renamed = alpha_rename_bound(&norm, fixed_free, &BTreeMap::new(), &mut idx);
            out.insert(canonical_pattern_key(&renamed));
        }
    }
}

fn canonical_set_from_patterns(
    pats: &[Pattern],
    coll: &CollNormTable,
    fixed_free: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut set = BTreeSet::new();
    for pat in pats {
        push_normalized_final(pat, coll, fixed_free, &mut set);
    }
    set
}

fn canonical_set_from_expected(
    expected: &[String],
    coll: &CollNormTable,
    fixed_free: &BTreeSet<String>,
) -> Result<BTreeSet<String>, String> {
    let mut set = BTreeSet::new();
    for raw in expected {
        let pat = parse_pattern(raw).map_err(|e| format!("expected parse error on `{raw}`: {e}"))?;
        push_normalized_final(&pat, coll, fixed_free, &mut set);
    }
    Ok(set)
}

#[derive(Debug)]
struct CaseReport {
    name: String,
    category: &'static str,
    status: &'static str,
    reason: String,
    steps: u64,
    polls: u64,
}

#[expect(
    clippy::too_many_lines,
    reason = "end-to-end direct-leg runner handling all control outcome categories"
)]
fn run_single_case(case: &DirectControlCase, config: &Arc<RuntimeConfig>) -> CaseReport {
    let def_src = match std::fs::read_to_string(case.dir.join(&case.def_file)) {
        Ok(s) => s,
        Err(e) => {
            return CaseReport {
                name: case.name.clone(),
                category: "io",
                status: "fail",
                reason: format!("read def: {e}"),
                steps: 0,
                polls: 0,
            };
        }
    };
    let pgm_src = match std::fs::read_to_string(case.dir.join(&case.pgm_file)) {
        Ok(s) => s,
        Err(e) => {
            return CaseReport {
                name: case.name.clone(),
                category: "io",
                status: "fail",
                reason: format!("read pgm: {e}"),
                steps: 0,
                polls: 0,
            };
        }
    };

    let cat = match &case.expected {
        ExpectedOutcome::Finals(_) => "finals",
        ExpectedOutcome::Refused => "refused",
        ExpectedOutcome::NoModel => "nomodel",
        ExpectedOutcome::Undetermined => "undetermined",
        ExpectedOutcome::Unwritable => "unwritable",
        ExpectedOutcome::Unsupported => "unsupported",
    };

    let def = match parse_definition(&def_src) {
        Ok(d) => d,
        Err(e) => {
            if matches!(case.expected, ExpectedOutcome::Refused) {
                return CaseReport {
                    name: case.name.clone(),
                    category: cat,
                    status: "pass",
                    reason: format!("refused-at-def-parse: {e}"),
                    steps: 0,
                    polls: 0,
                };
            }
            return CaseReport {
                name: case.name.clone(),
                category: cat,
                status: "fail",
                reason: format!("def-parse-err: {e}"),
                steps: 0,
                polls: 0,
            };
        }
    };

    let start_pat = match parse_pattern(&pgm_src) {
        Ok(p) => p,
        Err(e) => {
            if matches!(case.expected, ExpectedOutcome::Refused) {
                return CaseReport {
                    name: case.name.clone(),
                    category: cat,
                    status: "pass",
                    reason: format!("refused-at-pgm-parse: {e}"),
                    steps: 0,
                    polls: 0,
                };
            }
            return CaseReport {
                name: case.name.clone(),
                category: cat,
                status: "fail",
                reason: format!("pgm-parse-err: {e}"),
                steps: 0,
                polls: 0,
            };
        }
    };

    if let Err(e) = validate_definition(&def) {
        if matches!(case.expected, ExpectedOutcome::Refused) {
            return CaseReport {
                name: case.name.clone(),
                category: cat,
                status: "pass",
                reason: format!("refused-at-def-validate: {e}"),
                steps: 0,
                polls: 0,
            };
        }
        return CaseReport {
            name: case.name.clone(),
            category: cat,
            status: "fail",
            reason: format!("def-validate-err: {e}"),
            steps: 0,
            polls: 0,
        };
    }

    if let Err(e) = validate_pattern_in_module(&def, &case.module, &start_pat) {
        if matches!(case.expected, ExpectedOutcome::Refused) {
            return CaseReport {
                name: case.name.clone(),
                category: cat,
                status: "pass",
                reason: format!("refused-at-pgm-validate: {e}"),
                steps: 0,
                polls: 0,
            };
        }
        return CaseReport {
            name: case.name.clone(),
            category: cat,
            status: "fail",
            reason: format!("pgm-validate-err: {e}"),
            steps: 0,
            polls: 0,
        };
    }

    let engine = match NativeSymbolicEngine::from_kore_definition(
        &def,
        &case.module,
        Arc::clone(config),
    ) {
        Ok(e) => e,
        Err(e) => {
            if matches!(case.expected, ExpectedOutcome::Refused) {
                return CaseReport {
                    name: case.name.clone(),
                    category: cat,
                    status: "pass",
                    reason: format!("refused-at-internalize: {e}"),
                    steps: 0,
                    polls: 0,
                };
            }
            return CaseReport {
                name: case.name.clone(),
                category: cat,
                status: "fail",
                reason: format!("internalize-err: {e}"),
                steps: 0,
                polls: 0,
            };
        }
    };

    let coll_norm = collect_coll_norm_table(&def);
    let mut start_free_vars = BTreeSet::new();
    collect_free_var_names(&start_pat, &BTreeSet::new(), &mut start_free_vars);

    let req = RunRequest::final_states(start_pat)
        .with_reading_policy(ReadingPolicy::strict())
        .with_budget(
            ExecutionBudget::unbounded()
                .with_max_steps(256)
                .with_max_polls(250_000)
                .with_max_memory_bytes(64 * 1024 * 1024)
                .with_wall_deadline(Duration::from_secs(3)),
        );
    let sink = NullTelemetrySink;
    let outcome = match engine.run(&req, &sink) {
        Ok(o) => o,
        Err(e) => {
            if matches!(case.expected, ExpectedOutcome::Refused) {
                return CaseReport {
                    name: case.name.clone(),
                    category: cat,
                    status: "pass",
                    reason: format!("refused-at-run: {e}"),
                    steps: 0,
                    polls: 0,
                };
            }
            return CaseReport {
                name: case.name.clone(),
                category: cat,
                status: "fail",
                reason: format!("run-err: {e}"),
                steps: 0,
                polls: 0,
            };
        }
    };

    match &case.expected {
        ExpectedOutcome::Finals(expected_strs) => {
            if outcome.stop_reason != StopReason::Finished {
                return CaseReport {
                    name: case.name.clone(),
                    category: cat,
                    status: "fail",
                    reason: format!("stop={:?}", outcome.stop_reason),
                    steps: outcome.steps,
                    polls: outcome.polls,
                };
            }
            let expected_set =
                match canonical_set_from_expected(expected_strs, &coll_norm, &start_free_vars) {
                    Ok(s) => s,
                    Err(e) => {
                        return CaseReport {
                            name: case.name.clone(),
                            category: cat,
                            status: "fail",
                            reason: e,
                            steps: outcome.steps,
                            polls: outcome.polls,
                        };
                    }
                };
            let actual_set =
                canonical_set_from_patterns(&outcome.states, &coll_norm, &start_free_vars);
            if actual_set == expected_set {
                CaseReport {
                    name: case.name.clone(),
                    category: cat,
                    status: "pass",
                    reason: String::new(),
                    steps: outcome.steps,
                    polls: outcome.polls,
                }
            } else {
                CaseReport {
                    name: case.name.clone(),
                    category: cat,
                    status: "fail",
                    reason: format!(
                        "mismatch actual={actual_set:?} expected={expected_set:?}"
                    ),
                    steps: outcome.steps,
                    polls: outcome.polls,
                }
            }
        }
        ExpectedOutcome::Refused => CaseReport {
            name: case.name.clone(),
            category: cat,
            status: "fail",
            reason: format!(
                "expected-refused-but-ran stop={:?} states={}",
                outcome.stop_reason,
                outcome.states.len()
            ),
            steps: outcome.steps,
            polls: outcome.polls,
        },
        ExpectedOutcome::NoModel
        | ExpectedOutcome::Undetermined
        | ExpectedOutcome::Unwritable
        | ExpectedOutcome::Unsupported => CaseReport {
            name: case.name.clone(),
            category: cat,
            status: "non-finals",
            reason: format!(
                "stop={:?} states={}",
                outcome.stop_reason,
                outcome.states.len()
            ),
            steps: outcome.steps,
            polls: outcome.polls,
        },
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "full KORE-in-K direct-leg parity runner, breakdown reporter, and ratchet assertion"
)]
fn direct_leg_all_controls_parity() {
    let filter = std::env::var("KAYO_DIRECT_FILTER").ok();
    let limit: Option<usize> = std::env::var("KAYO_DIRECT_LIMIT")
        .ok()
        .and_then(|v| v.parse().ok());
    let verbose = std::env::var("KAYO_DIRECT_VERBOSE").is_ok();
    let trace_case = std::env::var("KAYO_DIRECT_TRACE").is_ok();
    let use_smt = std::env::var("KAYO_DIRECT_NO_Z3").is_err()
        && SubprocessSmtConfig::discover_z3().is_some();

    let mut config = RuntimeConfig::new();
    if use_smt {
        config = config.with_smt_mode(SmtMode::Z3 {
            rlimit: 370_000,
            timeout_ms: Some(2_000),
        });
    }
    let config = config.into_arc();

    let mut dirs: Vec<PathBuf> = std::fs::read_dir(controls_dir_path())
        .expect("controls dir readable")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| {
            p.is_dir()
                && p.join("end.toml").exists()
                && p.join("kore-k.toml").exists()
                && filter.as_ref().is_none_or(|needle| {
                    p.file_name()
                        .and_then(|n| n.to_str())
                        .is_some_and(|name| name.contains(needle.as_str()))
                })
        })
        .collect();
    dirs.sort();
    if let Some(cap) = limit {
        dirs.truncate(cap);
    }

    let cases: Vec<DirectControlCase> = dirs
        .iter()
        .map(|d| {
            load_direct_case(d)
                .unwrap_or_else(|| panic!("failed to parse control metadata in {}", d.display()))
        })
        .collect();

    let total = cases.len();
    let threads = std::env::var("KAYO_DIRECT_THREADS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map_or(2, std::num::NonZeroUsize::get)
                .min(4)
        });

    let start = Instant::now();
    let cursor = AtomicUsize::new(0);
    let reports_mutex = std::sync::Mutex::new(Vec::with_capacity(total));

    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| {
                let mut local = Vec::new();
                loop {
                    let idx = cursor.fetch_add(1, Ordering::Relaxed);
                    if idx >= total {
                        break;
                    }
                    if trace_case {
                        eprintln!("RUN [{idx}] {}", cases[idx].name);
                    }
                    local.push(run_single_case(&cases[idx], &config));
                }
                reports_mutex
                    .lock()
                    .expect("lock reports")
                    .extend(local);
            });
        }
    });

    let elapsed = start.elapsed().as_secs_f64();
    let mut reports = reports_mutex.into_inner().expect("unwrap reports");
    reports.sort_by(|a, b| a.name.cmp(&b.name));

    let mut cat_totals: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut cat_pass: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut fail_buckets: BTreeMap<String, usize> = BTreeMap::new();
    let mut fail_samples: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut total_steps = 0u64;
    let mut total_polls = 0u64;

    for r in &reports {
        *cat_totals.entry(r.category).or_default() += 1;
        if r.status == "pass" {
            *cat_pass.entry(r.category).or_default() += 1;
        }
        total_steps += r.steps;
        total_polls += r.polls;

        if r.status == "fail" {
            let bucket = classify_failure_bucket(&r.reason);
            *fail_buckets.entry(bucket.clone()).or_default() += 1;
            let samples = fail_samples.entry(bucket).or_default();
            if samples.len() < 5 {
                let preview = if r.reason.len() > 180 {
                    format!("{}...", &r.reason[..180])
                } else {
                    r.reason.clone()
                };
                samples.push(format!("{}: {preview}", r.name));
            }
            if verbose {
                println!("FAIL [{}] {} -> {}", r.category, r.name, r.reason);
            }
        }
    }

    let finals_total = *cat_totals.get("finals").unwrap_or(&0);
    let finals_pass = *cat_pass.get("finals").unwrap_or(&0);
    let refused_total = *cat_totals.get("refused").unwrap_or(&0);
    let refused_pass = *cat_pass.get("refused").unwrap_or(&0);

    #[expect(clippy::cast_precision_loss, reason = "percentage display")]
    let finals_pct = if finals_total > 0 {
        100.0 * (finals_pass as f64) / (finals_total as f64)
    } else {
        0.0
    };

    println!("=== KORE-in-K Direct Leg Summary (Z3={use_smt}, threads={threads}) ===");
    println!(
        "Total controls loaded: {total} in {elapsed:.2}s (steps={total_steps}, polls={total_polls})"
    );
    println!("Category breakdown:");
    for (cat, count) in &cat_totals {
        let passed = *cat_pass.get(cat).unwrap_or(&0);
        println!("  {cat:14}: {passed:4} / {count:4}");
    }
    println!("Finals parity:  {finals_pass} / {finals_total} ({finals_pct:.2}%)");
    println!("Refused parity: {refused_pass} / {refused_total}");

    let krust_index = load_answers_krust_index();
    if !krust_index.is_empty() {
        let report_by_name: BTreeMap<&str, &CaseReport> =
            reports.iter().map(|r| (r.name.as_str(), r)).collect();
        let mut krust_matched = 0usize;
        let mut krust_done_finals_total = 0usize;
        let mut krust_done_finals_pass = 0usize;
        let mut krust_refused_total = 0usize;
        let mut krust_refused_pass = 0usize;
        let mut krust_unsup_finals_total = 0usize;
        let mut krust_unsup_finals_pass = 0usize;

        for case in &cases {
            let (Ok(def_src), Ok(pgm_src)) = (
                std::fs::read_to_string(case.dir.join(&case.def_file)),
                std::fs::read_to_string(case.dir.join(&case.pgm_file)),
            ) else {
                continue;
            };
            let req_hash =
                compute_kink_request_sha256(&def_src, &case.module, &pgm_src, &case.readings);
            let Some(&krust_kind) = krust_index.get(&req_hash) else {
                continue;
            };
            let Some(rep) = report_by_name.get(case.name.as_str()) else {
                continue;
            };
            krust_matched += 1;
            match (krust_kind, rep.category) {
                (KrustEndKind::Done, "finals") => {
                    krust_done_finals_total += 1;
                    if rep.status == "pass" {
                        krust_done_finals_pass += 1;
                    }
                }
                (KrustEndKind::Refused, "refused") => {
                    krust_refused_total += 1;
                    if rep.status == "pass" {
                        krust_refused_pass += 1;
                    }
                }
                (KrustEndKind::Unsupported, "finals") => {
                    krust_unsup_finals_total += 1;
                    if rep.status == "pass" {
                        krust_unsup_finals_pass += 1;
                    }
                }
                _ => {}
            }
        }
        #[expect(clippy::cast_precision_loss, reason = "percentage display")]
        let krust_done_pct = if krust_done_finals_total > 0 {
            100.0 * (krust_done_finals_pass as f64) / (krust_done_finals_total as f64)
        } else {
            0.0
        };
        #[expect(clippy::cast_precision_loss, reason = "percentage display")]
        let krust_unsup_pct = if krust_unsup_finals_total > 0 {
            100.0 * (krust_unsup_finals_pass as f64) / (krust_unsup_finals_total as f64)
        } else {
            0.0
        };
        println!(
            "answers-krust ({} records, {krust_matched} matched controls):",
            krust_index.len()
        );
        println!(
            "  krust=done & finals      : {krust_done_finals_pass:4} / {krust_done_finals_total:4} ({krust_done_pct:.2}%)"
        );
        println!(
            "  krust=refused            : {krust_refused_pass:4} / {krust_refused_total:4}"
        );
        println!(
            "  krust=unsupported&finals : {krust_unsup_finals_pass:4} / {krust_unsup_finals_total:4} ({krust_unsup_pct:.2}%)"
        );
    }
    println!("Failure buckets:");
    let mut sorted_buckets: Vec<(String, usize)> = fail_buckets.into_iter().collect();
    sorted_buckets.sort_by_key(|a| std::cmp::Reverse(a.1));
    for (bucket, count) in sorted_buckets {
        println!("  [{count:4}] {bucket}");
        if let Some(samples) = fail_samples.get(&bucket) {
            for sample in samples {
                println!("         - {sample}");
            }
        }
    }

    // Hard ratchet ledger: separates known Wave-3/Wave-4 float & symbolic gaps from regressions.
    // Every failing control MUST be listed in the checked-in ledger; fixing a control MUST shrink
    // the ledger monotonically.
    let ledger_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/kore_direct_leg_divergences.tsv");
    let current_failures: BTreeMap<String, (&'static str, String)> = reports
        .iter()
        .filter(|r| r.status == "fail")
        .map(|r| (r.name.clone(), (r.category, classify_failure_bucket(&r.reason))))
        .collect();

    if std::env::var("KAYO_DIRECT_UPDATE_LEDGER").is_ok()
        && filter.is_none()
        && limit.is_none()
    {
        use std::fmt::Write as _;
        let mut out = String::from(
            "# Checked-in expected-divergence ratchet ledger for `direct_leg_all_controls_parity`.\n\
             # Format: <control_name>\\t<category>\\t<failure_bucket>\n\
             # Regenerate ONLY when intentionally shrinking known Wave-3/4 gaps via:\n\
             #   KAYO_DIRECT_UPDATE_LEDGER=1 cargo test -p kayo-symbolic --test kore_direct_leg\n",
        );
        for (name, (cat, bucket)) in &current_failures {
            let _ = writeln!(out, "{name}\t{cat}\t{bucket}");
        }
        std::fs::write(&ledger_path, out).expect("write divergence ratchet ledger");
        return;
    }

    let ledger_raw = std::fs::read_to_string(&ledger_path).unwrap_or_else(|e| {
        panic!(
            "missing ratchet ledger at {} ({e}); run with KAYO_DIRECT_UPDATE_LEDGER=1 to initialize",
            ledger_path.display()
        )
    });
    let mut expected_failures: BTreeMap<String, (String, String)> = BTreeMap::new();
    for line in ledger_raw.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let mut parts = trimmed.splitn(3, '\t');
        let name = parts.next().expect("ledger control name").to_owned();
        let cat = parts.next().expect("ledger category").to_owned();
        let bucket = parts.next().expect("ledger bucket").to_owned();
        expected_failures.insert(name, (cat, bucket));
    }

    let regressions: Vec<String> = current_failures
        .iter()
        .filter(|(name, _)| !expected_failures.contains_key(*name))
        .map(|(name, (cat, bucket))| format!("{name} [{cat}] -> {bucket}"))
        .collect();
    assert!(
        regressions.is_empty(),
        "direct_leg_all_controls_parity REGRESSIONS ({} new failures not in ratchet ledger):\n{}",
        regressions.len(),
        regressions.iter().take(40).cloned().collect::<Vec<_>>().join("\n")
    );

    if filter.is_none() && limit.is_none() {
        let report_names: std::collections::BTreeSet<&str> =
            reports.iter().map(|r| r.name.as_str()).collect();
        let newly_passing: Vec<&String> = expected_failures
            .keys()
            .filter(|name| !current_failures.contains_key(*name) && report_names.contains(name.as_str()))
            .collect();
        let disappeared: Vec<&String> = expected_failures
            .keys()
            .filter(|name| !report_names.contains(name.as_str()))
            .collect();
        assert!(
            newly_passing.is_empty() && disappeared.is_empty(),
            "ratchet ledger is stale: {} controls now PASS (remove them to tighten ratchet!) and {} controls disappeared.\nnewly_passing sample: {:?}\ndisappeared sample: {:?}",
            newly_passing.len(),
            disappeared.len(),
            newly_passing.iter().take(20).collect::<Vec<_>>(),
            disappeared.iter().take(20).collect::<Vec<_>>()
        );
    }
}

fn classify_failure_bucket(reason: &str) -> String {
    if reason.starts_with("def-parse-err:") {
        let detail = reason.trim_start_matches("def-parse-err:").trim();
        let short = detail.split(" at ").next().unwrap_or(detail);
        return format!("def-parse-err: {short}");
    }
    if reason.starts_with("internalize-err:") {
        let detail = reason.trim_start_matches("internalize-err:").trim();
        let short = detail.split('`').next().unwrap_or(detail).trim();
        return format!("internalize-err: {short}");
    }
    if reason.starts_with("run-err:") {
        let detail = reason.trim_start_matches("run-err:").trim();
        let short = detail.split('`').next().unwrap_or(detail).trim();
        return format!("run-err: {short}");
    }
    if reason.starts_with("stop=") {
        return reason.to_owned();
    }
    if reason.starts_with("expected-refused-but-ran") {
        return "expected-refused-but-ran".to_owned();
    }
    if reason.starts_with("mismatch ") {
        if reason.contains("actual={}") {
            return "mismatch: actual-empty-expected-nonempty".to_owned();
        }
        if reason.contains("expected={}") {
            return "mismatch: actual-nonempty-expected-empty".to_owned();
        }
        if reason.contains("\\and{") || reason.contains("\\ceil{") {
            return "mismatch: residual-predicate-or-ceil".to_owned();
        }
        if reason.contains("inj{") {
            return "mismatch: injection-diff".to_owned();
        }
        return "mismatch: different-final-term".to_owned();
    }
    reason.chars().take(80).collect()
}
