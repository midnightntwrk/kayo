//! Reference-K 7.1.337 builtin name resolution, optional embedded prelude lookup, and literate Markdown extraction.

/// Canonical names of all 9 Reference-K 7.1.337 builtin source files.
pub const EMBEDDED_BUILTIN_NAMES: [&str; 9] = [
    "domains.md",
    "ffi.md",
    "json.md",
    "kast.md",
    "prelude.md",
    "rat.md",
    "substitution.md",
    "timer.md",
    "unification.k",
];

/// Normalizes legacy `.k` builtin require names to their canonical `.md` filenames.
#[must_use]
pub fn normalize_builtin_name(required: &str) -> &str {
    match required {
        "domains.k" => "domains.md",
        "ffi.k" => "ffi.md",
        "json.k" => "json.md",
        "kast.k" => "kast.md",
        "rat.k" => "rat.md",
        "substitution.k" => "substitution.md",
        other => other,
    }
}

/// Returns the canonical name and embedded source text for a standard K builtin file.
///
/// Legacy `.k` names (such as `"domains.k"` or `"kast.k"`) are normalized via
/// [`normalize_builtin_name`] before lookup.
///
/// Embedded sources are supplied by the optional `kayo-k-prelude` crate when the
/// `embedded-k-prelude` Cargo feature is enabled; when disabled, this function returns `None` and
/// callers must supply K prelude files via `include_dirs`.
#[must_use]
#[cfg(any(feature = "embedded-k-prelude", test))]
pub fn embedded_builtin(required: &str) -> Option<(&'static str, &'static str)> {
    kayo_k_prelude::embedded_builtin(required)
}

/// Returns the canonical name and embedded source text for a standard K builtin file.
///
/// When compiled without the `embedded-k-prelude` feature, no third-party K prelude files are
/// embedded and this function returns `None`.
#[must_use]
#[cfg(not(any(feature = "embedded-k-prelude", test)))]
pub fn embedded_builtin(_required: &str) -> Option<(&'static str, &'static str)> {
    None
}

/// Returns the canonical embedded builtin filename providing an optional non-prelude K module.
///
/// Standard prelude modules (`BOOL`, `INT`, `STRING`, `MAP`, `SET`, `LIST`, `DOMAINS`, `K-EQUAL`,
/// `BASIC-K`, `KAST`, etc.) are supplied by `"prelude.md"` (which requires `"kast.md"` and
/// `"domains.md"`).
#[must_use]
pub fn embedded_builtin_for_module(module_name: &str) -> Option<&'static str> {
    match module_name {
        "JSON" | "JSON-SYNTAX" => Some("json.md"),
        "RAT" | "RAT-SYNTAX" | "RAT-COMMON" | "RAT-KORE" | "RAT-SYMBOLIC" => Some("rat.md"),
        "FFI" | "FFI-SYNTAX" => Some("ffi.md"),
        "SUBSTITUTION"
        | "KVAR"
        | "KVAR-COMMON"
        | "KVAR-SYNTAX"
        | "KVAR-SYNTAX-PROGRAM-PARSING" => Some("substitution.md"),
        "TIMER" => Some("timer.md"),
        "UNIFICATION" => Some("unification.k"),
        _ => None,
    }
}

/// Returns `true` when `path` denotes a literate Markdown K file (`.md`).
#[must_use]
pub fn is_markdown_k_path(path: &str) -> bool {
    std::path::Path::new(path)
        .extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("md"))
}

/// Extracts K code from fenced Markdown code blocks tagged with `k` while replacing non-K lines
/// with blank whitespace preserving exact line numbers and byte offsets.
///
/// Supports backtick (```` ``` ````) and tilde (`~~~`) fences indented by up to three spaces,
/// both plain info strings (```` ```k ````, ```` ```.k ````, ```` ```k ... ````) and Pandoc brace
/// annotations (```` ```{.k .other} ````). Non-K fenced blocks (such as ```` ```rust ```` or
/// untagged fences) and prose outside selected blocks are replaced with ASCII spaces while
/// preserving line terminators so byte spans and line/column diagnostics match the original
/// Markdown buffer 1-to-1.
#[must_use]
pub fn extract_literate_k(markdown: &str) -> String {
    let mut selected: Vec<(usize, usize)> = Vec::new();
    let mut offset = 0_usize;
    let mut open_fence: Option<(char, usize, usize, bool)> = None;

    for line in split_lines_inclusive(markdown) {
        let line_end = offset + line.len();
        if let Some((marker, width, content_start, keep)) = open_fence {
            if is_closing_fence(line, marker, width) {
                if keep {
                    selected.push((content_start, offset));
                }
                open_fence = None;
            }
        } else if let Some((marker, width, info)) = parse_opening_fence(line) {
            let keep = is_k_fence_info(info);
            open_fence = Some((marker, width, line_end, keep));
        }
        offset = line_end;
    }

    if let Some((_, _, content_start, true)) = open_fence {
        selected.push((content_start, markdown.len()));
    }

    let mut output = String::with_capacity(markdown.len());
    let mut range_idx = 0_usize;

    for (byte_idx, ch) in markdown.char_indices() {
        while range_idx < selected.len() && byte_idx >= selected[range_idx].1 {
            range_idx += 1;
        }
        let in_selected = range_idx < selected.len()
            && byte_idx >= selected[range_idx].0
            && byte_idx < selected[range_idx].1;
        if in_selected || is_outer_ascii_ws(ch) {
            output.push(ch);
        } else {
            for _ in 0..ch.len_utf8() {
                output.push(' ');
            }
        }
    }

    debug_assert_eq!(output.len(), markdown.len());
    output
}

fn split_lines_inclusive(input: &str) -> impl Iterator<Item = &str> {
    let bytes = input.as_bytes();
    let mut pos = 0_usize;
    std::iter::from_fn(move || {
        if pos >= bytes.len() {
            return None;
        }
        let start = pos;
        while pos < bytes.len() {
            match bytes[pos] {
                b'\n' => {
                    pos += 1;
                    break;
                }
                b'\r' => {
                    pos += 1;
                    if pos < bytes.len() && bytes[pos] == b'\n' {
                        pos += 1;
                    }
                    break;
                }
                _ => pos += 1,
            }
        }
        Some(&input[start..pos])
    })
}

fn strip_line_terminator(line: &str) -> &str {
    if let Some(stripped) = line.strip_suffix("\r\n") {
        stripped
    } else if let Some(stripped) = line.strip_suffix('\n') {
        stripped
    } else if let Some(stripped) = line.strip_suffix('\r') {
        stripped
    } else {
        line
    }
}

fn parse_opening_fence(line: &str) -> Option<(char, usize, &str)> {
    let trimmed_end = strip_line_terminator(line);
    let indent = trimmed_end.bytes().take_while(|&b| b == b' ').count();
    if indent > 3 {
        return None;
    }
    let rest = &trimmed_end[indent..];
    let marker = rest.chars().next()?;
    if !matches!(marker, '`' | '~') {
        return None;
    }
    let width = rest.chars().take_while(|&c| c == marker).count();
    if width < 3 {
        return None;
    }
    let info = &rest[width..];
    if marker == '`' && info.contains('`') {
        return None;
    }
    Some((marker, width, info.trim()))
}

fn is_closing_fence(line: &str, marker: char, opening_width: usize) -> bool {
    let trimmed_end = strip_line_terminator(line);
    let indent = trimmed_end.bytes().take_while(|&b| b == b' ').count();
    if indent > 3 {
        return false;
    }
    let rest = &trimmed_end[indent..];
    let width = rest.chars().take_while(|&c| c == marker).count();
    width >= opening_width && rest[width..].trim().is_empty()
}

fn is_k_fence_info(info: &str) -> bool {
    let info = info.trim();
    if info.is_empty() {
        return false;
    }
    if let Some(inner) = info.strip_prefix('{') {
        let Some(inner) = inner.strip_suffix('}') else {
            return false;
        };
        return inner
            .split_whitespace()
            .any(|tag| tag.strip_prefix('.').unwrap_or(tag) == "k");
    }
    if info.contains('{') || info.contains('}') {
        return false;
    }
    info.split_whitespace()
        .next()
        .is_some_and(|tag| tag.strip_prefix('.').unwrap_or(tag) == "k")
}

const fn is_outer_ascii_ws(ch: char) -> bool {
    matches!(ch, ' ' | '\t' | '\n' | '\r' | '\x0b' | '\x0c')
}

#[cfg(test)]
mod tests {
    use super::{
        EMBEDDED_BUILTIN_NAMES, embedded_builtin, embedded_builtin_for_module, extract_literate_k,
        is_markdown_k_path, normalize_builtin_name,
    };
    use crate::outer::parse_k_source;

    #[test]
    fn normalizes_legacy_builtin_names_and_loads_embedded_sources() {
        assert_eq!(normalize_builtin_name("domains.k"), "domains.md");
        assert_eq!(normalize_builtin_name("kast.k"), "kast.md");
        assert_eq!(normalize_builtin_name("json.k"), "json.md");
        assert_eq!(normalize_builtin_name("ffi.k"), "ffi.md");
        assert_eq!(normalize_builtin_name("rat.k"), "rat.md");
        assert_eq!(normalize_builtin_name("substitution.k"), "substitution.md");
        assert_eq!(normalize_builtin_name("unification.k"), "unification.k");
        assert_eq!(normalize_builtin_name("custom.k"), "custom.k");

        assert_eq!(embedded_builtin("domains.k"), embedded_builtin("domains.md"));
        assert_eq!(embedded_builtin("kast.k"), embedded_builtin("kast.md"));
        assert!(embedded_builtin("not-a-builtin.k").is_none());

        assert_eq!(embedded_builtin_for_module("JSON"), Some("json.md"));
        assert_eq!(embedded_builtin_for_module("SUBSTITUTION"), Some("substitution.md"));
        assert_eq!(embedded_builtin_for_module("UNIFICATION"), Some("unification.k"));
        assert!(embedded_builtin_for_module("USER-MOD").is_none());

        assert!(is_markdown_k_path("domains.md"));
        assert!(!is_markdown_k_path("unification.k"));
    }

    #[test]
    fn literate_markdown_extraction_keeps_only_k_fences_and_preserves_offsets() {
        let md = "\
# Example Literate K

Prose line with `inline code` and Unicode — em-dash.

```rust
fn ignored_rust() {
    let x = 1;
}
```

```k
module LIT-DEMO
  syntax Foo ::= \"foo\"
```

```
untagged block is ignored
```

```{.k .extra}
  rule foo => foo
endmodule
```
";
        let extracted = extract_literate_k(md);
        assert_eq!(extracted.len(), md.len());
        assert_eq!(extracted.lines().count(), md.lines().count());
        assert!(!extracted.contains("ignored_rust"));
        assert!(!extracted.contains("untagged block"));
        assert!(extracted.contains("module LIT-DEMO"));
        assert!(extracted.contains("rule foo => foo"));

        let parsed = parse_k_source("demo.md", md).expect("literate markdown parses cleanly");
        assert_eq!(parsed.modules.len(), 1);
        assert_eq!(parsed.modules[0].name, "LIT-DEMO");
        assert_eq!(parsed.modules[0].sentences.len(), 2);
    }

    #[test]
    fn parses_all_nine_embedded_builtin_files_without_error() {
        let mut total_modules = 0_usize;
        for name in EMBEDDED_BUILTIN_NAMES {
            let (canonical, src) = embedded_builtin(name).expect("embedded builtin exists");
            assert_eq!(canonical, name);
            let outer = parse_k_source(canonical, src)
                .unwrap_or_else(|err| panic!("failed to parse builtin `{canonical}`: {err}"));
            if canonical == "prelude.md" {
                assert_eq!(outer.requires.len(), 2);
                assert!(outer.modules.is_empty());
            } else {
                assert!(
                    !outer.modules.is_empty(),
                    "builtin `{canonical}` should declare at least one module"
                );
                total_modules += outer.modules.len();
            }
        }
        assert!(total_modules >= 70, "expected full K 7.1.337 prelude module set");
    }

    #[test]
    fn map_values_builtin_declares_map_values_hook_for_function_walks() {
        let (_, domains_src) = embedded_builtin("domains.md").expect("domains.md embedded");
        let parsed = parse_k_source("domains.md", domains_src).expect("domains.md parses");
        let map_mod = parsed
            .modules
            .iter()
            .find(|m| m.name == "MAP")
            .expect("MAP module present");
        let has_map_values = map_mod.sentences.iter().any(|s| {
            let crate::outer::OuterSentence::Syntax(decl) = s else {
                return false;
            };
            let crate::outer::SyntaxBody::Productions(blocks) = &decl.body else {
                return false;
            };
            decl.sort.name == "List"
                && blocks.iter().flat_map(|b| &b.productions).any(|p| {
                    p.attributes
                        .iter()
                        .any(|a| a.key == "hook" && a.value.as_deref() == Some("MAP.values"))
                        && p.attributes.iter().any(|a| a.key == "function")
                })
        });
        assert!(
            has_map_values,
            "MAP module must declare `List ::= values(Map) [function, hook(MAP.values)]`"
        );
    }
}
