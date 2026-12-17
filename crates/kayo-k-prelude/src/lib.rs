//! Optional embedded Reference-K 7.1.337 standard builtin prelude sources.
//!
//! The K prelude files under `builtin/` are derived from the K Framework
//! (University of Illinois / NCSA Open Source License; see `LICENSE-NCSA`).

#![forbid(unsafe_code)]

/// Canonical names of all 9 embedded Reference-K 7.1.337 builtin source files.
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
#[must_use]
pub fn embedded_builtin(required: &str) -> Option<(&'static str, &'static str)> {
    match normalize_builtin_name(required) {
        "domains.md" => Some(("domains.md", include_str!("../builtin/domains.md"))),
        "ffi.md" => Some(("ffi.md", include_str!("../builtin/ffi.md"))),
        "json.md" => Some(("json.md", include_str!("../builtin/json.md"))),
        "kast.md" => Some(("kast.md", include_str!("../builtin/kast.md"))),
        "prelude.md" => Some(("prelude.md", include_str!("../builtin/prelude.md"))),
        "rat.md" => Some(("rat.md", include_str!("../builtin/rat.md"))),
        "substitution.md" => Some(("substitution.md", include_str!("../builtin/substitution.md"))),
        "timer.md" => Some(("timer.md", include_str!("../builtin/timer.md"))),
        "unification.k" => Some(("unification.k", include_str!("../builtin/unification.k"))),
        _ => None,
    }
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
