#![forbid(unsafe_code)]
//! Exhaustive structural lint-rule catalog for `kayo fmt` and `kayo hillclimb`.

use serde::{Deserialize, Serialize};

/// Exhaustive catalog of structural lint rules emitted alongside formatting.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum LintRule {
    /// Single-line delimited list with `>= 4` items and `> 140` chars (ignoring giant atoms).
    SmashedLine,
}

impl LintRule {
    /// Exhaustive list of all active [`LintRule`] variants.
    pub const ALL: &'static [Self] = &[Self::SmashedLine];

    /// Stable lint code (`smashed-line`).
    #[must_use]
    pub const fn code(self) -> &'static str {
        match self {
            Self::SmashedLine => "smashed-line",
        }
    }
}
