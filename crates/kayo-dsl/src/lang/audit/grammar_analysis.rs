#![forbid(unsafe_code)]
//! Pure-Rust, zero-dependency, `wasm32`-safe formal grammar unambiguity & class analyzer
//! (`LL(1)`, `LALR(1)`/`LR(1)` with explicit `precedence` resolution, and bounded shortest-string
//! ambiguity witness discovery) over [`CoreGrammar`] (both single- and multi-nonterminal).

use serde::{Deserialize, Serialize};

use crate::lang::core_ir::CoreGrammar;
use crate::lang::grammar_lr::{cached_lalr1_table, find_ambiguity_witness_cfg};

/// Optional grammar class assertion declared under `[audit]` in `FLOW.toml`.
///
/// Defaults to [`Self::Any`] (advisory reporting only, never fails `--gate`). Setting a stricter
/// class causes `kayo dsl audit` to report a soundness failure if any grammar in the audited
/// specification falls outside the asserted class.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GrammarClassRequirement {
    /// Advisory only: classify every grammar and report conflicts/witnesses without failing.
    #[default]
    Any,
    /// Require every grammar to be proved unambiguous (`LL(1)` or precedence-resolved `LR(1)`).
    Unambiguous,
    /// Require every grammar to be `LR(1)` (with optional explicit `precedence`/`assoc` resolution).
    Lr1,
    /// Require every grammar to be predictive `LL(1)` (no left recursion, disjoint FIRST/FOLLOW).
    Ll1,
}

impl GrammarClassRequirement {
    /// Human-readable label for CLI and HTML reports.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Any => "any (advisory)",
            Self::Unambiguous => "unambiguous",
            Self::Lr1 => "LR(1)",
            Self::Ll1 => "LL(1)",
        }
    }
}

/// Formal parsing class proved (or refuted) for a [`CoreGrammar`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GrammarClass {
    /// Predictive `LL(1)` — strictly unambiguous (also `LR(1)`).
    Ll1,
    /// `LALR(1)` / `LR(1)` (with any shift/reduce conflicts resolved strictly by `precedence`) —
    /// strictly unambiguous.
    Lr1,
    /// Proved ambiguous: a concrete token string with >= 2 distinct derivations was found.
    Ambiguous,
    /// Unresolved `LALR(1)` conflicts exist, and no ambiguity witness was found within the bound
    /// (requires GLR / Earley, or additional `precedence` disambiguation).
    GlrConflicts,
}

impl GrammarClass {
    /// Short display label.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Ll1 => "LL(1) (unambiguous)",
            Self::Lr1 => "LR(1) (unambiguous)",
            Self::Ambiguous => "Ambiguous (witness found)",
            Self::GlrConflicts => "GLR / unresolved conflicts",
        }
    }

    /// Returns `true` when this grammar is mathematically proved unambiguous.
    #[must_use]
    pub const fn is_proved_unambiguous(self) -> bool {
        matches!(self, Self::Ll1 | Self::Lr1)
    }

    /// Returns `true` when this class satisfies the asserted [`GrammarClassRequirement`].
    #[must_use]
    pub const fn satisfies(self, req: GrammarClassRequirement) -> bool {
        match req {
            GrammarClassRequirement::Any => true,
            GrammarClassRequirement::Unambiguous | GrammarClassRequirement::Lr1 => {
                matches!(self, Self::Ll1 | Self::Lr1)
            }
            GrammarClassRequirement::Ll1 => matches!(self, Self::Ll1),
        }
    }
}

/// Per-grammar unambiguity & class proof result included in `ProofAuditSummary`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GrammarProofRow {
    /// Case or specification identifier declaring the grammar.
    pub case_id: String,
    /// Grammar name (`grammar <Name> -> <Ast>`).
    pub grammar_name: String,
    /// Formal class proved or refuted.
    pub class: GrammarClass,
    /// `true` iff proved unambiguous (`LL(1)` or `LR(1)`).
    pub proved_unambiguous: bool,
    /// `true` iff `class` satisfies the `[audit] grammar_class` setting.
    pub meets_requirement: bool,
    /// Number of productions in the grammar (across all nonterminals).
    pub rule_count: usize,
    /// Number of `LALR(1)` automaton states constructed.
    pub lr1_states: usize,
    /// Unresolved shift/reduce or reduce/reduce conflicts (empty when `LL(1)` or `LR(1)`).
    pub conflicts: Vec<String>,
    /// Shortest concrete token string with >= 2 distinct derivations when proved ambiguous.
    pub ambiguity_witness: Option<String>,
}

/// Analyze a single [`CoreGrammar`] (single- or multi-nonterminal) for `LL(1)`, `LALR(1)`/`LR(1)`
/// unambiguity, and bounded ambiguity witnesses.
#[must_use]
pub fn analyze_grammar(
    case_id: &str,
    grammar: &CoreGrammar,
    req: GrammarClassRequirement,
) -> GrammarProofRow {
    let table = cached_lalr1_table(grammar);

    let mut all_conflicts = table.conflicts.clone();
    all_conflicts.extend(table.lexical_clashes.iter().cloned());

    let (class, ambiguity_witness) = if all_conflicts.is_empty() {
        if table.is_ll1 {
            (GrammarClass::Ll1, None)
        } else {
            (GrammarClass::Lr1, None)
        }
    } else if !table.conflicts.is_empty()
        && let Some(witness) = find_ambiguity_witness_cfg(&table.cfg, 7)
    {
        (GrammarClass::Ambiguous, Some(witness))
    } else {
        (GrammarClass::GlrConflicts, None)
    };

    GrammarProofRow {
        case_id: case_id.to_owned(),
        grammar_name: grammar.name.clone(),
        class,
        proved_unambiguous: class.is_proved_unambiguous(),
        meets_requirement: class.satisfies(req),
        rule_count: grammar.rules.len(),
        lr1_states: table.state_count,
        conflicts: all_conflicts,
        ambiguity_witness,
    }
}
