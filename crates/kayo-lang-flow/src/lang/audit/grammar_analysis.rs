#![forbid(unsafe_code)]
//! Pure-Rust, zero-dependency, `wasm32`-safe formal grammar unambiguity & class analyzer
//! (`LL(1)`, `LALR(1)`/`LR(1)` with explicit `precedence` resolution, and bounded shortest-string
//! ambiguity witness discovery) over [`CoreGrammar`] (both single- and multi-nonterminal).

use serde::{Deserialize, Serialize};

use crate::lang::core_ir::CoreGrammar;
use crate::lang::grammar_lr::{cached_lalr1_table, find_ambiguity_witness_cfg};

/// Optional grammar class assertion declared under `[hillclimb]` (or legacy `[audit]`)
/// in `hillclimb.toml` — policy / verification assertion ONLY (never gates language features).
///
/// Forms the strict inclusion lattice `ll1 ⊂ lr1 ⊂ glr ⊂ data_dependent ⊂ any`:
/// - `any`: advisory only, never fails `--gate`.
/// - `data_dependent` (`data-dependent`): accepts Tier A (`ll1`/`lr1`/`glr`), Tier B, and Tier C
///   data-dependent / binary `Bytes` grammars; still rejects proved-`Ambiguous` grammars.
/// - `glr`: accepts context-free `ll1`, `lr1`, and `glr` grammars; rejects `Ambiguous` and
///   Tier C `data_dependent` grammars.
/// - `lr1` / `unambiguous`: requires mathematically proved unambiguity (`LL(1)` or `LR(1)` with
///   zero unresolved conflicts & zero Tier A lexical clashes; for Tier B scanners, also requires
///   Z3-proved scanner rule disjointness).
/// - `ll1`: requires predictive `LL(1)`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GrammarClassRequirement {
    /// Advisory only: classify every grammar and report conflicts/witnesses without failing.
    #[default]
    Any,
    /// Accept Tier C data-dependent / binary grammars as well as context-free grammars
    /// (still rejects proved-ambiguous skeletons).
    #[serde(alias = "data-dependent")]
    DataDependent,
    /// Accept context-free grammars including GLR (rejects proved-ambiguous and Tier C).
    Glr,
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
            Self::DataDependent => "data-dependent (Tier C)",
            Self::Glr => "GLR",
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
    /// Tier C data-dependent grammar (`where` guards, parameterized nonterminals, or `Bytes`
    /// length-prefixed wire framing). Not context-free `LR(1)`; parsed by memoized DDG engine.
    DataDependent,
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
            Self::DataDependent => "Data-Dependent (Tier C)",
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
            GrammarClassRequirement::DataDependent => {
                matches!(
                    self,
                    Self::Ll1 | Self::Lr1 | Self::GlrConflicts | Self::DataDependent
                )
            }
            GrammarClassRequirement::Glr => {
                matches!(self, Self::Ll1 | Self::Lr1 | Self::GlrConflicts)
            }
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
    /// Grammar name (`grammar <Name> : Source <-> Ast`).
    pub grammar_name: String,
    /// Formal class proved or refuted.
    pub class: GrammarClass,
    /// Effective class requirement applied to this grammar (after `grammar_class_overrides`).
    #[serde(default)]
    pub required_class: GrammarClassRequirement,
    /// `true` iff proved unambiguous (`LL(1)` or `LR(1)`, plus Z3-disjoint scanner for Tier B).
    pub proved_unambiguous: bool,
    /// `true` iff `class` satisfies `required_class`.
    pub meets_requirement: bool,
    /// Number of productions in the grammar (across all nonterminals).
    pub rule_count: usize,
    /// Number of `LALR(1)` automaton states constructed (`0` for Tier C data-dependent grammars).
    pub lr1_states: usize,
    /// Unresolved shift/reduce, reduce/reduce, Tier A lexical clash, or Tier B scanner overlap diagnostics.
    pub conflicts: Vec<String>,
    /// Shortest concrete token string with >= 2 distinct derivations when proved ambiguous.
    pub ambiguity_witness: Option<String>,
    /// Tier B World-1 scanner machine name when declared via `grammar G : Scanner <-> Ast`.
    #[serde(default)]
    pub scanner_machine: Option<String>,
    /// Tier B joint proof status: `Some(true)` when Z3 proved scanner rule disjointness,
    /// `Some(false)` when overlapping/inconclusive, `None` when not a Tier B scanner grammar.
    #[serde(default)]
    pub scanner_disjoint_proved: Option<bool>,
}

/// Analyze a single [`CoreGrammar`] (Tier A context-aware, Tier B scanner-backed, or Tier C
/// data-dependent / binary `Bytes`) for `LL(1)`, `LALR(1)`/`LR(1)` unambiguity, and bounded
/// ambiguity witnesses.
#[must_use]
pub fn analyze_grammar(
    case_id: &str,
    grammar: &CoreGrammar,
    req: GrammarClassRequirement,
) -> GrammarProofRow {
    let scanner_machine = grammar.scanner_machine().map(str::to_owned);
    if grammar.is_data_dependent() {
        let has_guards_or_params = grammar
            .nonterms
            .iter()
            .any(|nt| !nt.params.is_empty() || nt.rules.iter().any(|r| r.guard.is_some()));
        let mut ambiguity_witness = None;
        let class = if has_guards_or_params {
            GrammarClass::DataDependent
        } else {
            let table = cached_lalr1_table(grammar);
            if !table.conflicts.is_empty()
                && let Some(wit) = find_ambiguity_witness_cfg(&table.cfg, 6)
            {
                ambiguity_witness = Some(wit);
                GrammarClass::Ambiguous
            } else {
                GrammarClass::DataDependent
            }
        };
        return GrammarProofRow {
            case_id: case_id.to_owned(),
            grammar_name: grammar.name.clone(),
            class,
            required_class: req,
            proved_unambiguous: false,
            meets_requirement: class.satisfies(req),
            rule_count: grammar.rule_count(),
            lr1_states: 0,
            conflicts: Vec::new(),
            ambiguity_witness,
            scanner_machine,
            scanner_disjoint_proved: None,
        };
    }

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
        required_class: req,
        proved_unambiguous: class.is_proved_unambiguous(),
        meets_requirement: class.satisfies(req),
        rule_count: grammar.rule_count(),
        lr1_states: table.state_count,
        conflicts: all_conflicts,
        ambiguity_witness,
        scanner_machine,
        scanner_disjoint_proved: None,
    }
}
