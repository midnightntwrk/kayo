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

    /// Returns `true` for the requirements that only a proof of unambiguity satisfies
    /// (`ll1`, `lr1`, `unambiguous`); for a Tier B scanner grammar that proof includes Z3-proved
    /// scanner rule disjointness.
    #[must_use]
    pub const fn requires_proved_unambiguity(self) -> bool {
        matches!(self, Self::Ll1 | Self::Lr1 | Self::Unambiguous)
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
    /// Tier A lexical clash: two terminals match the same lexeme in one context. GLR and Earley
    /// parsing do not resolve a clash in the lexer, so only the advisory `any` requirement
    /// accepts this class.
    LexicalClash,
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
            Self::LexicalClash => "Lexical clash (unresolved)",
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
///
/// A Tier B scanner grammar is never reported proved unambiguous here: its row starts with
/// `proved_unambiguous = false` and `scanner_disjoint_proved = None`, and it meets only
/// requirements that do not need a proof of unambiguity. Only
/// [`upgrade_scanner_row`] (called after Z3 proved every scanner rule pair disjoint) may
/// upgrade it.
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
        let mut conflicts = Vec::new();
        let class = if has_guards_or_params {
            GrammarClass::DataDependent
        } else {
            let table = cached_lalr1_table(grammar);
            conflicts.extend(table.conflicts.iter().cloned());
            conflicts.extend(table.lexical_clashes.iter().cloned());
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
            conflicts,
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
    } else if !table.lexical_clashes.is_empty() {
        (GrammarClass::LexicalClash, None)
    } else {
        (GrammarClass::GlrConflicts, None)
    };

    let (proved_unambiguous, meets_requirement) = if scanner_machine.is_some() {
        (
            false,
            class.satisfies(req) && !req.requires_proved_unambiguity(),
        )
    } else {
        (class.is_proved_unambiguous(), class.satisfies(req))
    };

    GrammarProofRow {
        case_id: case_id.to_owned(),
        grammar_name: grammar.name.clone(),
        class,
        required_class: req,
        proved_unambiguous,
        meets_requirement,
        rule_count: grammar.rule_count(),
        lr1_states: table.state_count,
        conflicts: all_conflicts,
        ambiguity_witness,
        scanner_machine,
        scanner_disjoint_proved: None,
    }
}

/// Evidence that Z3 produced (or failed to produce) about a Tier B scanner's rule disjointness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScannerDisjointness {
    /// Z3 is not installed, so no pair was checked.
    Z3Unavailable,
    /// The Z3 run for the specification failed before reporting overlap results.
    Z3ToolError(String),
    /// Z3 ran; `expected_pairs` is the number of rule pairs the overlap plan enumerated for the
    /// scanner machine, and `rows` the `(pair, status, detail)` overlap rows it reported.
    Checked {
        /// Number of rule pairs enumerated for the scanner machine.
        expected_pairs: usize,
        /// Reported overlap rows for the scanner machine.
        rows: Vec<(String, String, String)>,
    },
}

/// Resolves a Tier B scanner grammar row from the Z3 disjointness evidence.
///
/// The row is upgraded (`scanner_disjoint_proved = Some(true)`, and `proved_unambiguous` /
/// `meets_requirement` recomputed from the class) only when Z3 ran, every reported row is
/// `disjoint`, and the number of rows equals the number of enumerated pairs. Every other case sets
/// `scanner_disjoint_proved = Some(false)`, records the reason as a conflict, and keeps the row
/// failing any requirement that needs a proof of unambiguity.
pub fn upgrade_scanner_row(row: &mut GrammarProofRow, evidence: &ScannerDisjointness) {
    let Some(scanner) = row.scanner_machine.clone() else {
        return;
    };
    let failures: Vec<String> = match evidence {
        ScannerDisjointness::Z3Unavailable => vec![format!(
            "Tier B scanner `{scanner}` disjointness not proved: z3 unavailable"
        )],
        ScannerDisjointness::Z3ToolError(detail) => vec![format!(
            "Tier B scanner `{scanner}` disjointness not proved: z3 tool error ({detail})"
        )],
        ScannerDisjointness::Checked {
            expected_pairs,
            rows,
        } => {
            let mut bad: Vec<String> = rows
                .iter()
                .filter(|(_, status, _)| status != "disjoint")
                .map(|(pair, status, detail)| {
                    format!("Tier B scanner `{scanner}` rule pair `{pair}` is {status} ({detail})")
                })
                .collect();
            if rows.len() != *expected_pairs {
                bad.push(format!(
                    "Tier B scanner `{scanner}` disjointness not proved: z3 reported {} of {expected_pairs} rule pair(s)",
                    rows.len()
                ));
            }
            bad
        }
    };
    if failures.is_empty() {
        row.scanner_disjoint_proved = Some(true);
        row.proved_unambiguous = row.class.is_proved_unambiguous();
        row.meets_requirement = row.class.satisfies(row.required_class);
    } else {
        row.scanner_disjoint_proved = Some(false);
        row.conflicts.extend(failures);
        row.proved_unambiguous = false;
        row.meets_requirement =
            row.class.satisfies(row.required_class) && !row.required_class.requires_proved_unambiguity();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scanner_row(class: GrammarClass, req: GrammarClassRequirement) -> GrammarProofRow {
        GrammarProofRow {
            case_id: "tier-b".to_owned(),
            grammar_name: "PyGrammar".to_owned(),
            class,
            required_class: req,
            proved_unambiguous: false,
            meets_requirement: class.satisfies(req) && !req.requires_proved_unambiguity(),
            rule_count: 4,
            lr1_states: 9,
            conflicts: Vec::new(),
            ambiguity_witness: None,
            scanner_machine: Some("PyIndentScanner".to_owned()),
            scanner_disjoint_proved: None,
        }
    }

    fn row(pair: &str, status: &str) -> (String, String, String) {
        (pair.to_owned(), status.to_owned(), String::new())
    }

    #[test]
    fn lexical_clash_satisfies_only_the_advisory_requirement() {
        use GrammarClassRequirement as R;
        assert!(GrammarClass::LexicalClash.satisfies(R::Any));
        for req in [R::DataDependent, R::Glr, R::Unambiguous, R::Lr1, R::Ll1] {
            assert!(!GrammarClass::LexicalClash.satisfies(req), "{req:?}");
        }
        assert!(!GrammarClass::LexicalClash.is_proved_unambiguous());
        assert!(GrammarClass::GlrConflicts.satisfies(R::Glr));
    }

    #[test]
    fn strict_requirements_need_a_proof_of_unambiguity() {
        use GrammarClassRequirement as R;
        for req in [R::Ll1, R::Lr1, R::Unambiguous] {
            assert!(req.requires_proved_unambiguity(), "{req:?}");
        }
        for req in [R::Any, R::DataDependent, R::Glr] {
            assert!(!req.requires_proved_unambiguity(), "{req:?}");
        }
    }

    #[test]
    fn scanner_rows_fail_closed_without_a_complete_z3_proof() {
        let req = GrammarClassRequirement::Lr1;
        let start = scanner_row(GrammarClass::Lr1, req);
        assert!(!start.proved_unambiguous && !start.meets_requirement);

        let mut missing = start.clone();
        upgrade_scanner_row(&mut missing, &ScannerDisjointness::Z3Unavailable);
        assert_eq!(missing.scanner_disjoint_proved, Some(false));
        assert!(!missing.proved_unambiguous && !missing.meets_requirement);
        assert!(missing.conflicts[0].contains("z3 unavailable"));

        let mut crashed = start.clone();
        upgrade_scanner_row(
            &mut crashed,
            &ScannerDisjointness::Z3ToolError("spawn failed".to_owned()),
        );
        assert_eq!(crashed.scanner_disjoint_proved, Some(false));
        assert!(!crashed.meets_requirement);
        assert!(crashed.conflicts[0].contains("z3 tool error"));

        let mut empty = start.clone();
        upgrade_scanner_row(
            &mut empty,
            &ScannerDisjointness::Checked {
                expected_pairs: 3,
                rows: Vec::new(),
            },
        );
        assert_eq!(
            empty.scanner_disjoint_proved,
            Some(false),
            "absence of overlap rows is not a proof"
        );
        assert!(!empty.meets_requirement);

        let mut partial = start.clone();
        upgrade_scanner_row(
            &mut partial,
            &ScannerDisjointness::Checked {
                expected_pairs: 2,
                rows: vec![row("a vs b", "disjoint")],
            },
        );
        assert_eq!(partial.scanner_disjoint_proved, Some(false));

        let mut overlapping = start.clone();
        upgrade_scanner_row(
            &mut overlapping,
            &ScannerDisjointness::Checked {
                expected_pairs: 2,
                rows: vec![row("a vs b", "disjoint"), row("a vs c", "unknown")],
            },
        );
        assert_eq!(overlapping.scanner_disjoint_proved, Some(false));
        assert!(overlapping.conflicts.iter().any(|c| c.contains("a vs c")));

        let mut proved = start;
        upgrade_scanner_row(
            &mut proved,
            &ScannerDisjointness::Checked {
                expected_pairs: 2,
                rows: vec![row("a vs b", "disjoint"), row("a vs c", "disjoint")],
            },
        );
        assert_eq!(proved.scanner_disjoint_proved, Some(true));
        assert!(proved.proved_unambiguous && proved.meets_requirement);
        assert!(proved.conflicts.is_empty());
    }

    #[test]
    fn advisory_scanner_requirements_still_pass_without_z3() {
        let mut row = scanner_row(GrammarClass::Lr1, GrammarClassRequirement::Glr);
        assert!(row.meets_requirement);
        upgrade_scanner_row(&mut row, &ScannerDisjointness::Z3Unavailable);
        assert!(row.meets_requirement, "glr needs no proof of unambiguity");
        assert!(!row.proved_unambiguous);
    }

    #[test]
    fn non_scanner_rows_are_left_untouched() {
        let mut row = scanner_row(GrammarClass::Lr1, GrammarClassRequirement::Lr1);
        row.scanner_machine = None;
        let before = row.clone();
        upgrade_scanner_row(&mut row, &ScannerDisjointness::Z3Unavailable);
        assert_eq!(row, before);
    }
}
