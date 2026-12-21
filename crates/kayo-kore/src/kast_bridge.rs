//! Structural KORE-to-KAST bijection matching `kore-syntax.k` constructor labels.

use std::hash::{Hash, Hasher};

use serde::{Deserialize, Deserializer, Serialize, Serializer};
use thiserror::Error;

use crate::ast::{
    Attributes, Definition, Identifier, KoreError, Module, Pattern, Sentence, Sort, Variable,
    VariableKind,
};
use crate::parser::{parse_definition_canonical, parse_pattern_canonical, parse_sort};
use crate::string::{quote_str, unquote_lenient_code_points};

/// KAST token sort for plain KORE identifiers (`KoreId`).
pub const TOKEN_SORT_ID: &str = "KoreId";
/// KAST token sort for backslash-prefixed KORE symbol identifiers (`KoreSlashId`).
pub const TOKEN_SORT_SLASH_ID: &str = "KoreSlashId";
/// KAST token sort for `@`-prefixed KORE set variable identifiers (`KoreSetVarId`).
pub const TOKEN_SORT_SET_VAR_ID: &str = "KoreSetVarId";
/// KAST token sort for quoted KORE string literals (`KoreString`).
pub const TOKEN_SORT_STRING: &str = "KoreString";

/// KAST label for `KoreDefinition`.
pub const LABEL_DEFINITION: &str = "kore'Definition";
/// KAST cons label for `KoreModules` (`NeList{KoreModule, ""}`).
pub const LABEL_MODULES: &str = "kore'Modules";
/// KAST terminator label for `KoreModules`.
pub const NIL_MODULES: &str = ".List{\"kore'Modules\"}";
/// KAST label for `KoreModule`.
pub const LABEL_MODULE: &str = "kore'Module";
/// KAST cons label for `KoreSentences`.
pub const LABEL_SENTENCES: &str = "kore'Sentences";
/// KAST terminator label for `KoreSentences`.
pub const NIL_SENTENCES: &str = ".List{\"kore'Sentences\"}";

/// KAST label for `import`.
pub const LABEL_IMPORT: &str = "kore'Import";
/// KAST label for `sort`.
pub const LABEL_SORT_DECL: &str = "kore'SortDecl";
/// KAST label for `hooked-sort`.
pub const LABEL_HOOKED_SORT_DECL: &str = "kore'HookedSortDecl";
/// KAST label for `KoreHead`.
pub const LABEL_HEAD: &str = "kore'Head";
/// KAST label for `symbol`.
pub const LABEL_SYMBOL_DECL: &str = "kore'SymbolDecl";
/// KAST label for `hooked-symbol`.
pub const LABEL_HOOKED_SYMBOL_DECL: &str = "kore'HookedSymbolDecl";
/// KAST label for `alias`.
pub const LABEL_ALIAS_DECL: &str = "kore'AliasDecl";
/// KAST label for `axiom`.
pub const LABEL_AXIOM: &str = "kore'Axiom";
/// KAST label for `claim`.
pub const LABEL_CLAIM: &str = "kore'Claim";

/// KAST label for `KoreAttrs`.
pub const LABEL_ATTRS: &str = "kore'Attrs";
/// KAST cons label for `KoreAppList`.
pub const LABEL_APP_LIST: &str = "kore'AppList";
/// KAST terminator label for `KoreAppList`.
pub const NIL_APP_LIST: &str = ".List{\"kore'AppList\"}";

/// KAST label for `KoreSort` application.
pub const LABEL_SORT_APP: &str = "kore'Sort'App";
/// KAST cons label for `KoreSorts`.
pub const LABEL_SORTS: &str = "kore'Sorts";
/// KAST terminator label for `KoreSorts`.
pub const NIL_SORTS: &str = ".List{\"kore'Sorts\"}";
/// KAST cons label for `KoreSortVars`.
pub const LABEL_SORT_VARS: &str = "kore'SortVars";
/// KAST terminator label for `KoreSortVars`.
pub const NIL_SORT_VARS: &str = ".List{\"kore'SortVars\"}";

/// KAST label for `KoreElemVar`.
pub const LABEL_ELEM_VAR: &str = "kore'ElemVar";
/// KAST label for `KoreSetVar`.
pub const LABEL_SET_VAR: &str = "kore'SetVar";
/// KAST label for `KoreApp`.
pub const LABEL_APP: &str = "kore'App";
/// KAST cons label for `KorePatterns`.
pub const LABEL_PATTERNS: &str = "kore'Patterns";
/// KAST terminator label for `KorePatterns`.
pub const NIL_PATTERNS: &str = ".List{\"kore'Patterns\"}";

/// KAST label for `\top`.
pub const LABEL_TOP: &str = "kore'Top";
/// KAST label for `\bottom`.
pub const LABEL_BOTTOM: &str = "kore'Bottom";
/// KAST label for `\not`.
pub const LABEL_NOT: &str = "kore'Not";
/// KAST label for `\and`.
pub const LABEL_AND: &str = "kore'And";
/// KAST label for `\or`.
pub const LABEL_OR: &str = "kore'Or";
/// KAST label for `\implies`.
pub const LABEL_IMPLIES: &str = "kore'Implies";
/// KAST label for `\iff`.
pub const LABEL_IFF: &str = "kore'Iff";
/// KAST label for `\exists`.
pub const LABEL_EXISTS: &str = "kore'Exists";
/// KAST label for `\forall`.
pub const LABEL_FORALL: &str = "kore'Forall";
/// KAST label for `\mu`.
pub const LABEL_MU: &str = "kore'Mu";
/// KAST label for `\nu`.
pub const LABEL_NU: &str = "kore'Nu";
/// KAST label for `\ceil`.
pub const LABEL_CEIL: &str = "kore'Ceil";
/// KAST label for `\floor`.
pub const LABEL_FLOOR: &str = "kore'Floor";
/// KAST label for `\equals`.
pub const LABEL_EQUALS: &str = "kore'Equals";
/// KAST label for `\in`.
pub const LABEL_IN: &str = "kore'In";
/// KAST label for `\next`.
pub const LABEL_NEXT: &str = "kore'Next";
/// KAST label for `\rewrites`.
pub const LABEL_REWRITES: &str = "kore'Rewrites";
/// KAST label for `\dv`.
pub const LABEL_DV: &str = "kore'Dv";
/// KAST label for `\left-assoc`.
pub const LABEL_LEFT_ASSOC: &str = "kore'LeftAssoc";
/// KAST label for `\right-assoc`.
pub const LABEL_RIGHT_ASSOC: &str = "kore'RightAssoc";

/// Complete table of all 48 `kore-syntax.k` constructor labels, their exact emitted KORE symbol
/// names, and their constructor arities.
pub const ALL_KORE_SYNTAX_SYMBOLS: &[(&str, &str, usize)] = &[
    (LABEL_SORT_APP, "Lblkore'Apos'Sort'Apos'App", 2),
    (LABEL_SORTS, "Lblkore'Apos'Sorts", 2),
    (NIL_SORTS, "Lbl'Stop'List'LBraQuot'kore'Apos'Sorts'QuotRBra'", 0),
    (LABEL_SORT_VARS, "Lblkore'Apos'SortVars", 2),
    (NIL_SORT_VARS, "Lbl'Stop'List'LBraQuot'kore'Apos'SortVars'QuotRBra'", 0),
    (LABEL_ELEM_VAR, "Lblkore'Apos'ElemVar", 2),
    (LABEL_SET_VAR, "Lblkore'Apos'SetVar", 2),
    (LABEL_APP, "Lblkore'Apos'App", 3),
    (LABEL_PATTERNS, "Lblkore'Apos'Patterns", 2),
    (NIL_PATTERNS, "Lbl'Stop'List'LBraQuot'kore'Apos'Patterns'QuotRBra'", 0),
    (LABEL_TOP, "Lblkore'Apos'Top", 1),
    (LABEL_BOTTOM, "Lblkore'Apos'Bottom", 1),
    (LABEL_NOT, "Lblkore'Apos'Not", 2),
    (LABEL_AND, "Lblkore'Apos'And", 2),
    (LABEL_OR, "Lblkore'Apos'Or", 2),
    (LABEL_IMPLIES, "Lblkore'Apos'Implies", 3),
    (LABEL_IFF, "Lblkore'Apos'Iff", 3),
    (LABEL_EXISTS, "Lblkore'Apos'Exists", 3),
    (LABEL_FORALL, "Lblkore'Apos'Forall", 3),
    (LABEL_MU, "Lblkore'Apos'Mu", 2),
    (LABEL_NU, "Lblkore'Apos'Nu", 2),
    (LABEL_CEIL, "Lblkore'Apos'Ceil", 3),
    (LABEL_FLOOR, "Lblkore'Apos'Floor", 3),
    (LABEL_EQUALS, "Lblkore'Apos'Equals", 4),
    (LABEL_IN, "Lblkore'Apos'In", 4),
    (LABEL_NEXT, "Lblkore'Apos'Next", 2),
    (LABEL_REWRITES, "Lblkore'Apos'Rewrites", 3),
    (LABEL_DV, "Lblkore'Apos'Dv", 2),
    (LABEL_LEFT_ASSOC, "Lblkore'Apos'LeftAssoc", 1),
    (LABEL_RIGHT_ASSOC, "Lblkore'Apos'RightAssoc", 1),
    (LABEL_ATTRS, "Lblkore'Apos'Attrs", 1),
    (LABEL_APP_LIST, "Lblkore'Apos'AppList", 2),
    (NIL_APP_LIST, "Lbl'Stop'List'LBraQuot'kore'Apos'AppList'QuotRBra'", 0),
    (LABEL_HEAD, "Lblkore'Apos'Head", 2),
    (LABEL_IMPORT, "Lblkore'Apos'Import", 2),
    (LABEL_SORT_DECL, "Lblkore'Apos'SortDecl", 3),
    (LABEL_HOOKED_SORT_DECL, "Lblkore'Apos'HookedSortDecl", 3),
    (LABEL_SYMBOL_DECL, "Lblkore'Apos'SymbolDecl", 4),
    (LABEL_HOOKED_SYMBOL_DECL, "Lblkore'Apos'HookedSymbolDecl", 4),
    (LABEL_ALIAS_DECL, "Lblkore'Apos'AliasDecl", 6),
    (LABEL_AXIOM, "Lblkore'Apos'Axiom", 3),
    (LABEL_CLAIM, "Lblkore'Apos'Claim", 3),
    (LABEL_SENTENCES, "Lblkore'Apos'Sentences", 2),
    (NIL_SENTENCES, "Lbl'Stop'List'LBraQuot'kore'Apos'Sentences'QuotRBra'", 0),
    (LABEL_MODULE, "Lblkore'Apos'Module", 3),
    (LABEL_MODULES, "Lblkore'Apos'Modules", 2),
    (NIL_MODULES, "Lbl'Stop'List'LBraQuot'kore'Apos'Modules'QuotRBra'", 0),
    (LABEL_DEFINITION, "Lblkore'Apos'Definition", 2),
];

/// Maps a `kore-syntax.k` KAST constructor label to its exact emitted KORE symbol name.
#[must_use]
pub fn kast_label_to_kore_symbol(label: &str) -> Option<&'static str> {
    match label {
        LABEL_SORT_APP => Some("Lblkore'Apos'Sort'Apos'App"),
        LABEL_SORTS => Some("Lblkore'Apos'Sorts"),
        NIL_SORTS => Some("Lbl'Stop'List'LBraQuot'kore'Apos'Sorts'QuotRBra'"),
        LABEL_SORT_VARS => Some("Lblkore'Apos'SortVars"),
        NIL_SORT_VARS => Some("Lbl'Stop'List'LBraQuot'kore'Apos'SortVars'QuotRBra'"),
        LABEL_ELEM_VAR => Some("Lblkore'Apos'ElemVar"),
        LABEL_SET_VAR => Some("Lblkore'Apos'SetVar"),
        LABEL_APP => Some("Lblkore'Apos'App"),
        LABEL_PATTERNS => Some("Lblkore'Apos'Patterns"),
        NIL_PATTERNS => Some("Lbl'Stop'List'LBraQuot'kore'Apos'Patterns'QuotRBra'"),
        LABEL_TOP => Some("Lblkore'Apos'Top"),
        LABEL_BOTTOM => Some("Lblkore'Apos'Bottom"),
        LABEL_NOT => Some("Lblkore'Apos'Not"),
        LABEL_AND => Some("Lblkore'Apos'And"),
        LABEL_OR => Some("Lblkore'Apos'Or"),
        LABEL_IMPLIES => Some("Lblkore'Apos'Implies"),
        LABEL_IFF => Some("Lblkore'Apos'Iff"),
        LABEL_EXISTS => Some("Lblkore'Apos'Exists"),
        LABEL_FORALL => Some("Lblkore'Apos'Forall"),
        LABEL_MU => Some("Lblkore'Apos'Mu"),
        LABEL_NU => Some("Lblkore'Apos'Nu"),
        LABEL_CEIL => Some("Lblkore'Apos'Ceil"),
        LABEL_FLOOR => Some("Lblkore'Apos'Floor"),
        LABEL_EQUALS => Some("Lblkore'Apos'Equals"),
        LABEL_IN => Some("Lblkore'Apos'In"),
        LABEL_NEXT => Some("Lblkore'Apos'Next"),
        LABEL_REWRITES => Some("Lblkore'Apos'Rewrites"),
        LABEL_DV => Some("Lblkore'Apos'Dv"),
        LABEL_LEFT_ASSOC => Some("Lblkore'Apos'LeftAssoc"),
        LABEL_RIGHT_ASSOC => Some("Lblkore'Apos'RightAssoc"),
        LABEL_ATTRS => Some("Lblkore'Apos'Attrs"),
        LABEL_APP_LIST => Some("Lblkore'Apos'AppList"),
        NIL_APP_LIST => Some("Lbl'Stop'List'LBraQuot'kore'Apos'AppList'QuotRBra'"),
        LABEL_HEAD => Some("Lblkore'Apos'Head"),
        LABEL_IMPORT => Some("Lblkore'Apos'Import"),
        LABEL_SORT_DECL => Some("Lblkore'Apos'SortDecl"),
        LABEL_HOOKED_SORT_DECL => Some("Lblkore'Apos'HookedSortDecl"),
        LABEL_SYMBOL_DECL => Some("Lblkore'Apos'SymbolDecl"),
        LABEL_HOOKED_SYMBOL_DECL => Some("Lblkore'Apos'HookedSymbolDecl"),
        LABEL_ALIAS_DECL => Some("Lblkore'Apos'AliasDecl"),
        LABEL_AXIOM => Some("Lblkore'Apos'Axiom"),
        LABEL_CLAIM => Some("Lblkore'Apos'Claim"),
        LABEL_SENTENCES => Some("Lblkore'Apos'Sentences"),
        NIL_SENTENCES => Some("Lbl'Stop'List'LBraQuot'kore'Apos'Sentences'QuotRBra'"),
        LABEL_MODULE => Some("Lblkore'Apos'Module"),
        LABEL_MODULES => Some("Lblkore'Apos'Modules"),
        NIL_MODULES => Some("Lbl'Stop'List'LBraQuot'kore'Apos'Modules'QuotRBra'"),
        LABEL_DEFINITION => Some("Lblkore'Apos'Definition"),
        _ => None,
    }
}

/// Maps an emitted `kore-syntax.k` KORE symbol name back to its KAST label.
#[must_use]
pub fn kore_symbol_to_kast_label(symbol: &str) -> Option<&'static str> {
    match symbol {
        "Lblkore'Apos'Sort'Apos'App" => Some(LABEL_SORT_APP),
        "Lblkore'Apos'Sorts" => Some(LABEL_SORTS),
        "Lbl'Stop'List'LBraQuot'kore'Apos'Sorts'QuotRBra'" => Some(NIL_SORTS),
        "Lblkore'Apos'SortVars" => Some(LABEL_SORT_VARS),
        "Lbl'Stop'List'LBraQuot'kore'Apos'SortVars'QuotRBra'" => Some(NIL_SORT_VARS),
        "Lblkore'Apos'ElemVar" => Some(LABEL_ELEM_VAR),
        "Lblkore'Apos'SetVar" => Some(LABEL_SET_VAR),
        "Lblkore'Apos'App" => Some(LABEL_APP),
        "Lblkore'Apos'Patterns" => Some(LABEL_PATTERNS),
        "Lbl'Stop'List'LBraQuot'kore'Apos'Patterns'QuotRBra'" => Some(NIL_PATTERNS),
        "Lblkore'Apos'Top" => Some(LABEL_TOP),
        "Lblkore'Apos'Bottom" => Some(LABEL_BOTTOM),
        "Lblkore'Apos'Not" => Some(LABEL_NOT),
        "Lblkore'Apos'And" => Some(LABEL_AND),
        "Lblkore'Apos'Or" => Some(LABEL_OR),
        "Lblkore'Apos'Implies" => Some(LABEL_IMPLIES),
        "Lblkore'Apos'Iff" => Some(LABEL_IFF),
        "Lblkore'Apos'Exists" => Some(LABEL_EXISTS),
        "Lblkore'Apos'Forall" => Some(LABEL_FORALL),
        "Lblkore'Apos'Mu" => Some(LABEL_MU),
        "Lblkore'Apos'Nu" => Some(LABEL_NU),
        "Lblkore'Apos'Ceil" => Some(LABEL_CEIL),
        "Lblkore'Apos'Floor" => Some(LABEL_FLOOR),
        "Lblkore'Apos'Equals" => Some(LABEL_EQUALS),
        "Lblkore'Apos'In" => Some(LABEL_IN),
        "Lblkore'Apos'Next" => Some(LABEL_NEXT),
        "Lblkore'Apos'Rewrites" => Some(LABEL_REWRITES),
        "Lblkore'Apos'Dv" => Some(LABEL_DV),
        "Lblkore'Apos'LeftAssoc" => Some(LABEL_LEFT_ASSOC),
        "Lblkore'Apos'RightAssoc" => Some(LABEL_RIGHT_ASSOC),
        "Lblkore'Apos'Attrs" => Some(LABEL_ATTRS),
        "Lblkore'Apos'AppList" => Some(LABEL_APP_LIST),
        "Lbl'Stop'List'LBraQuot'kore'Apos'AppList'QuotRBra'" => Some(NIL_APP_LIST),
        "Lblkore'Apos'Head" => Some(LABEL_HEAD),
        "Lblkore'Apos'Import" => Some(LABEL_IMPORT),
        "Lblkore'Apos'SortDecl" => Some(LABEL_SORT_DECL),
        "Lblkore'Apos'HookedSortDecl" => Some(LABEL_HOOKED_SORT_DECL),
        "Lblkore'Apos'SymbolDecl" => Some(LABEL_SYMBOL_DECL),
        "Lblkore'Apos'HookedSymbolDecl" => Some(LABEL_HOOKED_SYMBOL_DECL),
        "Lblkore'Apos'AliasDecl" => Some(LABEL_ALIAS_DECL),
        "Lblkore'Apos'Axiom" => Some(LABEL_AXIOM),
        "Lblkore'Apos'Claim" => Some(LABEL_CLAIM),
        "Lblkore'Apos'Sentences" => Some(LABEL_SENTENCES),
        "Lbl'Stop'List'LBraQuot'kore'Apos'Sentences'QuotRBra'" => Some(NIL_SENTENCES),
        "Lblkore'Apos'Module" => Some(LABEL_MODULE),
        "Lblkore'Apos'Modules" => Some(LABEL_MODULES),
        "Lbl'Stop'List'LBraQuot'kore'Apos'Modules'QuotRBra'" => Some(NIL_MODULES),
        "Lblkore'Apos'Definition" => Some(LABEL_DEFINITION),
        _ => None,
    }
}

/// Maps a `kore-syntax.k` KAST token sort name to its emitted KORE sort name.
#[must_use]
pub fn kore_token_sort(token_sort: &str) -> Option<&'static str> {
    match token_sort {
        TOKEN_SORT_ID => Some("SortKoreId"),
        TOKEN_SORT_SLASH_ID => Some("SortKoreSlashId"),
        TOKEN_SORT_SET_VAR_ID => Some("SortKoreSetVarId"),
        TOKEN_SORT_STRING => Some("SortKoreString"),
        _ => None,
    }
}

/// Clean KAST term representation matching `kore-syntax.k` productions with iterative stack-safe
/// `Clone`, `PartialEq`, `Hash`, `Drop`, `Serialize`, and `Deserialize`.
#[derive(Debug)]
pub enum KastTerm {
    /// KAST constructor application (`KApply`).
    Apply {
        /// Exact `kore-syntax.k` symbol label.
        label: String,
        /// Ordered child terms.
        args: Vec<KastTerm>,
    },
    /// KAST lexical token (`KToken`).
    Token {
        /// Raw lexical spelling (including surrounding quotes for `KoreString`).
        value: String,
        /// KAST token sort name.
        sort: String,
    },
}

impl KastTerm {
    /// Constructs a [`KastTerm::Apply`] node.
    #[must_use]
    pub fn apply(label: impl Into<String>, args: Vec<Self>) -> Self {
        Self::Apply {
            label: label.into(),
            args,
        }
    }

    /// Constructs a [`KastTerm::Token`] node.
    #[must_use]
    pub fn token(value: impl Into<String>, sort: impl Into<String>) -> Self {
        Self::Token {
            value: value.into(),
            sort: sort.into(),
        }
    }
}

impl Clone for KastTerm {
    fn clone(&self) -> Self {
        struct Frame<'a> {
            label: &'a str,
            args: &'a [KastTerm],
            built: Vec<KastTerm>,
        }

        let (label, args) = match self {
            Self::Token { value, sort } => {
                return Self::Token {
                    value: value.clone(),
                    sort: sort.clone(),
                };
            }
            Self::Apply { label, args } if args.is_empty() => {
                return Self::Apply {
                    label: label.clone(),
                    args: Vec::new(),
                };
            }
            Self::Apply { label, args } => (label.as_str(), args.as_slice()),
        };

        let mut stack = vec![Frame {
            label,
            args,
            built: Vec::with_capacity(args.len()),
        }];
        while let Some(last_idx) = stack.len().checked_sub(1) {
            let next_arg = {
                let frame = &stack[last_idx];
                frame.args.get(frame.built.len())
            };
            if let Some(arg) = next_arg {
                match arg {
                    Self::Token { value, sort } => stack[last_idx].built.push(Self::Token {
                        value: value.clone(),
                        sort: sort.clone(),
                    }),
                    Self::Apply { label, args } if args.is_empty() => {
                        stack[last_idx].built.push(Self::Apply {
                            label: label.clone(),
                            args: Vec::new(),
                        });
                    }
                    Self::Apply { label, args } => stack.push(Frame {
                        label: label.as_str(),
                        args: args.as_slice(),
                        built: Vec::with_capacity(args.len()),
                    }),
                }
                continue;
            }
            if let Some(done) = stack.pop() {
                let built = Self::Apply {
                    label: done.label.to_owned(),
                    args: done.built,
                };
                if let Some(parent) = stack.last_mut() {
                    parent.built.push(built);
                } else {
                    return built;
                }
            }
        }
        Self::Apply {
            label: label.to_owned(),
            args: Vec::new(),
        }
    }
}

impl PartialEq for KastTerm {
    fn eq(&self, other: &Self) -> bool {
        let mut work = vec![(self, other)];
        while let Some((left, right)) = work.pop() {
            match (left, right) {
                (
                    Self::Token {
                        value: lv,
                        sort: ls,
                    },
                    Self::Token {
                        value: rv,
                        sort: rs,
                    },
                ) => {
                    if lv != rv || ls != rs {
                        return false;
                    }
                }
                (
                    Self::Apply {
                        label: ll,
                        args: la,
                    },
                    Self::Apply {
                        label: rl,
                        args: ra,
                    },
                ) => {
                    if ll != rl || la.len() != ra.len() {
                        return false;
                    }
                    for (l_arg, r_arg) in la.iter().zip(ra.iter()).rev() {
                        work.push((l_arg, r_arg));
                    }
                }
                (Self::Token { .. }, Self::Apply { .. })
                | (Self::Apply { .. }, Self::Token { .. }) => return false,
            }
        }
        true
    }
}

impl Eq for KastTerm {}

impl Hash for KastTerm {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let mut work = vec![self];
        while let Some(node) = work.pop() {
            match node {
                Self::Token { value, sort } => {
                    0_u8.hash(state);
                    value.hash(state);
                    sort.hash(state);
                }
                Self::Apply { label, args } => {
                    1_u8.hash(state);
                    label.hash(state);
                    args.len().hash(state);
                    for arg in args.iter().rev() {
                        work.push(arg);
                    }
                }
            }
        }
    }
}

impl Drop for KastTerm {
    fn drop(&mut self) {
        let mut work = Vec::new();
        if let Self::Apply { args, .. } = self {
            work.append(args);
        }
        while let Some(mut node) = work.pop() {
            if let Self::Apply { args, .. } = &mut node {
                work.append(args);
            }
        }
    }
}

/// Errors produced by the structural KORE-to-KAST bridge.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum KastBridgeError {
    /// Malformed KORE input must fall back to the `kore-syntax.k` parser for `refused(...)` classification.
    #[error("malformed KORE input requires fallback parser: {0}")]
    RequiresFallbackParser(#[from] KoreError),
    /// Programmatic KORE AST construct cannot be represented directly in `kore-syntax.k`.
    #[error("unrepresentable KORE construct for KAST bridge: {0}")]
    UnrepresentableKore(String),
    /// KAST term did not match the expected `kore-syntax.k` constructor label, sort, or arity.
    #[error("invalid KAST term: {0}")]
    InvalidKast(String),
}

/// Parses textual KORE into a `KoreDefinition` [`KastTerm`], returning
/// [`KastBridgeError::RequiresFallbackParser`] on any malformed KORE input.
///
/// # Errors
/// Returns [`KastBridgeError::RequiresFallbackParser`] when the input fails strict KORE parsing or
/// uses constructs outside `kore-syntax.k`.
///
/// String literals must already use the canonical `quote_str` spelling so the fast-path bridge
/// never respells string tokens differently from `kore-syntax.k`; the check runs inside the single
/// parsing pass.
pub fn parse_definition_to_kast(input: &str) -> Result<KastTerm, KastBridgeError> {
    let def = parse_definition_canonical(input)?;
    definition_to_kast(&def).map_err(promote_unrepresentable_to_fallback)
}

/// Parses textual KORE into a `KorePattern` [`KastTerm`], returning
/// [`KastBridgeError::RequiresFallbackParser`] on any malformed KORE input.
///
/// # Errors
/// Returns [`KastBridgeError::RequiresFallbackParser`] when the input fails strict KORE parsing
/// or contains a non-canonical string literal spelling.
pub fn parse_pattern_to_kast(input: &str) -> Result<KastTerm, KastBridgeError> {
    let pattern = parse_pattern_canonical(input)?;
    pattern_to_kast(&pattern).map_err(promote_unrepresentable_to_fallback)
}

/// Parses textual KORE into a `KoreSort` [`KastTerm`], returning
/// [`KastBridgeError::RequiresFallbackParser`] on any malformed KORE input.
///
/// # Errors
/// Returns [`KastBridgeError::RequiresFallbackParser`] when the input fails strict KORE parsing.
pub fn parse_sort_to_kast(input: &str) -> Result<KastTerm, KastBridgeError> {
    let sort = parse_sort(input)?;
    Ok(sort_to_kast(&sort))
}

fn promote_unrepresentable_to_fallback(err: KastBridgeError) -> KastBridgeError {
    match err {
        KastBridgeError::UnrepresentableKore(msg) => {
            KastBridgeError::RequiresFallbackParser(KoreError::Validation(msg))
        }
        other => other,
    }
}

/// Converts a KORE [`Definition`] into a `KoreDefinition` [`KastTerm`].
///
/// # Errors
/// Returns [`KastBridgeError::UnrepresentableKore`] if the definition has zero modules or contains
/// non-application attribute patterns or alias left-hand sides.
pub fn definition_to_kast(definition: &Definition) -> Result<KastTerm, KastBridgeError> {
    if definition.modules.is_empty() {
        return Err(KastBridgeError::UnrepresentableKore(
            "kore-syntax.k requires at least one module in KoreDefinition".to_owned(),
        ));
    }
    let attrs = attributes_to_kast(&definition.attributes)?;
    let mut modules = Vec::with_capacity(definition.modules.len());
    for module in &definition.modules {
        modules.push(module_to_kast(module)?);
    }
    let modules_list = build_cons_list(LABEL_MODULES, NIL_MODULES, modules);
    Ok(KastTerm::apply(LABEL_DEFINITION, vec![attrs, modules_list]))
}

/// Converts a `KoreDefinition` [`KastTerm`] back into a KORE [`Definition`].
///
/// # Errors
/// Returns [`KastBridgeError::InvalidKast`] if the term does not conform to `kore-syntax.k`.
pub fn kast_to_definition(term: &KastTerm) -> Result<Definition, KastBridgeError> {
    let [attrs_term, modules_term] = expect_apply::<2>(term, LABEL_DEFINITION)?;
    let attributes = kast_to_attributes(attrs_term)?;
    let module_terms = read_cons_list(modules_term, LABEL_MODULES, NIL_MODULES)?;
    if module_terms.is_empty() {
        return Err(KastBridgeError::InvalidKast(
            "KoreModules non-empty list cannot be empty".to_owned(),
        ));
    }
    let mut modules = Vec::with_capacity(module_terms.len());
    for module_term in module_terms {
        modules.push(kast_to_module(module_term)?);
    }
    Ok(Definition {
        attributes,
        modules,
    })
}

/// Converts a KORE [`Sort`] iteratively into a `KoreSort` [`KastTerm`].
#[must_use]
pub fn sort_to_kast(sort: &Sort) -> KastTerm {
    struct Frame<'a> {
        name: &'a str,
        args: &'a [Sort],
        built: Vec<KastTerm>,
    }

    let (name, args) = match sort {
        Sort::Variable(id) => return KastTerm::token(id.as_str(), TOKEN_SORT_ID),
        Sort::Actual { name, args } if args.is_empty() => {
            return KastTerm::apply(
                LABEL_SORT_APP,
                vec![
                    KastTerm::token(name.as_str(), TOKEN_SORT_ID),
                    KastTerm::apply(NIL_SORTS, Vec::new()),
                ],
            );
        }
        Sort::Actual { name, args } => (name.as_str(), args.as_ref()),
    };

    let mut stack = vec![Frame {
        name,
        args,
        built: Vec::with_capacity(args.len()),
    }];
    while let Some(last_idx) = stack.len().checked_sub(1) {
        let next_arg = {
            let frame = &stack[last_idx];
            frame.args.get(frame.built.len())
        };
        if let Some(arg) = next_arg {
            match arg {
                Sort::Variable(id) => {
                    stack[last_idx]
                        .built
                        .push(KastTerm::token(id.as_str(), TOKEN_SORT_ID));
                }
                Sort::Actual { name, args } if args.is_empty() => {
                    stack[last_idx].built.push(KastTerm::apply(
                        LABEL_SORT_APP,
                        vec![
                            KastTerm::token(name.as_str(), TOKEN_SORT_ID),
                            KastTerm::apply(NIL_SORTS, Vec::new()),
                        ],
                    ));
                }
                Sort::Actual { name, args } => stack.push(Frame {
                    name: name.as_str(),
                    args: args.as_ref(),
                    built: Vec::with_capacity(args.len()),
                }),
            }
            continue;
        }
        if let Some(done) = stack.pop() {
            let sorts_list = build_cons_list(LABEL_SORTS, NIL_SORTS, done.built);
            let node = KastTerm::apply(
                LABEL_SORT_APP,
                vec![KastTerm::token(done.name, TOKEN_SORT_ID), sorts_list],
            );
            if let Some(parent) = stack.last_mut() {
                parent.built.push(node);
            } else {
                return node;
            }
        }
    }
    KastTerm::apply(
        LABEL_SORT_APP,
        vec![
            KastTerm::token(name, TOKEN_SORT_ID),
            KastTerm::apply(NIL_SORTS, Vec::new()),
        ],
    )
}

/// Converts a `KoreSort` [`KastTerm`] iteratively back into a KORE [`Sort`].
///
/// # Errors
/// Returns [`KastBridgeError::InvalidKast`] if the term is not a valid `KoreSort`.
pub fn kast_to_sort(term: &KastTerm) -> Result<Sort, KastBridgeError> {
    struct Frame<'a> {
        name: Identifier,
        items: Vec<&'a KastTerm>,
        built: Vec<Sort>,
    }

    let mut stack: Vec<Frame<'_>> = Vec::new();
    let mut cur = Some(term);
    loop {
        let ready = if let Some(node) = cur.take() {
            match node {
                KastTerm::Token { value, sort } if sort == TOKEN_SORT_ID => {
                    Sort::Variable(Identifier::new(value.as_str()))
                }
                KastTerm::Apply { label, args } if label == LABEL_SORT_APP => {
                    let [name_term, sorts_term] = expect_arity::<2>(label, args)?;
                    let name = Identifier::new(expect_token(name_term, TOKEN_SORT_ID)?);
                    let items = read_cons_list(sorts_term, LABEL_SORTS, NIL_SORTS)?;
                    if items.is_empty() {
                        Sort::Actual {
                            name,
                            args: Box::new([]),
                        }
                    } else {
                        let first = items[0];
                        let cap = items.len();
                        stack.push(Frame {
                            name,
                            items,
                            built: Vec::with_capacity(cap),
                        });
                        cur = Some(first);
                        continue;
                    }
                }
                _ => {
                    return Err(KastBridgeError::InvalidKast(
                        "expected KoreId token or kore'Sort'App".to_owned(),
                    ));
                }
            }
        } else {
            return Err(KastBridgeError::InvalidKast(
                "internal sort decoding state mismatch".to_owned(),
            ));
        };

        let mut finished = ready;
        loop {
            let Some(frame) = stack.last_mut() else {
                return Ok(finished);
            };
            frame.built.push(finished);
            if let Some(&next_item) = frame.items.get(frame.built.len()) {
                cur = Some(next_item);
                break;
            }
            let Some(done) = stack.pop() else {
                return Ok(Sort::Actual {
                    name: Identifier::new(""),
                    args: Box::new([]),
                });
            };
            finished = Sort::Actual {
                name: done.name,
                args: done.built.into_boxed_slice(),
            };
        }
    }
}

enum EncPatListKind {
    And(KastTerm),
    Or(KastTerm),
    App {
        symbol: KastTerm,
        sorts: KastTerm,
    },
    Assoc {
        assoc_label: &'static str,
        symbol: KastTerm,
        sorts: KastTerm,
    },
}

enum EncFrame<'a> {
    Unary {
        label: &'static str,
        prefix: Vec<KastTerm>,
    },
    Binary {
        label: &'static str,
        prefix: Vec<KastTerm>,
        second: Option<&'a Pattern>,
    },
    PatList {
        kind: EncPatListKind,
        children: &'a [Pattern],
        built: Vec<KastTerm>,
    },
}

enum EncStep<'a> {
    Done(KastTerm),
    Descend(&'a Pattern),
}

/// Converts a KORE [`Pattern`] iteratively into a `KorePattern` [`KastTerm`], preserving
/// wide and byte-encoded literal escaping.
///
/// # Errors
/// Returns [`KastBridgeError::UnrepresentableKore`] if a binder carries a mismatched variable kind.
pub fn pattern_to_kast(pattern: &Pattern) -> Result<KastTerm, KastBridgeError> {
    let mut stack: Vec<EncFrame<'_>> = Vec::new();
    let mut cur = pattern;

    loop {
        let mut finished = match start_encode_pattern(cur, &mut stack)? {
            EncStep::Done(leaf) => leaf,
            EncStep::Descend(child) => {
                cur = child;
                continue;
            }
        };

        loop {
            let Some(top) = stack.last_mut() else {
                return Ok(finished);
            };
            match top {
                EncFrame::Unary { .. } => {
                    let Some(EncFrame::Unary { label, mut prefix }) = stack.pop() else {
                        unreachable!();
                    };
                    prefix.push(finished);
                    finished = KastTerm::apply(label, prefix);
                }
                EncFrame::Binary {
                    prefix, second, ..
                } => {
                    prefix.push(finished);
                    if let Some(right) = second.take() {
                        cur = right;
                        break;
                    }
                    let Some(EncFrame::Binary { label, prefix, .. }) = stack.pop() else {
                        unreachable!();
                    };
                    finished = KastTerm::apply(label, prefix);
                }
                EncFrame::PatList {
                    children, built, ..
                } => {
                    built.push(finished);
                    if let Some(next_child) = children.get(built.len()) {
                        cur = next_child;
                        break;
                    }
                    let Some(EncFrame::PatList { kind, built, .. }) = stack.pop() else {
                        unreachable!();
                    };
                    let pats = build_cons_list(LABEL_PATTERNS, NIL_PATTERNS, built);
                    finished = match kind {
                        EncPatListKind::And(sort) => KastTerm::apply(LABEL_AND, vec![sort, pats]),
                        EncPatListKind::Or(sort) => KastTerm::apply(LABEL_OR, vec![sort, pats]),
                        EncPatListKind::App { symbol, sorts } => {
                            KastTerm::apply(LABEL_APP, vec![symbol, sorts, pats])
                        }
                        EncPatListKind::Assoc {
                            assoc_label,
                            symbol,
                            sorts,
                        } => KastTerm::apply(
                            assoc_label,
                            vec![KastTerm::apply(LABEL_APP, vec![symbol, sorts, pats])],
                        ),
                    };
                }
            }
        }
    }
}

fn start_encode_pattern<'a>(
    pattern: &'a Pattern,
    stack: &mut Vec<EncFrame<'a>>,
) -> Result<EncStep<'a>, KastBridgeError> {
    match pattern {
        Pattern::ElementVariable { name, sort } => Ok(EncStep::Done(elem_var_to_kast(name, sort))),
        Pattern::SetVariable { name, sort } => Ok(EncStep::Done(set_var_to_kast(name, sort))),
        Pattern::StringLiteral(value) => Ok(EncStep::Done(KastTerm::token(
            quote_str(value),
            TOKEN_SORT_STRING,
        ))),
        Pattern::DomainValue { sort, value } => Ok(EncStep::Done(KastTerm::apply(
            LABEL_DV,
            vec![
                sort_to_kast(sort),
                KastTerm::token(quote_str(value), TOKEN_SORT_STRING),
            ],
        ))),
        Pattern::Top { sort } => Ok(EncStep::Done(KastTerm::apply(
            LABEL_TOP,
            vec![sort_to_kast(sort)],
        ))),
        Pattern::Bottom { sort } => Ok(EncStep::Done(KastTerm::apply(
            LABEL_BOTTOM,
            vec![sort_to_kast(sort)],
        ))),
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } => Ok(start_encode_app(symbol, sort_args, args, None, stack)),
        Pattern::And { sort, args } | Pattern::Or { sort, args } => Ok(start_encode_junction(
            matches!(pattern, Pattern::And { .. }),
            sort,
            args,
            stack,
        )),
        Pattern::LeftAssoc {
            symbol,
            sort_args,
            args,
        } => Ok(start_encode_app(
            symbol,
            sort_args,
            args,
            Some(LABEL_LEFT_ASSOC),
            stack,
        )),
        Pattern::RightAssoc {
            symbol,
            sort_args,
            args,
        } => Ok(start_encode_app(
            symbol,
            sort_args,
            args,
            Some(LABEL_RIGHT_ASSOC),
            stack,
        )),
        other => start_encode_connective(other, stack),
    }
}

fn start_encode_app<'a>(
    symbol: &Identifier,
    sort_args: &[Sort],
    args: &'a [Pattern],
    assoc_label: Option<&'static str>,
    stack: &mut Vec<EncFrame<'a>>,
) -> EncStep<'a> {
    let sym = symbol_id_to_kast(symbol);
    let sorts = sorts_to_kast_list(sort_args);
    if let Some(first) = args.first() {
        let kind = match assoc_label {
            Some(assoc_label) => EncPatListKind::Assoc {
                assoc_label,
                symbol: sym,
                sorts,
            },
            None => EncPatListKind::App { symbol: sym, sorts },
        };
        stack.push(EncFrame::PatList {
            kind,
            children: args,
            built: Vec::with_capacity(args.len()),
        });
        EncStep::Descend(first)
    } else {
        let app = KastTerm::apply(
            LABEL_APP,
            vec![sym, sorts, KastTerm::apply(NIL_PATTERNS, Vec::new())],
        );
        EncStep::Done(match assoc_label {
            Some(label) => KastTerm::apply(label, vec![app]),
            None => app,
        })
    }
}

fn start_encode_junction<'a>(
    is_and: bool,
    sort: &Sort,
    args: &'a [Pattern],
    stack: &mut Vec<EncFrame<'a>>,
) -> EncStep<'a> {
    let sort_kast = sort_to_kast(sort);
    if let Some(first) = args.first() {
        let kind = if is_and {
            EncPatListKind::And(sort_kast)
        } else {
            EncPatListKind::Or(sort_kast)
        };
        stack.push(EncFrame::PatList {
            kind,
            children: args,
            built: Vec::with_capacity(args.len()),
        });
        EncStep::Descend(first)
    } else {
        let label = if is_and { LABEL_AND } else { LABEL_OR };
        EncStep::Done(KastTerm::apply(
            label,
            vec![sort_kast, KastTerm::apply(NIL_PATTERNS, Vec::new())],
        ))
    }
}

fn start_encode_connective<'a>(
    pattern: &'a Pattern,
    stack: &mut Vec<EncFrame<'a>>,
) -> Result<EncStep<'a>, KastBridgeError> {
    let (frame, first_child): (EncFrame<'a>, &'a Pattern) = match pattern {
        Pattern::Not { sort, arg } => (
            EncFrame::Unary { label: LABEL_NOT, prefix: vec![sort_to_kast(sort)] },
            arg,
        ),
        Pattern::Next { sort, arg } => (
            EncFrame::Unary { label: LABEL_NEXT, prefix: vec![sort_to_kast(sort)] },
            arg,
        ),
        Pattern::Exists { sort, variable, body } | Pattern::Forall { sort, variable, body } => {
            let label = if matches!(pattern, Pattern::Exists { .. }) { LABEL_EXISTS } else { LABEL_FORALL };
            let var = checked_elem_var_to_kast(variable)?;
            (EncFrame::Unary { label, prefix: vec![sort_to_kast(sort), var] }, body)
        }
        Pattern::Mu { variable, body } | Pattern::Nu { variable, body } => {
            let label = if matches!(pattern, Pattern::Mu { .. }) { LABEL_MU } else { LABEL_NU };
            let var = checked_set_var_to_kast(variable)?;
            (EncFrame::Unary { label, prefix: vec![var] }, body)
        }
        Pattern::Ceil { operand_sort, result_sort, arg }
        | Pattern::Floor { operand_sort, result_sort, arg } => {
            let label = if matches!(pattern, Pattern::Ceil { .. }) { LABEL_CEIL } else { LABEL_FLOOR };
            (
                EncFrame::Unary {
                    label,
                    prefix: vec![sort_to_kast(operand_sort), sort_to_kast(result_sort)],
                },
                arg,
            )
        }
        Pattern::Implies { sort, left, right }
        | Pattern::Iff { sort, left, right }
        | Pattern::Rewrites { sort, left, right } => {
            let label = match pattern {
                Pattern::Implies { .. } => LABEL_IMPLIES,
                Pattern::Iff { .. } => LABEL_IFF,
                _ => LABEL_REWRITES,
            };
            (EncFrame::Binary { label, prefix: vec![sort_to_kast(sort)], second: Some(right) }, left)
        }
        Pattern::Equals { operand_sort, result_sort, left, right }
        | Pattern::In { operand_sort, result_sort, left, right } => {
            let label = if matches!(pattern, Pattern::Equals { .. }) { LABEL_EQUALS } else { LABEL_IN };
            (
                EncFrame::Binary {
                    label,
                    prefix: vec![sort_to_kast(operand_sort), sort_to_kast(result_sort)],
                    second: Some(right),
                },
                left,
            )
        }
        _ => {
            return Err(KastBridgeError::UnrepresentableKore(
                "unexpected pattern variant in connective bridge".to_owned(),
            ));
        }
    };
    stack.push(frame);
    Ok(EncStep::Descend(first_child))
}

enum DecUnaryKind {
    Not(Sort),
    Next(Sort),
    Exists(Sort, Variable),
    Forall(Sort, Variable),
    Mu(Variable),
    Nu(Variable),
    Ceil(Sort, Sort),
    Floor(Sort, Sort),
}

enum DecBinaryKind {
    Implies(Sort),
    Iff(Sort),
    Rewrites(Sort),
    Equals(Sort, Sort),
    In(Sort, Sort),
}

enum DecPatListKind {
    And(Sort),
    Or(Sort),
    App(Identifier, Box<[Sort]>),
    LeftAssoc(Identifier, Box<[Sort]>),
    RightAssoc(Identifier, Box<[Sort]>),
}

enum DecFrame<'a> {
    Unary(DecUnaryKind),
    Binary {
        kind: DecBinaryKind,
        left: Option<Pattern>,
        right_term: &'a KastTerm,
    },
    PatList {
        kind: DecPatListKind,
        items: Vec<&'a KastTerm>,
        built: Vec<Pattern>,
    },
}

enum DecStep<'a> {
    Done(Pattern),
    Descend(&'a KastTerm),
}

/// Converts a `KorePattern` [`KastTerm`] iteratively back into a KORE [`Pattern`].
///
/// # Errors
/// Returns [`KastBridgeError::InvalidKast`] if the term has an unknown label, wrong arity, or
/// invalid token encoding.
pub fn kast_to_pattern(term: &KastTerm) -> Result<Pattern, KastBridgeError> {
    let mut stack: Vec<DecFrame<'_>> = Vec::new();
    let mut cur = term;

    loop {
        let mut finished = match start_decode_pattern(cur, &mut stack)? {
            DecStep::Done(pat) => pat,
            DecStep::Descend(child) => {
                cur = child;
                continue;
            }
        };

        loop {
            let Some(top) = stack.last_mut() else {
                return Ok(finished);
            };
            match top {
                DecFrame::Unary(_) => {
                    let Some(DecFrame::Unary(kind)) = stack.pop() else {
                        unreachable!();
                    };
                    finished = finish_dec_unary(kind, finished);
                }
                DecFrame::Binary {
                    left, right_term, ..
                } => {
                    if left.is_none() {
                        *left = Some(finished);
                        cur = *right_term;
                        break;
                    }
                    let Some(DecFrame::Binary { kind, left: Some(lhs), .. }) = stack.pop() else {
                        return Err(KastBridgeError::InvalidKast(
                            "internal binary decode frame mismatch".to_owned(),
                        ));
                    };
                    finished = finish_dec_binary(kind, lhs, finished);
                }
                DecFrame::PatList { items, built, .. } => {
                    built.push(finished);
                    if let Some(&next_term) = items.get(built.len()) {
                        cur = next_term;
                        break;
                    }
                    let Some(DecFrame::PatList { kind, built, .. }) = stack.pop() else {
                        unreachable!();
                    };
                    let args = built.into_boxed_slice();
                    finished = match kind {
                        DecPatListKind::And(sort) => Pattern::And { sort, args },
                        DecPatListKind::Or(sort) => Pattern::Or { sort, args },
                        DecPatListKind::App(symbol, sort_args) => Pattern::Application {
                            symbol,
                            sort_args,
                            args,
                        },
                        DecPatListKind::LeftAssoc(symbol, sort_args) => Pattern::LeftAssoc {
                            symbol,
                            sort_args,
                            args,
                        },
                        DecPatListKind::RightAssoc(symbol, sort_args) => Pattern::RightAssoc {
                            symbol,
                            sort_args,
                            args,
                        },
                    };
                }
            }
        }
    }
}

fn finish_dec_unary(kind: DecUnaryKind, child: Pattern) -> Pattern {
    match kind {
        DecUnaryKind::Not(sort) => Pattern::Not {
            sort,
            arg: Box::new(child),
        },
        DecUnaryKind::Next(sort) => Pattern::Next {
            sort,
            arg: Box::new(child),
        },
        DecUnaryKind::Exists(sort, var) => Pattern::Exists {
            sort,
            variable: Box::new(var),
            body: Box::new(child),
        },
        DecUnaryKind::Forall(sort, var) => Pattern::Forall {
            sort,
            variable: Box::new(var),
            body: Box::new(child),
        },
        DecUnaryKind::Mu(var) => Pattern::Mu {
            variable: Box::new(var),
            body: Box::new(child),
        },
        DecUnaryKind::Nu(var) => Pattern::Nu {
            variable: Box::new(var),
            body: Box::new(child),
        },
        DecUnaryKind::Ceil(op_sort, res_sort) => Pattern::Ceil {
            operand_sort: Box::new(op_sort),
            result_sort: res_sort,
            arg: Box::new(child),
        },
        DecUnaryKind::Floor(op_sort, res_sort) => Pattern::Floor {
            operand_sort: Box::new(op_sort),
            result_sort: res_sort,
            arg: Box::new(child),
        },
    }
}

fn finish_dec_binary(kind: DecBinaryKind, left: Pattern, right: Pattern) -> Pattern {
    match kind {
        DecBinaryKind::Implies(sort) => Pattern::Implies {
            sort,
            left: Box::new(left),
            right: Box::new(right),
        },
        DecBinaryKind::Iff(sort) => Pattern::Iff {
            sort,
            left: Box::new(left),
            right: Box::new(right),
        },
        DecBinaryKind::Rewrites(sort) => Pattern::Rewrites {
            sort,
            left: Box::new(left),
            right: Box::new(right),
        },
        DecBinaryKind::Equals(op_sort, res_sort) => Pattern::Equals {
            operand_sort: Box::new(op_sort),
            result_sort: res_sort,
            left: Box::new(left),
            right: Box::new(right),
        },
        DecBinaryKind::In(op_sort, res_sort) => Pattern::In {
            operand_sort: Box::new(op_sort),
            result_sort: res_sort,
            left: Box::new(left),
            right: Box::new(right),
        },
    }
}

fn start_decode_pattern<'a>(
    term: &'a KastTerm,
    stack: &mut Vec<DecFrame<'a>>,
) -> Result<DecStep<'a>, KastBridgeError> {
    match term {
        KastTerm::Token { value, sort } if sort == TOKEN_SORT_STRING => {
            let decoded = unquote_lenient_code_points(value)
                .map_err(|err| KastBridgeError::InvalidKast(err.to_string()))?;
            Ok(DecStep::Done(Pattern::StringLiteral(decoded)))
        }
        KastTerm::Token { sort, .. } => Err(KastBridgeError::InvalidKast(format!(
            "unexpected token sort `{sort}` at KorePattern position"
        ))),
        KastTerm::Apply { label, args } => start_decode_apply(label, args, stack),
    }
}

fn start_decode_apply<'a>(
    label: &str,
    args: &'a [KastTerm],
    stack: &mut Vec<DecFrame<'a>>,
) -> Result<DecStep<'a>, KastBridgeError> {
    match label {
        LABEL_ELEM_VAR => {
            let var = kast_elem_var_parts(args)?;
            Ok(DecStep::Done(Pattern::ElementVariable {
                name: var.name,
                sort: var.sort,
            }))
        }
        LABEL_SET_VAR => {
            let var = kast_set_var_parts(args)?;
            Ok(DecStep::Done(Pattern::SetVariable {
                name: var.name,
                sort: var.sort,
            }))
        }
        LABEL_APP => start_decode_app(args, None, stack),
        LABEL_DV => {
            let [sort_term, lit_term] = expect_arity::<2>(label, args)?;
            let sort = kast_to_sort(sort_term)?;
            let quoted = expect_token(lit_term, TOKEN_SORT_STRING)?;
            let value = unquote_lenient_code_points(quoted)
                .map_err(|err| KastBridgeError::InvalidKast(err.to_string()))?;
            Ok(DecStep::Done(Pattern::DomainValue { sort, value }))
        }
        LABEL_TOP => {
            let [sort_term] = expect_arity::<1>(label, args)?;
            Ok(DecStep::Done(Pattern::Top {
                sort: kast_to_sort(sort_term)?,
            }))
        }
        LABEL_BOTTOM => {
            let [sort_term] = expect_arity::<1>(label, args)?;
            Ok(DecStep::Done(Pattern::Bottom {
                sort: kast_to_sort(sort_term)?,
            }))
        }
        LABEL_NOT => {
            let [sort_term, arg_term] = expect_arity::<2>(label, args)?;
            stack.push(DecFrame::Unary(DecUnaryKind::Not(kast_to_sort(sort_term)?)));
            Ok(DecStep::Descend(arg_term))
        }
        LABEL_AND | LABEL_OR => start_decode_junction(label, args, stack),
        LABEL_IMPLIES | LABEL_IFF | LABEL_REWRITES => {
            let [sort_term, left_term, right_term] = expect_arity::<3>(label, args)?;
            let sort = kast_to_sort(sort_term)?;
            let kind = match label {
                LABEL_IMPLIES => DecBinaryKind::Implies(sort),
                LABEL_IFF => DecBinaryKind::Iff(sort),
                _ => DecBinaryKind::Rewrites(sort),
            };
            stack.push(DecFrame::Binary {
                kind,
                left: None,
                right_term,
            });
            Ok(DecStep::Descend(left_term))
        }
        _ => start_decode_apply_ext(label, args, stack),
    }
}

fn start_decode_app<'a>(
    app_args: &'a [KastTerm],
    assoc: Option<bool>,
    stack: &mut Vec<DecFrame<'a>>,
) -> Result<DecStep<'a>, KastBridgeError> {
    let [sym_term, sorts_term, pats_term] = expect_arity::<3>(LABEL_APP, app_args)?;
    let symbol = kast_to_symbol_id(sym_term)?;
    let sort_args = kast_list_to_sorts(sorts_term)?;
    let items = read_cons_list(pats_term, LABEL_PATTERNS, NIL_PATTERNS)?;
    if let Some(&first) = items.first() {
        let cap = items.len();
        let kind = match assoc {
            None => DecPatListKind::App(symbol, sort_args),
            Some(true) => DecPatListKind::LeftAssoc(symbol, sort_args),
            Some(false) => DecPatListKind::RightAssoc(symbol, sort_args),
        };
        stack.push(DecFrame::PatList {
            kind,
            items,
            built: Vec::with_capacity(cap),
        });
        Ok(DecStep::Descend(first))
    } else {
        Ok(DecStep::Done(match assoc {
            None => Pattern::Application {
                symbol,
                sort_args,
                args: Box::new([]),
            },
            Some(true) => Pattern::LeftAssoc {
                symbol,
                sort_args,
                args: Box::new([]),
            },
            Some(false) => Pattern::RightAssoc {
                symbol,
                sort_args,
                args: Box::new([]),
            },
        }))
    }
}

fn start_decode_junction<'a>(
    label: &str,
    args: &'a [KastTerm],
    stack: &mut Vec<DecFrame<'a>>,
) -> Result<DecStep<'a>, KastBridgeError> {
    let [sort_term, list_term] = expect_arity::<2>(label, args)?;
    let sort = kast_to_sort(sort_term)?;
    let items = read_cons_list(list_term, LABEL_PATTERNS, NIL_PATTERNS)?;
    if let Some(&first) = items.first() {
        let cap = items.len();
        let kind = if label == LABEL_AND {
            DecPatListKind::And(sort)
        } else {
            DecPatListKind::Or(sort)
        };
        stack.push(DecFrame::PatList {
            kind,
            items,
            built: Vec::with_capacity(cap),
        });
        Ok(DecStep::Descend(first))
    } else if label == LABEL_AND {
        Ok(DecStep::Done(Pattern::And {
            sort,
            args: Box::new([]),
        }))
    } else {
        Ok(DecStep::Done(Pattern::Or {
            sort,
            args: Box::new([]),
        }))
    }
}

fn start_decode_apply_ext<'a>(
    label: &str,
    args: &'a [KastTerm],
    stack: &mut Vec<DecFrame<'a>>,
) -> Result<DecStep<'a>, KastBridgeError> {
    match label {
        LABEL_EXISTS | LABEL_FORALL => {
            let [sort_term, var_term, body_term] = expect_arity::<3>(label, args)?;
            let sort = kast_to_sort(sort_term)?;
            let variable = kast_to_elem_var(var_term)?;
            let kind = if label == LABEL_EXISTS {
                DecUnaryKind::Exists(sort, variable)
            } else {
                DecUnaryKind::Forall(sort, variable)
            };
            stack.push(DecFrame::Unary(kind));
            Ok(DecStep::Descend(body_term))
        }
        LABEL_MU | LABEL_NU => {
            let [var_term, body_term] = expect_arity::<2>(label, args)?;
            let variable = kast_to_set_var(var_term)?;
            let kind = if label == LABEL_MU {
                DecUnaryKind::Mu(variable)
            } else {
                DecUnaryKind::Nu(variable)
            };
            stack.push(DecFrame::Unary(kind));
            Ok(DecStep::Descend(body_term))
        }
        LABEL_CEIL | LABEL_FLOOR => {
            let [op_sort, res_sort, arg_term] = expect_arity::<3>(label, args)?;
            let operand_sort = kast_to_sort(op_sort)?;
            let result_sort = kast_to_sort(res_sort)?;
            let kind = if label == LABEL_CEIL {
                DecUnaryKind::Ceil(operand_sort, result_sort)
            } else {
                DecUnaryKind::Floor(operand_sort, result_sort)
            };
            stack.push(DecFrame::Unary(kind));
            Ok(DecStep::Descend(arg_term))
        }
        LABEL_EQUALS | LABEL_IN => {
            let [op_sort, res_sort, left_term, right_term] = expect_arity::<4>(label, args)?;
            let operand_sort = kast_to_sort(op_sort)?;
            let result_sort = kast_to_sort(res_sort)?;
            let kind = if label == LABEL_EQUALS {
                DecBinaryKind::Equals(operand_sort, result_sort)
            } else {
                DecBinaryKind::In(operand_sort, result_sort)
            };
            stack.push(DecFrame::Binary {
                kind,
                left: None,
                right_term,
            });
            Ok(DecStep::Descend(left_term))
        }
        LABEL_NEXT => {
            let [sort_term, arg_term] = expect_arity::<2>(label, args)?;
            stack.push(DecFrame::Unary(DecUnaryKind::Next(kast_to_sort(sort_term)?)));
            Ok(DecStep::Descend(arg_term))
        }
        LABEL_LEFT_ASSOC | LABEL_RIGHT_ASSOC => {
            let [app_term] = expect_arity::<1>(label, args)?;
            let app_args = expect_apply::<3>(app_term, LABEL_APP)?;
            start_decode_app(app_args, Some(label == LABEL_LEFT_ASSOC), stack)
        }
        other => Err(KastBridgeError::InvalidKast(format!(
            "unknown KorePattern KAST label `{other}`"
        ))),
    }
}

fn module_to_kast(module: &Module) -> Result<KastTerm, KastBridgeError> {
    let mut sentences = Vec::with_capacity(module.sentences.len());
    for sentence in &module.sentences {
        sentences.push(sentence_to_kast(sentence)?);
    }
    let sentences_list = build_cons_list(LABEL_SENTENCES, NIL_SENTENCES, sentences);
    let attrs = attributes_to_kast(&module.attributes)?;
    Ok(KastTerm::apply(
        LABEL_MODULE,
        vec![
            KastTerm::token(module.name.as_str(), TOKEN_SORT_ID),
            sentences_list,
            attrs,
        ],
    ))
}

fn kast_to_module(term: &KastTerm) -> Result<Module, KastBridgeError> {
    let [name_term, sentences_term, attrs_term] = expect_apply::<3>(term, LABEL_MODULE)?;
    let name = Identifier::new(expect_token(name_term, TOKEN_SORT_ID)?);
    let sentence_terms = read_cons_list(sentences_term, LABEL_SENTENCES, NIL_SENTENCES)?;
    let mut sentences = Vec::with_capacity(sentence_terms.len());
    for sentence_term in sentence_terms {
        sentences.push(kast_to_sentence(sentence_term)?);
    }
    let attributes = kast_to_attributes(attrs_term)?;
    Ok(Module {
        name,
        sentences,
        attributes,
    })
}

fn sentence_to_kast(sentence: &Sentence) -> Result<KastTerm, KastBridgeError> {
    match sentence {
        Sentence::Import { module, attributes } => Ok(KastTerm::apply(
            LABEL_IMPORT,
            vec![
                KastTerm::token(module.as_str(), TOKEN_SORT_ID),
                attributes_to_kast(attributes)?,
            ],
        )),
        Sentence::SortDecl { name, sort_vars, attributes }
        | Sentence::HookedSortDecl { name, sort_vars, attributes } => {
            let label = if matches!(sentence, Sentence::HookedSortDecl { .. }) {
                LABEL_HOOKED_SORT_DECL
            } else {
                LABEL_SORT_DECL
            };
            Ok(KastTerm::apply(
                label,
                vec![
                    KastTerm::token(name.as_str(), TOKEN_SORT_ID),
                    sort_vars_to_kast(sort_vars),
                    attributes_to_kast(attributes)?,
                ],
            ))
        }
        Sentence::SymbolDecl { symbol, sort_vars, arg_sorts, result_sort, attributes }
        | Sentence::HookedSymbolDecl { symbol, sort_vars, arg_sorts, result_sort, attributes } => {
            let label = if matches!(sentence, Sentence::HookedSymbolDecl { .. }) {
                LABEL_HOOKED_SYMBOL_DECL
            } else {
                LABEL_SYMBOL_DECL
            };
            Ok(KastTerm::apply(
                label,
                vec![
                    head_to_kast(symbol, sort_vars),
                    sorts_to_kast_list(arg_sorts),
                    sort_to_kast(result_sort),
                    attributes_to_kast(attributes)?,
                ],
            ))
        }
        Sentence::AliasDecl {
            alias,
            sort_vars,
            arg_sorts,
            result_sort,
            left,
            right,
            attributes,
        } => {
            let Pattern::Application {
                symbol: left_sym,
                sort_args: left_sorts,
                args: left_args,
            } = left.as_ref()
            else {
                return Err(KastBridgeError::UnrepresentableKore(
                    "alias left-hand side must be an application pattern".to_owned(),
                ));
            };
            Ok(KastTerm::apply(
                LABEL_ALIAS_DECL,
                vec![
                    head_to_kast(alias, sort_vars),
                    sorts_to_kast_list(arg_sorts),
                    sort_to_kast(result_sort),
                    app_to_kast(left_sym, left_sorts, left_args)?,
                    pattern_to_kast(right)?,
                    attributes_to_kast(attributes)?,
                ],
            ))
        }
        Sentence::Axiom { sort_vars, pattern, attributes }
        | Sentence::Claim { sort_vars, pattern, attributes } => {
            let label = if matches!(sentence, Sentence::Claim { .. }) {
                LABEL_CLAIM
            } else {
                LABEL_AXIOM
            };
            Ok(KastTerm::apply(
                label,
                vec![
                    sort_vars_to_kast(sort_vars),
                    pattern_to_kast(pattern)?,
                    attributes_to_kast(attributes)?,
                ],
            ))
        }
    }
}

fn kast_to_sentence(term: &KastTerm) -> Result<Sentence, KastBridgeError> {
    let KastTerm::Apply { label, args } = term else {
        return Err(KastBridgeError::InvalidKast(
            "expected KoreSentence application".to_owned(),
        ));
    };
    match label.as_str() {
        LABEL_IMPORT => {
            let [mod_term, attrs_term] = expect_arity::<2>(label, args)?;
            Ok(Sentence::Import {
                module: Identifier::new(expect_token(mod_term, TOKEN_SORT_ID)?),
                attributes: kast_to_attributes(attrs_term)?,
            })
        }
        LABEL_SORT_DECL => {
            let [name_term, vars_term, attrs_term] = expect_arity::<3>(label, args)?;
            Ok(Sentence::SortDecl {
                name: Identifier::new(expect_token(name_term, TOKEN_SORT_ID)?),
                sort_vars: kast_to_sort_vars(vars_term)?,
                attributes: kast_to_attributes(attrs_term)?,
            })
        }
        LABEL_HOOKED_SORT_DECL => {
            let [name_term, vars_term, attrs_term] = expect_arity::<3>(label, args)?;
            Ok(Sentence::HookedSortDecl {
                name: Identifier::new(expect_token(name_term, TOKEN_SORT_ID)?),
                sort_vars: kast_to_sort_vars(vars_term)?,
                attributes: kast_to_attributes(attrs_term)?,
            })
        }
        LABEL_SYMBOL_DECL => {
            let [head_term, arg_sorts_term, res_term, attrs_term] = expect_arity::<4>(label, args)?;
            let (symbol, sort_vars) = kast_to_head(head_term)?;
            Ok(Sentence::SymbolDecl {
                symbol,
                sort_vars,
                arg_sorts: kast_list_to_sorts(arg_sorts_term)?,
                result_sort: kast_to_sort(res_term)?,
                attributes: kast_to_attributes(attrs_term)?,
            })
        }
        LABEL_HOOKED_SYMBOL_DECL => {
            let [head_term, arg_sorts_term, res_term, attrs_term] = expect_arity::<4>(label, args)?;
            let (symbol, sort_vars) = kast_to_head(head_term)?;
            Ok(Sentence::HookedSymbolDecl {
                symbol,
                sort_vars,
                arg_sorts: kast_list_to_sorts(arg_sorts_term)?,
                result_sort: kast_to_sort(res_term)?,
                attributes: kast_to_attributes(attrs_term)?,
            })
        }
        LABEL_ALIAS_DECL => {
            let [head_term, arg_sorts_term, res_term, left_term, right_term, attrs_term] =
                expect_arity::<6>(label, args)?;
            let (alias, sort_vars) = kast_to_head(head_term)?;
            let left_app = expect_apply::<3>(left_term, LABEL_APP)?;
            let (left_sym, left_sorts, left_args) = kast_app_parts(left_app)?;
            Ok(Sentence::AliasDecl {
                alias,
                sort_vars,
                arg_sorts: kast_list_to_sorts(arg_sorts_term)?,
                result_sort: kast_to_sort(res_term)?,
                left: Box::new(Pattern::Application {
                    symbol: left_sym,
                    sort_args: left_sorts,
                    args: left_args,
                }),
                right: Box::new(kast_to_pattern(right_term)?),
                attributes: kast_to_attributes(attrs_term)?,
            })
        }
        LABEL_AXIOM => {
            let [vars_term, pat_term, attrs_term] = expect_arity::<3>(label, args)?;
            Ok(Sentence::Axiom {
                sort_vars: kast_to_sort_vars(vars_term)?,
                pattern: Box::new(kast_to_pattern(pat_term)?),
                attributes: kast_to_attributes(attrs_term)?,
            })
        }
        LABEL_CLAIM => {
            let [vars_term, pat_term, attrs_term] = expect_arity::<3>(label, args)?;
            Ok(Sentence::Claim {
                sort_vars: kast_to_sort_vars(vars_term)?,
                pattern: Box::new(kast_to_pattern(pat_term)?),
                attributes: kast_to_attributes(attrs_term)?,
            })
        }
        other => Err(KastBridgeError::InvalidKast(format!(
            "unknown KoreSentence KAST label `{other}`"
        ))),
    }
}

fn attributes_to_kast(attributes: &Attributes) -> Result<KastTerm, KastBridgeError> {
    let mut apps = Vec::with_capacity(attributes.0.len());
    for attr in &attributes.0 {
        let Pattern::Application {
            symbol,
            sort_args,
            args,
        } = attr
        else {
            return Err(KastBridgeError::UnrepresentableKore(
                "kore-syntax.k attributes must be application patterns".to_owned(),
            ));
        };
        apps.push(app_to_kast(symbol, sort_args, args)?);
    }
    let list = build_cons_list(LABEL_APP_LIST, NIL_APP_LIST, apps);
    Ok(KastTerm::apply(LABEL_ATTRS, vec![list]))
}

fn kast_to_attributes(term: &KastTerm) -> Result<Attributes, KastBridgeError> {
    let [list_term] = expect_apply::<1>(term, LABEL_ATTRS)?;
    let app_terms = read_cons_list(list_term, LABEL_APP_LIST, NIL_APP_LIST)?;
    let mut attrs = Vec::with_capacity(app_terms.len());
    for app_term in app_terms {
        let app_args = expect_apply::<3>(app_term, LABEL_APP)?;
        let (symbol, sort_args, args) = kast_app_parts(app_args)?;
        attrs.push(Pattern::Application {
            symbol,
            sort_args,
            args,
        });
    }
    Ok(Attributes(attrs))
}

fn symbol_id_to_kast(symbol: &Identifier) -> KastTerm {
    let sort = if symbol.as_str().starts_with('\\') {
        TOKEN_SORT_SLASH_ID
    } else {
        TOKEN_SORT_ID
    };
    KastTerm::token(symbol.as_str(), sort)
}

fn kast_to_symbol_id(term: &KastTerm) -> Result<Identifier, KastBridgeError> {
    match term {
        KastTerm::Token { value, sort } if sort == TOKEN_SORT_ID => {
            if value.is_empty() || value.starts_with('\\') || value.starts_with('@') {
                return Err(KastBridgeError::InvalidKast(format!(
                    "invalid KoreId token `{value}`"
                )));
            }
            Ok(Identifier::new(value.as_str()))
        }
        KastTerm::Token { value, sort } if sort == TOKEN_SORT_SLASH_ID => {
            if !value.starts_with('\\') || value.len() < 2 {
                return Err(KastBridgeError::InvalidKast(format!(
                    "KoreSlashId token `{value}` must begin with `\\`"
                )));
            }
            Ok(Identifier::new(value.as_str()))
        }
        _ => Err(KastBridgeError::InvalidKast(
            "expected KoreId or KoreSlashId token".to_owned(),
        )),
    }
}

fn head_to_kast(symbol: &Identifier, sort_vars: &[Identifier]) -> KastTerm {
    KastTerm::apply(
        LABEL_HEAD,
        vec![symbol_id_to_kast(symbol), sort_vars_to_kast(sort_vars)],
    )
}

fn kast_to_head(term: &KastTerm) -> Result<(Identifier, Box<[Identifier]>), KastBridgeError> {
    let [sym_term, vars_term] = expect_apply::<2>(term, LABEL_HEAD)?;
    let sym = kast_to_symbol_id(sym_term)?;
    let vars = kast_to_sort_vars(vars_term)?;
    Ok((sym, vars))
}

fn elem_var_to_kast(name: &Identifier, sort: &Sort) -> KastTerm {
    KastTerm::apply(
        LABEL_ELEM_VAR,
        vec![
            KastTerm::token(name.as_str(), TOKEN_SORT_ID),
            sort_to_kast(sort),
        ],
    )
}

fn set_var_to_kast(name: &Identifier, sort: &Sort) -> KastTerm {
    KastTerm::apply(
        LABEL_SET_VAR,
        vec![
            KastTerm::token(name.as_str(), TOKEN_SORT_SET_VAR_ID),
            sort_to_kast(sort),
        ],
    )
}

fn checked_elem_var_to_kast(var: &Variable) -> Result<KastTerm, KastBridgeError> {
    if var.kind != VariableKind::Element {
        return Err(KastBridgeError::UnrepresentableKore(format!(
            "quantifier variable `{}` must be an element variable",
            var.name
        )));
    }
    Ok(elem_var_to_kast(&var.name, &var.sort))
}

fn checked_set_var_to_kast(var: &Variable) -> Result<KastTerm, KastBridgeError> {
    if var.kind != VariableKind::Set {
        return Err(KastBridgeError::UnrepresentableKore(format!(
            "fixpoint variable `{}` must be a set variable",
            var.name
        )));
    }
    Ok(set_var_to_kast(&var.name, &var.sort))
}

fn kast_to_elem_var(term: &KastTerm) -> Result<Variable, KastBridgeError> {
    let args = expect_apply::<2>(term, LABEL_ELEM_VAR)?;
    kast_elem_var_parts(args)
}

fn kast_elem_var_parts(args: &[KastTerm]) -> Result<Variable, KastBridgeError> {
    let [name_term, sort_term] = expect_arity::<2>(LABEL_ELEM_VAR, args)?;
    let name_str = expect_token(name_term, TOKEN_SORT_ID)?;
    if name_str.is_empty() || name_str.starts_with('@') || name_str.starts_with('\\') {
        return Err(KastBridgeError::InvalidKast(format!(
            "invalid KoreId token `{name_str}` in KoreElemVar"
        )));
    }
    let name = Identifier::new(name_str);
    let sort = kast_to_sort(sort_term)?;
    Ok(Variable::element(name, sort))
}

fn kast_to_set_var(term: &KastTerm) -> Result<Variable, KastBridgeError> {
    let args = expect_apply::<2>(term, LABEL_SET_VAR)?;
    kast_set_var_parts(args)
}

fn kast_set_var_parts(args: &[KastTerm]) -> Result<Variable, KastBridgeError> {
    let [name_term, sort_term] = expect_arity::<2>(LABEL_SET_VAR, args)?;
    let name_str = expect_token(name_term, TOKEN_SORT_SET_VAR_ID)?;
    if !name_str.starts_with('@') || name_str.len() < 2 {
        return Err(KastBridgeError::InvalidKast(format!(
            "KoreSetVarId token `{name_str}` must begin with `@`"
        )));
    }
    let name = Identifier::new(name_str);
    let sort = kast_to_sort(sort_term)?;
    Ok(Variable::set(name, sort))
}

fn app_to_kast(
    symbol: &Identifier,
    sort_args: &[Sort],
    args: &[Pattern],
) -> Result<KastTerm, KastBridgeError> {
    Ok(KastTerm::apply(
        LABEL_APP,
        vec![
            symbol_id_to_kast(symbol),
            sorts_to_kast_list(sort_args),
            patterns_to_kast_list(args)?,
        ],
    ))
}

type KastAppParts = (Identifier, Box<[Sort]>, Box<[Pattern]>);

fn kast_app_parts(args: &[KastTerm]) -> Result<KastAppParts, KastBridgeError> {
    let [sym_term, sorts_term, pats_term] = expect_arity::<3>(LABEL_APP, args)?;
    let symbol = kast_to_symbol_id(sym_term)?;
    let sort_args = kast_list_to_sorts(sorts_term)?;
    let pat_args = kast_list_to_patterns(pats_term)?;
    Ok((symbol, sort_args, pat_args))
}

fn sort_vars_to_kast(vars: &[Identifier]) -> KastTerm {
    let items = vars
        .iter()
        .map(|id| KastTerm::token(id.as_str(), TOKEN_SORT_ID))
        .collect();
    build_cons_list(LABEL_SORT_VARS, NIL_SORT_VARS, items)
}

fn kast_to_sort_vars(term: &KastTerm) -> Result<Box<[Identifier]>, KastBridgeError> {
    let items = read_cons_list(term, LABEL_SORT_VARS, NIL_SORT_VARS)?;
    let mut vars = Vec::with_capacity(items.len());
    for item in items {
        vars.push(Identifier::new(expect_token(item, TOKEN_SORT_ID)?));
    }
    Ok(vars.into_boxed_slice())
}

fn sorts_to_kast_list(sorts: &[Sort]) -> KastTerm {
    let items = sorts.iter().map(sort_to_kast).collect();
    build_cons_list(LABEL_SORTS, NIL_SORTS, items)
}

fn kast_list_to_sorts(term: &KastTerm) -> Result<Box<[Sort]>, KastBridgeError> {
    let items = read_cons_list(term, LABEL_SORTS, NIL_SORTS)?;
    let mut sorts = Vec::with_capacity(items.len());
    for item in items {
        sorts.push(kast_to_sort(item)?);
    }
    Ok(sorts.into_boxed_slice())
}

fn patterns_to_kast_list(patterns: &[Pattern]) -> Result<KastTerm, KastBridgeError> {
    let mut items = Vec::with_capacity(patterns.len());
    for pat in patterns {
        items.push(pattern_to_kast(pat)?);
    }
    Ok(build_cons_list(LABEL_PATTERNS, NIL_PATTERNS, items))
}

fn kast_list_to_patterns(term: &KastTerm) -> Result<Box<[Pattern]>, KastBridgeError> {
    let items = read_cons_list(term, LABEL_PATTERNS, NIL_PATTERNS)?;
    let mut pats = Vec::with_capacity(items.len());
    for item in items {
        pats.push(kast_to_pattern(item)?);
    }
    Ok(pats.into_boxed_slice())
}

fn build_cons_list(cons_label: &str, nil_label: &str, items: Vec<KastTerm>) -> KastTerm {
    let mut acc = KastTerm::apply(nil_label, Vec::new());
    for item in items.into_iter().rev() {
        acc = KastTerm::apply(cons_label, vec![item, acc]);
    }
    acc
}

fn read_cons_list<'a>(
    mut cur: &'a KastTerm,
    cons_label: &str,
    nil_label: &str,
) -> Result<Vec<&'a KastTerm>, KastBridgeError> {
    let mut items = Vec::new();
    loop {
        match cur {
            KastTerm::Apply { label, args } if label == nil_label && args.is_empty() => {
                return Ok(items);
            }
            KastTerm::Apply { label, args } if label == cons_label && args.len() == 2 => {
                items.push(&args[0]);
                cur = &args[1];
            }
            _ => {
                return Err(KastBridgeError::InvalidKast(format!(
                    "expected `{cons_label}` cons or `{nil_label}` terminator"
                )));
            }
        }
    }
}

fn expect_apply<'a, const N: usize>(
    term: &'a KastTerm,
    expected_label: &str,
) -> Result<&'a [KastTerm; N], KastBridgeError> {
    let KastTerm::Apply { label, args } = term else {
        return Err(KastBridgeError::InvalidKast(format!(
            "expected application `{expected_label}`, found token"
        )));
    };
    if label != expected_label {
        return Err(KastBridgeError::InvalidKast(format!(
            "expected label `{expected_label}`, found `{label}`"
        )));
    }
    expect_arity::<N>(label, args)
}

fn expect_arity<'a, const N: usize>(
    label: &str,
    args: &'a [KastTerm],
) -> Result<&'a [KastTerm; N], KastBridgeError> {
    args.try_into().map_err(|_| {
        KastBridgeError::InvalidKast(format!(
            "label `{label}` expects {N} arguments, got {}",
            args.len()
        ))
    })
}

fn expect_token<'a>(term: &'a KastTerm, expected_sort: &str) -> Result<&'a str, KastBridgeError> {
    match term {
        KastTerm::Token { value, sort } if sort == expected_sort => Ok(value.as_str()),
        KastTerm::Token { sort, .. } => Err(KastBridgeError::InvalidKast(format!(
            "expected token of sort `{expected_sort}`, found `{sort}`"
        ))),
        KastTerm::Apply { label, .. } => Err(KastBridgeError::InvalidKast(format!(
            "expected token of sort `{expected_sort}`, found application `{label}`"
        ))),
    }
}

#[derive(Serialize)]
enum FlatKastRef<'a> {
    Apply { label: &'a str, arity: usize },
    Token { value: &'a str, sort: &'a str },
}

#[derive(Deserialize)]
enum FlatKastOwned {
    Apply { label: String, arity: usize },
    Token { value: String, sort: String },
}

impl Serialize for KastTerm {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut nodes = Vec::new();
        let mut work = vec![(self, false)];
        while let Some((node, visited)) = work.pop() {
            match node {
                Self::Token { value, sort } => nodes.push(FlatKastRef::Token { value, sort }),
                Self::Apply { label, args } if args.is_empty() => {
                    nodes.push(FlatKastRef::Apply { label, arity: 0 });
                }
                Self::Apply { label, args } => {
                    if visited {
                        nodes.push(FlatKastRef::Apply {
                            label,
                            arity: args.len(),
                        });
                    } else {
                        work.push((node, true));
                        for arg in args.iter().rev() {
                            work.push((arg, false));
                        }
                    }
                }
            }
        }
        nodes.serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for KastTerm {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let nodes = Vec::<FlatKastOwned>::deserialize(deserializer)?;
        let mut stack: Vec<Self> = Vec::new();
        for node in nodes {
            match node {
                FlatKastOwned::Token { value, sort } => stack.push(Self::Token { value, sort }),
                FlatKastOwned::Apply { label, arity } => {
                    if stack.len() < arity {
                        return Err(serde::de::Error::custom(
                            "malformed serialized KastTerm: stack underflow",
                        ));
                    }
                    let split = stack.len() - arity;
                    let args: Vec<Self> = stack.drain(split..).collect();
                    stack.push(Self::Apply { label, args });
                }
            }
        }
        if stack.len() != 1 {
            return Err(serde::de::Error::custom(
                "malformed serialized KastTerm: expected single root",
            ));
        }
        Ok(stack.pop().expect("checked stack len == 1"))
    }
}

#[cfg(test)]
mod single_pass_tests {
    use super::{KastBridgeError, KastTerm, parse_definition_to_kast, parse_pattern_to_kast};
    use crate::ast::KoreError;
    use crate::lexer::{Lexer, TokenKind};
    use crate::parser::{NON_CANONICAL_STRING_MESSAGE, parse_definition, parse_pattern};
    use crate::string::{quote_str, unquote_lenient_code_points};
    use crate::{definition_to_kast, pattern_to_kast};

    fn legacy_canonical_prepass(input: &str) -> Result<(), KastBridgeError> {
        if !input.contains('\\') {
            return Ok(());
        }
        let mut lexer = Lexer::new(input);
        while let Some(tok) = lexer.next_token()? {
            if tok.kind == TokenKind::String && tok.text.contains('\\') {
                let decoded = unquote_lenient_code_points(tok.text)?;
                if quote_str(&decoded) != tok.text {
                    return Err(KastBridgeError::RequiresFallbackParser(KoreError::Validation(
                        NON_CANONICAL_STRING_MESSAGE.to_owned(),
                    )));
                }
            }
        }
        Ok(())
    }

    fn legacy_pattern_to_kast(input: &str) -> Result<KastTerm, KastBridgeError> {
        legacy_canonical_prepass(input)?;
        pattern_to_kast(&parse_pattern(input)?)
    }

    fn legacy_definition_to_kast(input: &str) -> Result<KastTerm, KastBridgeError> {
        legacy_canonical_prepass(input)?;
        definition_to_kast(&parse_definition(input)?)
    }

    fn is_non_canonical(result: &Result<KastTerm, KastBridgeError>) -> bool {
        matches!(
            result,
            Err(KastBridgeError::RequiresFallbackParser(KoreError::Validation(msg)))
                if msg == NON_CANONICAL_STRING_MESSAGE
        )
    }

    #[test]
    fn single_pass_matches_legacy_two_pass_classification() {
        let canonical = quote_str("line\n\t\"quoted\" \\ caf\u{e9} \u{1f600}");
        let cases = [
            r#"\dv{SortString{}}("plain")"#.to_owned(),
            format!(r"\dv{{SortString{{}}}}({canonical})"),
            format!(r"f{{}}({canonical}, \dv{{SortInt{{}}}}({canonical}))"),
            r#"\dv{SortString{}}("\x41")"#.to_owned(),
            r#"\dv{SortString{}}("\u0041")"#.to_owned(),
            r#"f{}("ok", "\x41")"#.to_owned(),
            r#"\and{S{}}(\top{S{}}(), \dv{S{}}("\n"))"#.to_owned(),
            r#"\exists{S{}}(X:S{}, \equals{S{}, S{}}(X:S{}, \dv{S{}}("\x7f")))"#.to_owned(),
        ];
        for input in &cases {
            let new = parse_pattern_to_kast(input);
            let old = legacy_pattern_to_kast(input);
            match (&new, &old) {
                (Ok(a), Ok(b)) => assert_eq!(a, b, "{input}"),
                (Err(KastBridgeError::RequiresFallbackParser(_)), Err(KastBridgeError::RequiresFallbackParser(_))) => {
                    assert_eq!(is_non_canonical(&new), is_non_canonical(&old), "{input}");
                }
                _ => panic!("classification diverged for {input}: new {new:?}, old {old:?}"),
            }
        }
    }

    #[test]
    fn non_canonical_attribute_string_in_definition_requires_fallback() {
        let canonical_def = r#"[source{}("a\nb")] module M sort S{} [] endmodule []"#;
        assert_eq!(
            parse_definition_to_kast(canonical_def),
            legacy_definition_to_kast(canonical_def)
        );
        assert!(parse_definition_to_kast(canonical_def).is_ok());

        let non_canonical_def = r#"[source{}("\x61")] module M sort S{} [] endmodule []"#;
        assert!(is_non_canonical(&parse_definition_to_kast(non_canonical_def)));
        assert!(is_non_canonical(&legacy_definition_to_kast(non_canonical_def)));
    }

    #[test]
    fn errors_before_a_non_canonical_string_still_require_fallback() {
        let syntax_first = r#"[] module M syntax-error endmodule [] module N axiom{} \dv{S{}}("\x41") [] endmodule []"#;
        assert!(matches!(
            parse_definition_to_kast(syntax_first),
            Err(KastBridgeError::RequiresFallbackParser(KoreError::Syntax { .. }))
        ));
        let string_first = r#"[a{}("\x41")] module M syntax-error endmodule []"#;
        assert!(is_non_canonical(&parse_definition_to_kast(string_first)));
    }

    #[test]
    fn plain_parsers_keep_accepting_non_canonical_spellings() {
        let pat = parse_pattern(r#"\dv{SortString{}}("\x41")"#).expect("plain parser accepts escape");
        assert_eq!(
            pat,
            parse_pattern(r#"\dv{SortString{}}("A")"#).expect("canonical spelling parses")
        );
    }
}
