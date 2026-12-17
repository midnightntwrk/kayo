//! Structural KORE feature census extractor for coverage and corpus accounting.
//!
//! Extracts grammar tags, sentence kinds, top-level structure flags, attribute keys (with decoded
//! labels), active sort/symbol hooks, boundary repairs, declared sorts, and applied symbols from a
//! parsed KORE [`Definition`] and optional start [`Pattern`] using iterative, stack-safe walkers.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::ControlFlow;

use serde::{Deserialize, Serialize};

use kayo_kore::ast::{Attributes, Definition, KoreError, Pattern, Sentence, Sort};
use kayo_kore::parser::{parse_definition, parse_pattern};
use kayo_kore::tools::decode_kore_label;
use kayo_kore::walk::{visit_pattern, visit_pattern_sorts, visit_sort};

use crate::boundary::kompile_boundary;

/// Structural feature census of a KORE definition (and optional start pattern).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct KoreCensus {
    /// Exact AST grammar tags appearing inside sentence bodies (excluding attributes):
    /// `EVar`, `SVar`, `App`, `String`, `Top`, `Bottom`, `Not`, `And`, `Or`, `Implies`, `Iff`,
    /// `Exists`, `Forall`, `Mu`, `Nu`, `Ceil`, `Floor`, `Equals`, `In`, `Next`, `Rewrites`, `DV`,
    /// `LeftAssoc`, `RightAssoc`, `SortVar`, `SortApp`.
    pub grammar_tags: BTreeSet<String>,
    /// Sentence kinds appearing in the definition:
    /// `Import`, `Sort`, `HookedSort`, `Symbol`, `HookedSymbol`, `Alias`, `Axiom`, `Claim`.
    pub sentence_kinds: BTreeSet<String>,
    /// Top-level structural features present: `"definition"`, `"module"` (when modules exist),
    /// and `"attributes"` (when any definition, module, or sentence carries at least one attribute).
    pub structure: BTreeSet<String>,
    /// Raw attribute symbol name mapped to its decoded label (via [`decode_kore_label`]).
    pub attributes: BTreeMap<String, String>,
    /// Canonical written forms of every attribute occurring in the definition
    /// (e.g. `sortInjection{}()`, `sortInjection{}(string)`, `subsort{_,_}()`,
    /// `hook{}(string)`, `symbol-overload{}(app,app)`).
    #[serde(default)]
    pub attribute_forms: BTreeSet<String>,
    /// Canonical written forms of known semantic KORE attributes whose written form
    /// differs from their declared form (e.g. `sortInjection{}(string)`, `comm{}(string)`,
    /// `constructor{_}()`).
    #[serde(default)]
    pub non_declared_attribute_forms: BTreeSet<String>,
    /// Active hook strings: every declared `HookedSort`'s `hook` attribute plus every
    /// `HookedSymbol`'s `hook` attribute whose symbol is actually applied (`App`/`LeftAssoc`/
    /// `RightAssoc`) in any sentence body or in `start_pattern`.
    pub hooks: BTreeSet<String>,
    /// Repair identifiers returned by [`kompile_boundary`] when `main_module` is supplied.
    pub repairs: BTreeSet<String>,
    /// All sort names declared via `sort` or `hooked-sort` sentences.
    pub declared_sorts: BTreeSet<String>,
    /// All symbol/alias names applied across sentence bodies and `start_pattern`.
    pub applied_symbols: BTreeSet<String>,
}

impl KoreCensus {
    /// Aggregates `other` into `self` by taking the set/map union of every census field.
    pub fn merge(&mut self, other: &Self) {
        self.grammar_tags.extend(other.grammar_tags.iter().cloned());
        self.sentence_kinds
            .extend(other.sentence_kinds.iter().cloned());
        self.structure.extend(other.structure.iter().cloned());
        for (raw, decoded) in &other.attributes {
            self.attributes
                .entry(raw.clone())
                .or_insert_with(|| decoded.clone());
        }
        self.attribute_forms
            .extend(other.attribute_forms.iter().cloned());
        self.non_declared_attribute_forms
            .extend(other.non_declared_attribute_forms.iter().cloned());
        self.hooks.extend(other.hooks.iter().cloned());
        self.repairs.extend(other.repairs.iter().cloned());
        self.declared_sorts
            .extend(other.declared_sorts.iter().cloned());
        self.applied_symbols
            .extend(other.applied_symbols.iter().cloned());
    }
}

/// Per-file result within a [`DirectoryKoreCensus`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DirectoryCensusEntry {
    /// Relative path (forward-slash separated) of the `.kore` definition file under the root.
    pub path: String,
    /// Structural census extracted from the file when parsing succeeded.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub census: Option<KoreCensus>,
    /// Error message recorded when reading or parsing the file failed.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub parse_error: Option<String>,
}

/// Aggregated structural KORE census over a directory tree of `.kore` definitions.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct DirectoryKoreCensus {
    /// Root directory path scanned.
    pub root: String,
    /// Total number of `.kore` definition files scanned.
    pub files_scanned: usize,
    /// Number of scanned files that parsed cleanly.
    pub parsed_files: usize,
    /// Number of scanned files that failed to read or parse.
    pub parse_errors: usize,
    /// Aggregate census formed by merging every parsed file's [`KoreCensus`].
    pub aggregate: KoreCensus,
    /// Map from each non-declared semantic attribute form to the sorted relative paths that use it.
    #[serde(default)]
    pub non_declared_attribute_files: BTreeMap<String, Vec<String>>,
    /// Per-file census entries sorted by relative path.
    pub files: Vec<DirectoryCensusEntry>,
}

impl DirectoryKoreCensus {
    /// Builds an aggregated [`DirectoryKoreCensus`] from `entries`, sorting them by relative path.
    #[must_use]
    pub fn from_entries(
        root: impl Into<String>,
        mut entries: Vec<DirectoryCensusEntry>,
    ) -> Self {
        entries.sort_by(|a, b| a.path.cmp(&b.path));
        let files_scanned = entries.len();
        let mut parsed_files = 0_usize;
        let mut parse_errors = 0_usize;
        let mut aggregate = KoreCensus::default();
        let mut non_declared_attribute_files: BTreeMap<String, Vec<String>> = BTreeMap::new();

        for entry in &entries {
            if let Some(census) = &entry.census {
                parsed_files += 1;
                aggregate.merge(census);
                for form in &census.non_declared_attribute_forms {
                    non_declared_attribute_files
                        .entry(form.clone())
                        .or_default()
                        .push(entry.path.clone());
                }
            } else if entry.parse_error.is_some() {
                parse_errors += 1;
            }
        }

        for paths in non_declared_attribute_files.values_mut() {
            paths.dedup();
        }

        Self {
            root: root.into(),
            files_scanned,
            parsed_files,
            parse_errors,
            aggregate,
            non_declared_attribute_files,
            files: entries,
        }
    }
}

/// Extracts the structural [`KoreCensus`] of `definition`, optionally incorporating
/// `start_pattern` (for applied symbols and active symbol hooks) and `main_module` (for
/// [`kompile_boundary`] repairs).
#[must_use]
pub fn extract_kore_census(
    definition: &Definition,
    start_pattern: Option<&Pattern>,
    main_module: Option<&str>,
) -> KoreCensus {
    let mut symbol_hooks: HashMap<&str, Vec<&str>> = HashMap::new();
    for module in &definition.modules {
        for sentence in &module.sentences {
            if let Sentence::HookedSymbolDecl {
                symbol, attributes, ..
            } = sentence
                && let Some(hook) = exact_hook_string(attributes)
            {
                symbol_hooks
                    .entry(symbol.as_str())
                    .or_default()
                    .push(hook);
            }
        }
    }

    let mut grammar_tags_static: BTreeSet<&'static str> = BTreeSet::new();
    let mut sentence_kinds_static: BTreeSet<&'static str> = BTreeSet::new();
    let mut census = KoreCensus::default();
    let mut has_attributes = false;

    census.structure.insert("definition".to_owned());
    if !definition.modules.is_empty() {
        census.structure.insert("module".to_owned());
    }

    collect_attributes(
        &definition.attributes,
        AttrSite::Other,
        &mut census,
        &mut has_attributes,
    );

    for module in &definition.modules {
        collect_attributes(
            &module.attributes,
            AttrSite::Other,
            &mut census,
            &mut has_attributes,
        );
        for sentence in &module.sentences {
            visit_sentence_census(
                sentence,
                &mut census,
                &mut grammar_tags_static,
                &mut sentence_kinds_static,
                &mut has_attributes,
            );
        }
    }

    if has_attributes {
        census.structure.insert("attributes".to_owned());
    }

    if let Some(start) = start_pattern {
        collect_applied_symbols(start, &mut census.applied_symbols);
    }

    for symbol in &census.applied_symbols {
        if let Some(hooks) = symbol_hooks.get(symbol.as_str()) {
            for &hook in hooks {
                insert_str(&mut census.hooks, hook);
            }
        }
    }

    if let Some(main_mod) = main_module {
        let report = kompile_boundary(definition, Some(main_mod));
        for repair in report.repairs {
            census.repairs.insert(repair.entry);
        }
    }

    census.grammar_tags = grammar_tags_static
        .into_iter()
        .map(str::to_owned)
        .collect();
    census.sentence_kinds = sentence_kinds_static
        .into_iter()
        .map(str::to_owned)
        .collect();

    census
}

fn visit_sentence_census(
    sentence: &Sentence,
    census: &mut KoreCensus,
    grammar_tags: &mut BTreeSet<&'static str>,
    sentence_kinds: &mut BTreeSet<&'static str>,
    has_attributes: &mut bool,
) {
    let site = match sentence {
        Sentence::Axiom { .. } | Sentence::Claim { .. } => AttrSite::AxiomOrClaim,
        _ => AttrSite::Other,
    };
    collect_attributes(sentence.attributes(), site, census, has_attributes);
    sentence_kinds.insert(sentence_kind_tag(sentence));

    match sentence {
        Sentence::Import { .. } => {}
        Sentence::SortDecl { name, .. } => {
            insert_str(&mut census.declared_sorts, name.as_str());
        }
        Sentence::HookedSortDecl {
            name, attributes, ..
        } => {
            insert_str(&mut census.declared_sorts, name.as_str());
            if let Some(hook) = exact_hook_string(attributes) {
                insert_str(&mut census.hooks, hook);
            }
        }
        Sentence::SymbolDecl {
            arg_sorts,
            result_sort,
            ..
        }
        | Sentence::HookedSymbolDecl {
            arg_sorts,
            result_sort,
            ..
        } => {
            for sort in arg_sorts {
                collect_sort_tags(sort, grammar_tags);
            }
            collect_sort_tags(result_sort, grammar_tags);
        }
        Sentence::AliasDecl {
            arg_sorts,
            result_sort,
            left,
            right,
            ..
        } => {
            for sort in arg_sorts {
                collect_sort_tags(sort, grammar_tags);
            }
            collect_sort_tags(result_sort, grammar_tags);
            collect_pattern_body(left, grammar_tags, &mut census.applied_symbols);
            collect_pattern_body(right, grammar_tags, &mut census.applied_symbols);
        }
        Sentence::Axiom { pattern, .. } | Sentence::Claim { pattern, .. } => {
            collect_pattern_body(pattern, grammar_tags, &mut census.applied_symbols);
        }
    }
}

/// Parses `definition_source` (and optional `start_source`) and extracts its [`KoreCensus`].
///
/// # Errors
/// Returns [`KoreError`] if `definition_source` or `start_source` fails to parse.
pub fn extract_kore_census_str(
    definition_source: &str,
    start_source: Option<&str>,
    main_module: Option<&str>,
) -> Result<KoreCensus, KoreError> {
    let definition = parse_definition(definition_source)?;
    let start_pattern = start_source.map(parse_pattern).transpose()?;
    Ok(extract_kore_census(
        &definition,
        start_pattern.as_ref(),
        main_module,
    ))
}

fn insert_str(set: &mut BTreeSet<String>, value: &str) {
    if !set.contains(value) {
        set.insert(value.to_owned());
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AttrSite {
    AxiomOrClaim,
    Other,
}

fn exact_hook_string(attributes: &Attributes) -> Option<&str> {
    attributes.0.iter().find_map(|attr| match attr {
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } if symbol.as_str() == "hook" && sort_args.is_empty() => match args.as_ref() {
            [Pattern::StringLiteral(value)] => Some(value.as_str()),
            _ => None,
        },
        _ => None,
    })
}

fn is_bare_app(pattern: &Pattern) -> bool {
    matches!(
        pattern,
        Pattern::Application {
            sort_args,
            args,
            ..
        } if sort_args.is_empty() && args.is_empty()
    )
}

const fn is_var_arg(pattern: &Pattern) -> bool {
    matches!(
        pattern,
        Pattern::ElementVariable { .. } | Pattern::SetVariable { .. }
    )
}

fn known_semantic_attribute_matches_declared(
    site: AttrSite,
    symbol: &str,
    sort_args: &[Sort],
    args: &[Pattern],
) -> Option<bool> {
    match symbol {
        "constructor"
        | "functional"
        | "function"
        | "total"
        | "injective"
        | "sortInjection"
        | "anywhere"
        | "comm"
        | "assoc"
        | "idem"
        | "owise"
        | "hasDomainValues"
        | "macro"
        | "macro-rec"
        | "alias"
        | "alias'Kywd'"
        | "alias-rec"
        | "non-executable"
        | "no-evaluators"
        | "smt-lemma"
        | "cell"
        | "main"
        | "preserves-definedness"
        | "freshGenerator"
        | "trusted"
        | "memo" => Some(sort_args.is_empty() && args.is_empty()),

        // Declared claim mark forms in kore-theory.k (`claimForm`):
        // `simplification{}()` or `simplification{}("...")`.
        "simplification" => Some(
            sort_args.is_empty()
                && (args.is_empty() || matches!(args, [Pattern::StringLiteral(_)])),
        ),

        "hook" | "priority" | "smtlib" | "nat" => {
            Some(sort_args.is_empty() && matches!(args, [Pattern::StringLiteral(_)]))
        }

        "subsort" => Some(sort_args.len() == 2 && args.is_empty()),

        "element" | "concat" => {
            Some(sort_args.is_empty() && matches!(args, [arg] if is_bare_app(arg)))
        }

        "unit" => Some(
            sort_args.is_empty()
                && match site {
                    AttrSite::AxiomOrClaim => args.is_empty(),
                    AttrSite::Other => matches!(args, [arg] if is_bare_app(arg)),
                },
        ),

        "symbol-overload" | "overload" => Some(
            sort_args.is_empty()
                && matches!(args, [first, second] if is_bare_app(first) && is_bare_app(second)),
        ),

        "concrete" | "symbolic" => Some(sort_args.is_empty() && args.iter().all(is_var_arg)),

        _ => None,
    }
}

fn write_sort_placeholders(count: usize, out: &mut String) {
    out.push('{');
    for i in 0..count {
        if i > 0 {
            out.push(',');
        }
        out.push('_');
    }
    out.push('}');
}

const fn flat_arg_shape_tag(pattern: &Pattern) -> &'static str {
    match pattern {
        Pattern::ElementVariable { .. } => "evar",
        Pattern::SetVariable { .. } => "svar",
        Pattern::Application { .. } => "app",
        Pattern::StringLiteral(_) => "string",
        Pattern::DomainValue { .. } => "dv",
        Pattern::Top { .. } => "top",
        Pattern::Bottom { .. } => "bottom",
        Pattern::Not { .. } => "not",
        Pattern::And { .. } => "and",
        Pattern::Or { .. } => "or",
        Pattern::Implies { .. } => "implies",
        Pattern::Iff { .. } => "iff",
        Pattern::Exists { .. } => "exists",
        Pattern::Forall { .. } => "forall",
        Pattern::Mu { .. } => "mu",
        Pattern::Nu { .. } => "nu",
        Pattern::Ceil { .. } => "ceil",
        Pattern::Floor { .. } => "floor",
        Pattern::Equals { .. } => "equals",
        Pattern::In { .. } => "in",
        Pattern::Next { .. } => "next",
        Pattern::Rewrites { .. } => "rewrites",
        Pattern::LeftAssoc { .. } => "left-assoc",
        Pattern::RightAssoc { .. } => "right-assoc",
    }
}

fn write_arg_shape(pattern: &Pattern, out: &mut String) {
    enum Task<'a> {
        Pattern(&'a Pattern),
        Text(&'static str),
    }

    let mut stack = vec![Task::Pattern(pattern)];
    while let Some(task) = stack.pop() {
        match task {
            Task::Text(text) => out.push_str(text),
            Task::Pattern(Pattern::Application {
                sort_args, args, ..
            }) if !sort_args.is_empty() || !args.is_empty() => {
                out.push_str("app");
                write_sort_placeholders(sort_args.len(), out);
                out.push('(');
                stack.push(Task::Text(")"));
                for (index, child) in args.iter().enumerate().rev() {
                    stack.push(Task::Pattern(child));
                    if index > 0 {
                        stack.push(Task::Text(","));
                    }
                }
            }
            Task::Pattern(other) => out.push_str(flat_arg_shape_tag(other)),
        }
    }
}

fn format_attribute_form(symbol: &str, sort_args: &[Sort], args: &[Pattern]) -> String {
    let mut out = String::with_capacity(symbol.len() + 4);
    out.push_str(symbol);
    write_sort_placeholders(sort_args.len(), &mut out);
    out.push('(');
    for (index, arg) in args.iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        write_arg_shape(arg, &mut out);
    }
    out.push(')');
    out
}

fn collect_attributes(
    attributes: &Attributes,
    site: AttrSite,
    census: &mut KoreCensus,
    has_attributes: &mut bool,
) {
    if !attributes.is_empty() {
        *has_attributes = true;
    }
    for attr in attributes {
        if let Pattern::Application {
            symbol,
            sort_args,
            args,
        } = attr
        {
            let raw = symbol.as_str();
            if !census.attributes.contains_key(raw) {
                census
                    .attributes
                    .insert(raw.to_owned(), decode_kore_label(raw));
            }
            let form = format_attribute_form(raw, sort_args, args);
            if known_semantic_attribute_matches_declared(site, raw, sort_args, args) == Some(false)
            {
                insert_str(&mut census.non_declared_attribute_forms, &form);
            }
            census.attribute_forms.insert(form);
        }
    }
}

const fn sentence_kind_tag(sentence: &Sentence) -> &'static str {
    match sentence {
        Sentence::Import { .. } => "Import",
        Sentence::SortDecl { .. } => "Sort",
        Sentence::HookedSortDecl { .. } => "HookedSort",
        Sentence::SymbolDecl { .. } => "Symbol",
        Sentence::HookedSymbolDecl { .. } => "HookedSymbol",
        Sentence::AliasDecl { .. } => "Alias",
        Sentence::Axiom { .. } => "Axiom",
        Sentence::Claim { .. } => "Claim",
    }
}

const fn pattern_grammar_tag(pattern: &Pattern) -> &'static str {
    match pattern {
        Pattern::ElementVariable { .. } => "EVar",
        Pattern::SetVariable { .. } => "SVar",
        Pattern::Application { .. } => "App",
        Pattern::StringLiteral(_) => "String",
        Pattern::Top { .. } => "Top",
        Pattern::Bottom { .. } => "Bottom",
        Pattern::Not { .. } => "Not",
        Pattern::And { .. } => "And",
        Pattern::Or { .. } => "Or",
        Pattern::Implies { .. } => "Implies",
        Pattern::Iff { .. } => "Iff",
        Pattern::Exists { .. } => "Exists",
        Pattern::Forall { .. } => "Forall",
        Pattern::Mu { .. } => "Mu",
        Pattern::Nu { .. } => "Nu",
        Pattern::Ceil { .. } => "Ceil",
        Pattern::Floor { .. } => "Floor",
        Pattern::Equals { .. } => "Equals",
        Pattern::In { .. } => "In",
        Pattern::Next { .. } => "Next",
        Pattern::Rewrites { .. } => "Rewrites",
        Pattern::DomainValue { .. } => "DV",
        Pattern::LeftAssoc { .. } => "LeftAssoc",
        Pattern::RightAssoc { .. } => "RightAssoc",
    }
}

const fn sort_grammar_tag(sort: &Sort) -> &'static str {
    match sort {
        Sort::Variable(_) => "SortVar",
        Sort::Actual { .. } => "SortApp",
    }
}

fn collect_sort_tags(sort: &Sort, tags: &mut BTreeSet<&'static str>) {
    let _ = visit_sort(sort, &mut |node| {
        tags.insert(sort_grammar_tag(node));
        ControlFlow::Continue(())
    });
}

fn collect_pattern_body(
    pattern: &Pattern,
    tags: &mut BTreeSet<&'static str>,
    applied_symbols: &mut BTreeSet<String>,
) {
    let _ = visit_pattern(pattern, &mut |node| {
        tags.insert(pattern_grammar_tag(node));
        if let Pattern::Application { symbol, .. }
        | Pattern::LeftAssoc { symbol, .. }
        | Pattern::RightAssoc { symbol, .. } = node
        {
            insert_str(applied_symbols, symbol.as_str());
        }
        ControlFlow::Continue(())
    });
    let _ = visit_pattern_sorts(pattern, &mut |sort| {
        tags.insert(sort_grammar_tag(sort));
        ControlFlow::Continue(())
    });
}

fn collect_applied_symbols(pattern: &Pattern, applied_symbols: &mut BTreeSet<String>) {
    let _ = visit_pattern(pattern, &mut |node| {
        if let Pattern::Application { symbol, .. }
        | Pattern::LeftAssoc { symbol, .. }
        | Pattern::RightAssoc { symbol, .. } = node
        {
            insert_str(applied_symbols, symbol.as_str());
        }
        ControlFlow::Continue(())
    });
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};

    use super::{extract_kore_census, extract_kore_census_str};
    use kayo_kore::{Attributes, Definition, Identifier, Module, Pattern, Sentence, Sort};

    fn set(items: &[&str]) -> BTreeSet<String> {
        items.iter().map(|&s| s.to_owned()).collect()
    }

    const ALL_GRAMMAR_TAGS: &[&str] = &[
        "EVar", "SVar", "App", "String", "Top", "Bottom", "Not", "And", "Or", "Implies", "Iff",
        "Exists", "Forall", "Mu", "Nu", "Ceil", "Floor", "Equals", "In", "Next", "Rewrites", "DV",
        "LeftAssoc", "RightAssoc", "SortVar", "SortApp",
    ];

    const ALL_SENTENCE_KINDS: &[&str] = &[
        "Import",
        "Sort",
        "HookedSort",
        "Symbol",
        "HookedSymbol",
        "Alias",
        "Axiom",
        "Claim",
    ];

    #[test]
    fn census_extracts_all_grammar_tags_sentence_kinds_structure_attributes_and_hooks() {
        let source = r#"
        [org'Stop'kframework'Stop'attributes'Stop'Source{}("census.k")]
        module BASE
          sort SortUser{} []
          hooked-sort SortInt{} [hook{}("INT.Int")]
          hooked-sort SortUnusedHooked{} [hook{}("BYTES.Bytes")]
          symbol f{S}(S, S) : S [assoc{}()]
          hooked-symbol addInt{}(SortInt{}, SortInt{}) : SortInt{} [hook{}("INT.add")]
          hooked-symbol startOnlyInt{}(SortInt{}) : SortInt{} [hook{}("INT.abs")]
          hooked-symbol unusedHookedSym{}(SortInt{}) : SortInt{} [hook{}("INT.mul")]
          alias id{S}(S) : S where id{S}(X:S) := X:S [alias'Kywd'{}()]
        endmodule []

        module MAIN
          import BASE []
          axiom{S}
            \iff{S}(
              \exists{S}(X:S, \forall{S}(Y:S, \equals{S, S}(X:S, Y:S))),
              \mu{}(@A:S, \nu{}(@B:S, \or{S}(
                \top{S}(),
                \bottom{S}(),
                \not{S}(\ceil{S, S}(@A:S)),
                \floor{S, S}(\next{S}(@B:S)),
                \in{S, S}(@A:S, @B:S),
                \implies{S}(
                  \and{S}(\rewrites{S}(@A:S, @B:S), "raw-string"),
                  \left-assoc{}(f{S}(@A:S, @B:S, @A:S))
                ),
                \right-assoc{}(f{S}(@A:S, @B:S))
              )))
            )
            [UNIQUE'Unds'ID{}("id1")]
          claim{}
            \equals{SortInt{}, SortInt{}}(
              addInt{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("2")),
              \dv{SortInt{}}("3")
            )
            []
        endmodule [main{}()]
        "#;

        let start = r#"startOnlyInt{}(\dv{SortInt{}}("7"))"#;
        let census = extract_kore_census_str(source, Some(start), Some("MAIN"))
            .expect("census extraction succeeds");

        assert_eq!(census.grammar_tags, set(ALL_GRAMMAR_TAGS));
        assert_eq!(census.sentence_kinds, set(ALL_SENTENCE_KINDS));
        assert_eq!(
            census.structure,
            set(&["definition", "module", "attributes"])
        );

        let expected_attrs: BTreeMap<String, String> = [
            (
                "org'Stop'kframework'Stop'attributes'Stop'Source",
                "org.kframework.attributes.Source",
            ),
            ("hook", "hook"),
            ("assoc", "assoc"),
            ("alias'Kywd'", "alias"),
            ("UNIQUE'Unds'ID", "UNIQUE_ID"),
            ("main", "main"),
        ]
        .into_iter()
        .map(|(k, v)| (k.to_owned(), v.to_owned()))
        .collect();
        assert_eq!(census.attributes, expected_attrs);

        // Declared hooked sorts (INT.Int, BYTES.Bytes) + applied hooked symbols (INT.add in claim,
        // INT.abs in start_pattern). Declared-but-unapplied INT.mul MUST NOT appear.
        assert_eq!(
            census.hooks,
            set(&["INT.Int", "BYTES.Bytes", "INT.add", "INT.abs"])
        );
        assert_eq!(
            census.declared_sorts,
            set(&["SortUser", "SortInt", "SortUnusedHooked"])
        );
        assert_eq!(
            census.applied_symbols,
            set(&["id", "f", "addInt", "startOnlyInt"])
        );
        assert!(census.repairs.is_empty());
    }

    #[test]
    fn census_excludes_attribute_tags_and_omits_attributes_structure_when_empty() {
        let with_attr_only = r#"
        [label{}("only-in-attribute")]
        module ATTRONLY
          sort S{} []
        endmodule []
        "#;
        let census_attr =
            extract_kore_census_str(with_attr_only, None, None).expect("parses cleanly");
        assert!(
            census_attr.grammar_tags.is_empty(),
            "attribute App/String must not leak into grammar_tags: {:?}",
            census_attr.grammar_tags
        );
        assert!(
            census_attr.applied_symbols.is_empty(),
            "attribute symbol must not leak into applied_symbols"
        );
        assert_eq!(
            census_attr.structure,
            set(&["definition", "module", "attributes"])
        );

        let no_attrs = r"
        []
        module BARE
          sort S{} []
        endmodule []
        ";
        let census_bare = extract_kore_census_str(no_attrs, None, None).expect("parses cleanly");
        assert_eq!(census_bare.structure, set(&["definition", "module"]));
        assert!(census_bare.attributes.is_empty());
        assert_eq!(census_bare.sentence_kinds, set(&["Sort"]));
        assert_eq!(census_bare.declared_sorts, set(&["S"]));
    }

    #[test]
    fn census_captures_hooked_symbol_applied_via_assoc_sugar_and_boundary_repairs() {
        let source = r#"
        []
        module REPAIR
          sort S{} []
          hooked-sort SortInt{} [hook{}("INT.Int")]
          symbol a{}() : S{} [constructor{}(), functional{}()]
          symbol f{}(S{}) : S{} [anywhere{}(), injective{}(), functional{}()]
          hooked-symbol addInt{}(SortInt{}, SortInt{}) : SortInt{} [assoc{}(), hook{}("INT.add")]
          axiom{R} \exists{R}(Val:S{}, \equals{S{}, R}(Val:S{}, a{}())) []
          axiom{R} \exists{R}(Val:S{}, \equals{S{}, R}(Val:S{}, f{}(X:S{}))) []
          axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(f{}(X:S{}), \and{S{}}(f{}(a{}()), \top{S{}}()))) [anywhere{}()]
          axiom{R} \equals{SortInt{}, R}(\left-assoc{}(addInt{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("2"))), \dv{SortInt{}}("3")) []
        endmodule []
        "#;

        let without_main = extract_kore_census_str(source, None, None).expect("parses");
        assert!(without_main.repairs.is_empty());
        assert_eq!(without_main.hooks, set(&["INT.Int", "INT.add"]));
        assert!(without_main.applied_symbols.contains("addInt"));

        let with_main = extract_kore_census_str(source, None, Some("REPAIR")).expect("parses");
        assert_eq!(
            with_main.repairs,
            set(&["same-head-anywhere-injective"])
        );
    }

    #[test]
    fn census_handles_deep_50k_pattern_without_stack_overflow() {
        let sort = Sort::concrete("SortBool");
        let mut pat = Pattern::Top { sort: sort.clone() };
        for _ in 0..50_000 {
            pat = Pattern::Not {
                sort: sort.clone(),
                arg: Box::new(pat),
            };
        }
        let def = Definition {
            attributes: Attributes::new(),
            modules: vec![Module {
                name: Identifier::new("DEEP"),
                sentences: vec![
                    Sentence::SortDecl {
                        name: Identifier::new("SortBool"),
                        sort_vars: Box::new([]),
                        attributes: Attributes::new(),
                    },
                    Sentence::Axiom {
                        sort_vars: Box::new([]),
                        pattern: Box::new(pat),
                        attributes: Attributes::new(),
                    },
                ],
                attributes: Attributes::new(),
            }],
        };

        let census = extract_kore_census(&def, None, None);
        assert_eq!(census.grammar_tags, set(&["Not", "Top", "SortApp"]));
        assert_eq!(census.sentence_kinds, set(&["Sort", "Axiom"]));
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn census_matches_real_control_in_corpus() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics/kore/controls/c1582-mintwidth-t800-marks-slice");
        let kore_path = dir.join("c1582-mintwidth-t800-marks-slice.kore");
        let start_path = dir.join("start.kore");
        if !kore_path.exists() || !start_path.exists() {
            return;
        }
        let def_src = std::fs::read_to_string(&kore_path).expect("control kore reads");
        let start_src = std::fs::read_to_string(&start_path).expect("start.kore reads");

        let census = extract_kore_census_str(
            &def_src,
            Some(&start_src),
            Some("C1582-MINTWIDTH-T800-MARKS-SLICE"),
        )
        .expect("real control census succeeds");

        assert_eq!(
            census.structure,
            set(&["definition", "module", "attributes"])
        );
        assert_eq!(
            census.sentence_kinds,
            set(&["Sort", "HookedSort", "Symbol", "HookedSymbol", "Axiom"])
        );
        assert_eq!(
            census.declared_sorts,
            set(&["SortS", "SortM", "Sort64", "SortN"])
        );
        assert_eq!(
            census.hooks,
            set(&["MINT.MInt", "INT.Int", "MINT.uvalue"])
        );
        assert_eq!(census.applied_symbols, set(&["Lblgo", "Lblc", "Lbluv"]));
        assert!(census.grammar_tags.contains("DV"));
        assert!(census.grammar_tags.contains("Rewrites"));
        assert!(census.grammar_tags.contains("Exists"));
        assert!(census.grammar_tags.contains("Equals"));
        assert!(census.grammar_tags.contains("SortApp"));
        assert!(census.grammar_tags.contains("SortVar"));
        assert_eq!(census.attributes.get("hook").map(String::as_str), Some("hook"));
        assert_eq!(census.attributes.get("nat").map(String::as_str), Some("nat"));
        assert!(census.attribute_forms.contains("hook{}(string)"));
        assert!(census.attribute_forms.contains("nat{}(string)"));
        assert!(census.non_declared_attribute_forms.is_empty());
        assert!(census.repairs.is_empty());
    }

    #[test]
    fn census_reports_attribute_forms_and_non_declared_forms_on_p005_and_laws() {
        let p005 = r#"
        []
        module M
          sort SortA{} []
          sort SortB{} []
          sort SortTop{} []
          symbol inj{From, To}(From) : To [sortInjection{}("note")]
          symbol a{}() : SortA{} [constructor{}(), functional{}()]
          symbol cb{}() : SortB{} [constructor{}(), functional{}()]
          symbol wrap{}(SortB{}) : SortTop{} [constructor{}(), functional{}()]
          symbol fin{}() : SortTop{} [constructor{}(), functional{}()]
          axiom{R} \exists{R}(Val:SortB{}, \equals{SortB{}, R}(Val:SortB{}, inj{SortA{}, SortB{}}(From:SortA{}))) [subsort{SortA{}, SortB{}}()]
          axiom{} \rewrites{SortTop{}}(wrap{}(cb{}()), fin{}()) []
        endmodule []
        "#;

        let census = extract_kore_census_str(p005, None, Some("M")).expect("p005 parses");
        assert_eq!(
            census.attribute_forms,
            set(&[
                "constructor{}()",
                "functional{}()",
                "sortInjection{}(string)",
                "subsort{_,_}()",
            ])
        );
        assert_eq!(
            census.non_declared_attribute_forms,
            set(&["sortInjection{}(string)"])
        );
        assert_eq!(
            census.attributes.get("sortInjection").map(String::as_str),
            Some("sortInjection")
        );

        let mixed = r#"
        [customMeta{SortS{}}("v", a{}())]
        module MIXED
          sort SortS{} [hook{SortS{}}("INT.Int")]
          sort SortT{} [hook{}("INT.Int"), element{}(el{}()), concat{}(cat{}())]
          symbol el{}(SortS{}) : SortT{} [constructor{}("extra"), functional{}()]
          symbol cat{}(SortT{}, SortT{}) : SortT{} [comm{}("x"), assoc{SortS{}}(), unit{}("x"), unit{}()]
          symbol ok{}(SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}(), unit{}(a{}())]
          symbol a{}() : SortS{} [constructor{}(), functional{}()]
          symbol b{}() : SortS{} [function{SortS{}}(), injective{}("x")]
          axiom{R} \top{R}() [simplification{}(), simplification{}("40"), simplification{SortS{}}(), simplification{}(a{}())]
          axiom{R} \top{R}() [subsort{SortS{}, SortT{}}(), subsort{SortS{}, SortT{}}("note")]
          axiom{R} \top{R}() [symbol-overload{}(a{}(), b{}()), symbol-overload{}(a{SortS{}}(), b{}())]
          axiom{R} \top{R}() [unit{}(), concrete{}(), concrete{}(X:SortS{}), concrete{}("bad"), priority{}("50"), priority{}(), owise{}(), klabel{}("ok")]
        endmodule []
        "#;

        let mixed_census = extract_kore_census_str(mixed, None, None).expect("mixed parses");
        assert_eq!(
            mixed_census.non_declared_attribute_forms,
            set(&[
                "assoc{_}()",
                "comm{}(string)",
                "concrete{}(string)",
                "constructor{}(string)",
                "function{_}()",
                "hook{_}(string)",
                "injective{}(string)",
                "priority{}()",
                "simplification{}(app)",
                "simplification{_}()",
                "subsort{_,_}(string)",
                "symbol-overload{}(app{_}(),app)",
                "unit{}()",
                "unit{}(string)",
            ])
        );
        // Declared forms and non-semantic metadata appear in `attribute_forms` but never in
        // `non_declared_attribute_forms`.
        for declared_or_meta in [
            "constructor{}()",
            "functional{}()",
            "hook{}(string)",
            "element{}(app)",
            "concat{}(app)",
            "unit{}(app)",
            "simplification{}()",
            "simplification{}(string)",
            "subsort{_,_}()",
            "symbol-overload{}(app,app)",
            "concrete{}()",
            "concrete{}(evar)",
            "priority{}(string)",
            "owise{}()",
            "klabel{}(string)",
            "customMeta{_}(string,app)",
        ] {
            assert!(
                mixed_census.attribute_forms.contains(declared_or_meta),
                "missing {declared_or_meta} in {:?}",
                mixed_census.attribute_forms
            );
            assert!(
                !mixed_census
                    .non_declared_attribute_forms
                    .contains(declared_or_meta),
                "unexpected {declared_or_meta} in non_declared_attribute_forms: {:?}",
                mixed_census.non_declared_attribute_forms
            );
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn census_has_no_false_positive_non_declared_forms_on_kompiled_corpus_definition() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics/kore/cases/c05-hooks/definition.kompile-7.1.337-haskell.kore");
        if !path.exists() {
            return;
        }
        let source = std::fs::read_to_string(&path).expect("c05-hooks definition reads");
        let census = extract_kore_census_str(&source, None, None).expect("c05-hooks parses");
        assert!(
            census.non_declared_attribute_forms.is_empty(),
            "real kompile 7.1.337 definition must have no false-positive non-declared forms: {:?}",
            census.non_declared_attribute_forms
        );
        assert!(census.attribute_forms.contains("hook{}(string)"));
        assert!(census.attribute_forms.contains("subsort{_,_}()"));
        assert!(census.attribute_forms.contains("simplification{}(string)"));
        assert!(census.attribute_forms.contains("unit{}(app)"));
        assert!(census.attribute_forms.contains("unit{}()"));
    }

    #[test]
    fn census_merge_and_directory_report_aggregate_consistently() {
        let a = r#"
        []
        module A
          sort SortA{} []
          hooked-sort SortInt{} [hook{}("INT.Int")]
          symbol inj{From, To}(From) : To [sortInjection{}("note")]
          symbol f{}(SortA{}) : SortA{} [constructor{}(), functional{}()]
          axiom{} \equals{SortA{}, SortA{}}(f{}(X:SortA{}), X:SortA{}) []
        endmodule []
        "#;
        let b = r#"
        [label{}("b")]
        module B
          sort SortB{} []
          symbol g{}(SortB{}) : SortB{} [comm{}("extra"), functional{}()]
          axiom{} \rewrites{SortB{}}(g{}(Y:SortB{}), Y:SortB{}) []
        endmodule []
        "#;

        let census_a = extract_kore_census_str(a, None, None).expect("a parses");
        let census_b = extract_kore_census_str(b, None, None).expect("b parses");

        let mut merged = census_a.clone();
        merged.merge(&census_b);

        assert_eq!(
            merged.declared_sorts,
            set(&["SortA", "SortB", "SortInt"])
        );
        assert_eq!(merged.applied_symbols, set(&["f", "g"]));
        assert_eq!(merged.hooks, set(&["INT.Int"]));
        assert!(merged.grammar_tags.contains("Equals"));
        assert!(merged.grammar_tags.contains("Rewrites"));
        assert_eq!(
            merged.non_declared_attribute_forms,
            set(&["sortInjection{}(string)", "comm{}(string)"])
        );
        assert_eq!(merged.attributes.get("label").map(String::as_str), Some("label"));
        assert_eq!(
            merged.attributes.get("sortInjection").map(String::as_str),
            Some("sortInjection")
        );

        let dir_report = crate::DirectoryKoreCensus::from_entries(
            "corpus",
            vec![
                crate::DirectoryCensusEntry {
                    path: "z/broken.kore".to_owned(),
                    census: None,
                    parse_error: Some("syntax error".to_owned()),
                },
                crate::DirectoryCensusEntry {
                    path: "b/second.kore".to_owned(),
                    census: Some(census_b),
                    parse_error: None,
                },
                crate::DirectoryCensusEntry {
                    path: "a/first.kore".to_owned(),
                    census: Some(census_a),
                    parse_error: None,
                },
            ],
        );

        assert_eq!(dir_report.root, "corpus");
        assert_eq!(dir_report.files_scanned, 3);
        assert_eq!(dir_report.parsed_files, 2);
        assert_eq!(dir_report.parse_errors, 1);
        assert_eq!(dir_report.aggregate, merged);
        let ordered_paths: Vec<&str> = dir_report.files.iter().map(|e| e.path.as_str()).collect();
        assert_eq!(
            ordered_paths,
            vec!["a/first.kore", "b/second.kore", "z/broken.kore"]
        );
        assert_eq!(
            dir_report.non_declared_attribute_files,
            BTreeMap::from([
                ("comm{}(string)".to_owned(), vec!["b/second.kore".to_owned()]),
                (
                    "sortInjection{}(string)".to_owned(),
                    vec!["a/first.kore".to_owned()],
                ),
            ])
        );
    }
}
