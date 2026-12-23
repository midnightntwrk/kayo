//! Stated-fact reader and kompile boundary checker for KORE definitions.

use std::borrow::Cow;
use std::collections::hash_map::DefaultHasher;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::hash::{Hash, Hasher};
use std::ops::ControlFlow;
use std::sync::OnceLock;

use serde::{Deserialize, Serialize};

use kayo_kore::ast::{
    Attributes, Definition, Identifier, Module, Pattern, Sentence, Sort, Variable, VariableKind,
};
use kayo_kore::walk::visit_pattern;

const FUNCTION: &str = "function";
const CONSTRUCTOR: &str = "constructor";
const FUNCTIONAL: &str = "functional";
const INJECTIVE: &str = "injective";
const ANYWHERE: &str = "anywhere";
const SIMPLIFICATION: &str = "simplification";
const SYMBOL_OVERLOAD: &str = "symbol-overload";
const UNIT: &str = "unit";
const SORT_INJECTION: &str = "sortInjection";
const SUBSORT: &str = "subsort";
const SORT_K: &str = "SortK";
const SORT_BOOL: &str = "SortBool";
const OVERLOAD_VS_NO_CONFUSION: &str = "overload-vs-no-confusion";
const EXPANSION_LIMIT: usize = 1 << 20;

const HOOK: &str = "hook";
const ELEMENT: &str = "element";
const CELL: &str = "cell";
const MAIN: &str = "main";

const NOT_CONSTRUCTOR_BARE_MARKS: [&str; 6] = [
    SORT_INJECTION,
    "macro",
    "macro-rec",
    "alias",
    "alias'Kywd'",
    "alias-rec",
];
const LAW_MARKS: [&str; 3] = ["assoc", "comm", "idem"];

/// A fact that a single non-rule KORE axiom states of its symbols by form.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum StatedFact {
    /// Form F1: `\exists{R}(V:S, \equals{S, R}(V:S, f(X1, ..., Xn)))` (at every instance).
    OneValue {
        /// Symbol name.
        symbol: String,
    },
    /// Form F1 written at a restricted sort instance of a sort-parametric symbol.
    OneValueAt {
        /// Symbol name.
        symbol: String,
        /// Written sort arguments over the axiom's sort variables.
        sort_arguments: Vec<Sort>,
    },
    /// Form F2: `\not{S}(\and{S}(f(X...), g(Y...)))`, `f != g`.
    Apart {
        /// First symbol in axiom order.
        left: String,
        /// Second symbol in axiom order.
        right: String,
    },
    /// Form F3: `\implies{S}(\and{S}(f(X...), f(Y...)), f(\and(X1, Y1), ...))`.
    OneWay {
        /// Symbol name.
        symbol: String,
    },
}

impl StatedFact {
    /// Returns the form tag string (`"one-value"`, `"one-value-at"`, `"apart"`, or `"one-way"`).
    #[must_use]
    pub const fn form(&self) -> &'static str {
        match self {
            Self::OneValue { .. } => "one-value",
            Self::OneValueAt { .. } => "one-value-at",
            Self::Apart { .. } => "apart",
            Self::OneWay { .. } => "one-way",
        }
    }

    /// Returns the symbols named by this fact.
    #[must_use]
    pub fn symbols(&self) -> Vec<&str> {
        match self {
            Self::OneValue { symbol }
            | Self::OneValueAt { symbol, .. }
            | Self::OneWay { symbol } => vec![symbol.as_str()],
            Self::Apart { left, right } => vec![left.as_str(), right.as_str()],
        }
    }
}

/// Compiler erratum matched by exact written/expanded sentence form.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Erratum {
    /// Unconditional idempotency axiom on library `SET.concat`.
    SetConcatOverlap,
    /// No-confusion axiom on a constructor carrying a non-void `unit{}(e())`.
    ConstructorUnitOverlap,
    /// Single-injection no-junk axiom on a cell collection sort.
    CellCollectionNoJunk,
}

impl Erratum {
    /// Returns the canonical kebab-case identifier for this erratum.
    #[must_use]
    pub const fn id(self) -> &'static str {
        match self {
            Self::SetConcatOverlap => "set-concat-overlap",
            Self::ConstructorUnitOverlap => "constructor-unit-overlap",
            Self::CellCollectionNoJunk => "cell-collection-no-junk",
        }
    }
}

/// Held-open sentence whose truth depends on an open semantic boundary point.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum HeldOpen {
    /// Idempotency of `SET.concat` on a cell `SET.Set` sort.
    CellSetIdempotence,
    /// Idempotency of `SET.concat` on another signature.
    OtherSignatureIdempotence,
}

impl HeldOpen {
    /// Returns the canonical kebab-case identifier for this held-open sentence.
    #[must_use]
    pub const fn id(self) -> &'static str {
        match self {
            Self::CellSetIdempotence => "cell-set-idempotence",
            Self::OtherSignatureIdempotence => "other-signature-idempotence",
        }
    }
}

/// Named silence where a sentence is passed without being read as a fact or erratum.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Silence {
    /// Category ruling the silence.
    pub entry: String,
    /// Stable point name within the category.
    pub point: String,
}

impl Silence {
    fn unit_no_confusion_under_sort_parameters() -> Self {
        Self {
            entry: "constructor-unit".to_owned(),
            point: "sort-parameter-variant".to_owned(),
        }
    }
}

/// Classification of one non-rewrite axiom reported by [`stated_fact_axioms`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StatedFactAxiom {
    /// Module name declaring the axiom.
    pub module: String,
    /// Zero-based sentence index within the module (counting all sentence kinds).
    pub sentence: usize,
    /// Fact recognised by the stated-fact reader, if any.
    pub fact: Option<StatedFact>,
    /// Compiler erratum matched by this axiom, if any.
    pub erratum: Option<Erratum>,
    /// Named silence this axiom stands at, if any.
    pub silence: Option<Silence>,
}

/// Overall boundary verdict for a KORE definition scope.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum BoundaryVerdict {
    /// All checked boundary clauses hold and every axiom in scope was read.
    #[default]
    Inside,
    /// At least one boundary clause failed.
    Outside,
    /// No clause failed, but the checker hit an unread construct or unruled point.
    Unjudged,
}

impl BoundaryVerdict {
    /// Returns `"inside"`, `"outside"`, or `"unjudged"`.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Inside => "inside",
            Self::Outside => "outside",
            Self::Unjudged => "unjudged",
        }
    }
}

/// Fact category required of a constructor-like or evaluated symbol.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum BoundaryFact {
    /// Existence and uniqueness of a value (`one-value`).
    OneValue,
    /// Injectivity (`one-way`).
    OneWay,
    /// Disjointness of images (`apart`).
    Apart,
}

impl BoundaryFact {
    /// Returns `"one-value"`, `"one-way"`, or `"apart"`.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::OneValue => "one-value",
            Self::OneWay => "one-way",
            Self::Apart => "apart",
        }
    }
}

/// Specific clause named by a [`BoundaryReason`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum BoundaryClause {
    /// Outside: a required fact is neither written nor stated by attributes.
    UnstatedFact(BoundaryFact),
    /// Outside: a constructor whose `constructor{}()` states no-confusion is equated by an equation.
    EquatedConstructor,
    /// Outside: an overload equation conflicts with a written apartness axiom.
    OverloadVsNoConfusion,
    /// Outside: an axiom applies a recursive alias.
    RecursiveAliasApplied,
    /// Unjudged: alias expansion stopped at an unread construct or size limit.
    AliasExpansionUnread,
    /// Unjudged: an axiom has a form the checker does not read.
    UnreadAxiom {
        /// Structural form tag of the unread axiom.
        form: String,
    },
    /// Unjudged: an unstated fact involves a symbol appearing in an unread axiom.
    FactInUnreadAxiom(BoundaryFact),
    /// Unjudged: F1 holds only at a restricted subset of sort instances.
    OneValueAtSomeInstances,
    /// Unjudged: a constructor carries `assoc`, `comm`, or `idem`.
    LawOnConstructor,
    /// Unjudged: a sort-parametric constructor-unit no-confusion variant stands beside a symbol's unit law.
    VariantBesideUnitLaw,
    /// Unjudged: an unwritten fact of an overload member outside a meet-closed family.
    OverloadMemberFact(BoundaryFact),
    /// Unjudged: a constructor carries `unit{}()` in an open shape (`UnitShape::Other`).
    UnitShapeOpen,
    /// Unjudged: a sort with constructor-like symbols has no stated no-junk axiom or full mark.
    NoJunkUnstated,
    /// Unjudged: a written no-junk axiom omits a marked constructor of its sort.
    NoJunkOmitsConstructor,
    /// Unjudged: more than one symbol is declared `sortInjection{}()`.
    InjectionNotUnique,
    /// Unjudged: a `subsort{A, B}()` axiom is not the F1 one-value axiom for `inj{A, B}`.
    SubsortAxiomNotInjection,
    /// Unjudged: a theory sentence applies `inj{A, B}` outside the transitive subsort closure.
    InjectionOffRelation,
    /// Unjudged: the written subsort relation contains a cycle.
    SubsortCycle,
    /// Unjudged: two incomparable subsorts with a common lower sort have unruled native elements.
    InjectionsMeetUnruled,
    /// Unjudged: a written no-junk axiom omits a subsort from the subsort relation.
    NoJunkOmitsSubsort,
    /// Unjudged: a fact of an evaluated anywhere (or function+anywhere) symbol is unstated.
    EvaluatedFactUnstated(BoundaryFact),
    /// Unjudged: an evaluated symbol's equation right-hand side may denote several elements.
    ManyValuedRightSide,
    /// Unjudged: the requested main module does not exist in the definition.
    MainModuleAbsent,
    /// Unjudged: a module in scope imports a missing module.
    ImportAbsent,
}

impl BoundaryClause {
    /// Returns `true` when this clause classifies the definition as `Outside`.
    #[must_use]
    pub const fn is_outside(&self) -> bool {
        matches!(
            self,
            Self::UnstatedFact(_)
                | Self::EquatedConstructor
                | Self::OverloadVsNoConfusion
                | Self::RecursiveAliasApplied
        )
    }

    /// Returns the stable kebab-case clause name matching `k-rust`'s `kompileBoundary`.
    #[must_use]
    pub const fn name(&self) -> &'static str {
        match self {
            Self::UnstatedFact(_) => "unstated-fact",
            Self::EquatedConstructor => "equated-constructor",
            Self::OverloadVsNoConfusion => OVERLOAD_VS_NO_CONFUSION,
            Self::RecursiveAliasApplied => "recursive-alias-applied",
            Self::AliasExpansionUnread => "alias-expansion-unread",
            Self::UnreadAxiom { .. } => "unread-axiom",
            Self::FactInUnreadAxiom(_) => "fact-in-unread-axiom",
            Self::OneValueAtSomeInstances => "one-value-at-some-instances",
            Self::LawOnConstructor => "law-on-constructor",
            Self::UnitShapeOpen => "unit-shape-open",
            Self::VariantBesideUnitLaw => "variant-beside-unit-law",
            Self::OverloadMemberFact(_) => "overload-member-fact",
            Self::NoJunkUnstated => "no-junk-unstated",
            Self::NoJunkOmitsConstructor => "no-junk-omits-constructor",
            Self::InjectionNotUnique => "injection-not-unique",
            Self::SubsortAxiomNotInjection => "subsort-axiom-not-injection",
            Self::InjectionOffRelation => "injection-off-relation",
            Self::SubsortCycle => "subsort-cycle",
            Self::InjectionsMeetUnruled => "injections-meet-unruled",
            Self::NoJunkOmitsSubsort => "no-junk-omits-subsort",
            Self::EvaluatedFactUnstated(_) => "evaluated-fact-unstated",
            Self::ManyValuedRightSide => "many-valued-right-side",
            Self::MainModuleAbsent => "main-module-absent",
            Self::ImportAbsent => "import-absent",
        }
    }

    /// Returns the fact category carried by this clause, if any.
    #[must_use]
    pub const fn fact(&self) -> Option<BoundaryFact> {
        match self {
            Self::UnstatedFact(fact)
            | Self::FactInUnreadAxiom(fact)
            | Self::OverloadMemberFact(fact)
            | Self::EvaluatedFactUnstated(fact) => Some(*fact),
            _ => None,
        }
    }

    /// Returns the unread axiom form tag for [`Self::UnreadAxiom`].
    #[must_use]
    pub fn form(&self) -> Option<&str> {
        match self {
            Self::UnreadAxiom { form } => Some(form.as_str()),
            _ => None,
        }
    }
}

/// One diagnostic reason contributing to a [`BoundaryVerdict`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct BoundaryReason {
    /// Module containing the sentence (or the missing main module name).
    pub module: String,
    /// Zero-based sentence index within `module`, or `None` for [`BoundaryClause::MainModuleAbsent`].
    pub sentence: Option<usize>,
    /// Clause that produced this reason.
    pub clause: BoundaryClause,
    /// Symbols, sorts, or locations named by this reason.
    pub symbols: Vec<String>,
}

/// Kind of repair applied when setting a sentence aside.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum RepairKind {
    /// Registered compiler erratum.
    Erratum(Erratum),
    /// Held-open sentence.
    HeldOpen(HeldOpen),
    /// Same-head or bare-variable anywhere equation withholding `injective{}()`.
    SameHeadAnywhereInjective,
}

impl RepairKind {
    /// Returns the entry or repair identifier string.
    #[must_use]
    pub const fn id(self) -> &'static str {
        match self {
            Self::Erratum(erratum) => erratum.id(),
            Self::HeldOpen(held) => held.id(),
            Self::SameHeadAnywhereInjective => "same-head-anywhere-injective",
        }
    }
}

/// Record of a sentence set aside as a repair during boundary analysis.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BoundaryRepair {
    /// Module name.
    pub module: String,
    /// Zero-based sentence index within `module`.
    pub sentence: usize,
    /// Repair kind.
    pub repair: RepairKind,
    /// Entry identifier string (`repair.id()`).
    pub entry: String,
}

/// Counts of facts stated by the anywhere-symbol congruence-apart default.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CongruenceApartCounts {
    /// Pairs separated by disjoint root classes.
    pub apart_by_class: usize,
    /// Pairs within a root class ruled by the congruence.
    pub apart_by_congruence: usize,
    /// Evaluated anywhere symbols whose one-way property is ruled by the congruence.
    pub one_way: usize,
}

/// Counts of facts supplied by settled conventions and decided defaults alone.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct BoundaryConventions {
    /// Transitive closure pairs of the written subsort relation.
    pub subsort_pairs: usize,
    /// Constructor/subsort pairs stated apart by constructor-subsort disjointness.
    pub constructor_subsort_apart: usize,
    /// Facts stated by anywhere-symbol congruence-apart defaults.
    pub congruence_apart: CongruenceApartCounts,
    /// Overload-member facts stated at meet-closed overload families.
    pub overload_family_facts: usize,
}

/// Complete report returned by [`kompile_boundary`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct KompileBoundaryReport {
    /// Overall verdict (`Inside`, `Outside`, or `Unjudged`).
    pub verdict: BoundaryVerdict,
    /// Boundary clause failures in module and sentence order.
    pub outside: Vec<BoundaryReason>,
    /// Checker limits / unjudged sites in module and sentence order.
    pub unjudged: Vec<BoundaryReason>,
    /// Sentences set aside as repairs.
    pub repairs: Vec<BoundaryRepair>,
    /// Modules reached from the main module in definition order.
    pub scope: Vec<String>,
    /// Counts of facts supplied by conventions alone.
    pub conventions: BoundaryConventions,
}

/// Classifies every non-rewrite axiom in `def` (optionally scoped to the transitive import
/// closure of `main_module`), returning its recognised [`StatedFact`], [`Erratum`], and
/// [`Silence`] in module and sentence order.
#[must_use]
pub fn stated_fact_axioms(def: &Definition, main_module: Option<&str>) -> Vec<StatedFactAxiom> {
    let (normalized, _norm_meta) = normalize_definition_for_boundary(def);
    let def = normalized.as_ref();
    let declarations = Declarations::indexed(def);
    let modules: Vec<&Module> = match main_module {
        Some(name) => {
            let mut ignored = Vec::new();
            import_closure(def, name, &mut ignored)
        }
        None => def.modules.iter().collect(),
    };
    let mut axioms = Vec::new();
    for module in modules {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            if holds_rewrites(pattern) {
                continue;
            }
            let axiom = ReadAxiom::read(&declarations, sentence);
            let fact = stated_fact_read(&declarations, &axiom);
            let erratum = matching_read(&declarations, &axiom);
            let silence = passed_silence_read(&declarations, &axiom);
            axioms.push(StatedFactAxiom {
                module: module.name.as_str().to_owned(),
                sentence: index,
                fact,
                erratum,
                silence,
            });
        }
    }
    axioms
}

/// Evaluates the kompile boundary checker over the transitive import closure of `main_module`
/// in `def`.
///
/// When `main_module` is `None`, selects the unique module carrying `main{}()` if present,
/// otherwise the last module in `def.modules`.
#[must_use]
pub fn kompile_boundary(def: &Definition, main_module: Option<&str>) -> KompileBoundaryReport {
    let resolved_main: Option<&str> = main_module.or_else(|| {
        let mut flagged = def
            .modules
            .iter()
            .filter(|m| has_bare(&m.attributes, MAIN))
            .map(|m| m.name.as_str());
        if let (Some(only), None) = (flagged.next(), flagged.next()) {
            Some(only)
        } else {
            def.modules.last().map(|m| m.name.as_str())
        }
    });
    let Some(main_name) = resolved_main else {
        return KompileBoundaryReport {
            verdict: BoundaryVerdict::Unjudged,
            unjudged: vec![BoundaryReason {
                module: String::new(),
                sentence: None,
                clause: BoundaryClause::MainModuleAbsent,
                symbols: Vec::new(),
            }],
            ..KompileBoundaryReport::default()
        };
    };
    boundary_reading(def, main_name)
}

fn holds_rewrites(pattern: &Pattern) -> bool {
    visit_pattern(pattern, &mut |node| {
        if matches!(node, Pattern::Rewrites { .. }) {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    })
    .is_break()
}

/// Returns `true` when `target` occurs free in `pattern`, respecting shadowing across
/// `\exists`, `\forall`, `\mu`, and `\nu` binders by `(kind, name, sort)`.
fn is_var_free_in(target: &Variable, pattern: &Pattern) -> bool {
    let mut work = vec![pattern];
    let mut children = Vec::new();
    while let Some(node) = work.pop() {
        match node {
            Pattern::ElementVariable { name, sort } => {
                if target.kind == VariableKind::Element
                    && name == &target.name
                    && sort == &target.sort
                {
                    return true;
                }
            }
            Pattern::SetVariable { name, sort } => {
                if target.kind == VariableKind::Set
                    && name == &target.name
                    && sort == &target.sort
                {
                    return true;
                }
            }
            Pattern::Exists { variable, body, .. }
            | Pattern::Forall { variable, body, .. }
            | Pattern::Mu { variable, body }
            | Pattern::Nu { variable, body } => {
                if variable.kind == target.kind
                    && variable.name == target.name
                    && variable.sort == target.sort
                {
                    continue;
                }
                work.push(body);
            }
            _ => {
                children.clear();
                node.direct_children(&mut children);
                work.extend(children.iter().copied());
            }
        }
    }
    false
}

fn dedup_patterns_in_order(items: Vec<Pattern>) -> Vec<Pattern> {
    if items.len() <= 16 {
        let mut deduped = Vec::with_capacity(items.len());
        for item in items {
            if !deduped.contains(&item) {
                deduped.push(item);
            }
        }
        return deduped;
    }
    let mut deduped: Vec<Pattern> = Vec::with_capacity(items.len());
    let mut buckets: HashMap<u64, Vec<usize>> = HashMap::with_capacity(items.len());
    for item in items {
        let mut hasher = DefaultHasher::new();
        item.hash(&mut hasher);
        let hash = hasher.finish();
        let entry = buckets.entry(hash).or_default();
        if !entry.iter().any(|&idx| deduped[idx] == item) {
            entry.push(deduped.len());
            deduped.push(item);
        }
    }
    deduped
}

/// Normalizes idempotent `\and`/`\or` (flattening nested same-sort runs, deduplicating
/// structurally equal operands in first-occurrence order, and collapsing singletons) and drops
/// vacuous element-variable `\exists` binders (where the bound variable is not free in the body).
///
/// Pure, total, deterministic, and iterative (stack-safe). Matches `kore.k`'s `NORMREAD-IDEM`.
fn normalize_idem_and_vacuous(pattern: &Pattern) -> Pattern {
    let mut stack: Vec<(&Pattern, Vec<Pattern>, usize)> = Vec::new();
    let mut children_buf = Vec::new();
    pattern.direct_children(&mut children_buf);
    stack.push((pattern, Vec::with_capacity(children_buf.len()), 0));

    while let Some((node, _, next_idx)) = stack.last() {
        children_buf.clear();
        node.direct_children(&mut children_buf);
        if *next_idx < children_buf.len() {
            let child = children_buf[*next_idx];
            if let Some(top) = stack.last_mut() {
                top.2 += 1;
            }
            let mut grand = Vec::new();
            child.direct_children(&mut grand);
            stack.push((child, Vec::with_capacity(grand.len()), 0));
            continue;
        }
        let Some((node, children, _)) = stack.pop() else {
            break;
        };
        let result = match node {
            Pattern::Exists { sort, variable, .. } => {
                let body = children.into_iter().next().unwrap_or_else(|| Pattern::Top {
                    sort: sort.clone(),
                });
                if variable.kind == VariableKind::Element && !is_var_free_in(variable, &body) {
                    body
                } else {
                    Pattern::Exists {
                        sort: sort.clone(),
                        variable: variable.clone(),
                        body: Box::new(body),
                    }
                }
            }
            Pattern::And { sort, .. } => {
                let mut flat = Vec::with_capacity(children.len());
                for mut child in children {
                    if let Pattern::And {
                        sort: inner_sort,
                        args: inner_args,
                    } = &mut child
                        && inner_sort == sort
                        && !inner_args.is_empty()
                    {
                        let taken = std::mem::replace(inner_args, Box::new([]));
                        flat.extend(Vec::from(taken));
                    } else {
                        flat.push(child);
                    }
                }
                let mut deduped = dedup_patterns_in_order(flat);
                if deduped.len() == 1 {
                    deduped.remove(0)
                } else {
                    Pattern::And {
                        sort: sort.clone(),
                        args: deduped.into_boxed_slice(),
                    }
                }
            }
            Pattern::Or { sort, .. } => {
                let mut flat = Vec::with_capacity(children.len());
                for mut child in children {
                    if let Pattern::Or {
                        sort: inner_sort,
                        args: inner_args,
                    } = &mut child
                        && inner_sort == sort
                        && !inner_args.is_empty()
                    {
                        let taken = std::mem::replace(inner_args, Box::new([]));
                        flat.extend(Vec::from(taken));
                    } else {
                        flat.push(child);
                    }
                }
                let mut deduped = dedup_patterns_in_order(flat);
                if deduped.len() == 1 {
                    deduped.remove(0)
                } else {
                    Pattern::Or {
                        sort: sort.clone(),
                        args: deduped.into_boxed_slice(),
                    }
                }
            }
            _ => rebuild_node_with_children(node, children),
        };
        if let Some(parent) = stack.last_mut() {
            parent.1.push(result);
        } else {
            return result;
        }
    }
    pattern.clone()
}

fn leading_or_sort(mut pattern: &Pattern) -> Option<&Sort> {
    loop {
        match pattern {
            Pattern::Or { sort, .. } => return Some(sort),
            Pattern::Exists { variable, body, .. }
                if variable.kind == VariableKind::Element && !is_var_free_in(variable, body) =>
            {
                pattern = body;
            }
            _ => return None,
        }
    }
}

#[derive(Default)]
struct NormalizedAxiomMeta {
    collapsed_or_sorts: BTreeMap<String, BTreeMap<usize, Sort>>,
    promoted_rewrites: BTreeMap<String, BTreeSet<usize>>,
}

impl NormalizedAxiomMeta {
    fn collapsed_or_sort(&self, module: &str, index: usize) -> Option<&Sort> {
        self.collapsed_or_sorts.get(module)?.get(&index)
    }

    fn is_promoted_rewrite(&self, module: &str, index: usize) -> bool {
        self.promoted_rewrites
            .get(module)
            .is_some_and(|set| set.contains(&index))
    }
}

fn normalize_definition_for_boundary(
    def: &Definition,
) -> (Cow<'_, Definition>, NormalizedAxiomMeta) {
    let mut meta = NormalizedAxiomMeta::default();
    let mut changed = false;
    let mut normalized_modules: Option<Vec<Module>> = None;

    for (mod_idx, module) in def.modules.iter().enumerate() {
        for (sent_idx, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            let norm = normalize_idem_and_vacuous(pattern);
            if &norm == pattern.as_ref() {
                continue;
            }
            if !matches!(norm, Pattern::Or { .. })
                && let Some(or_sort) = leading_or_sort(pattern)
            {
                meta.collapsed_or_sorts
                    .entry(module.name.as_str().to_owned())
                    .or_default()
                    .insert(sent_idx, or_sort.clone());
            }
            if !matches!(pattern.as_ref(), Pattern::Rewrites { .. })
                && matches!(norm, Pattern::Rewrites { .. })
            {
                meta.promoted_rewrites
                    .entry(module.name.as_str().to_owned())
                    .or_default()
                    .insert(sent_idx);
            }
            changed = true;
            let modules = normalized_modules.get_or_insert_with(|| def.modules.clone());
            if let Sentence::Axiom {
                pattern: slot, ..
            } = &mut modules[mod_idx].sentences[sent_idx]
            {
                **slot = norm;
            }
        }
    }

    if changed {
        let modules = normalized_modules.unwrap_or_else(|| def.modules.clone());
        (
            Cow::Owned(Definition {
                attributes: def.attributes.clone(),
                modules,
            }),
            meta,
        )
    } else {
        (Cow::Borrowed(def), meta)
    }
}

fn has_bare(attributes: &Attributes, key: &str) -> bool {
    attributes.0.iter().any(|attr| {
        matches!(
            attr,
            Pattern::Application {
                symbol,
                sort_args,
                args,
            } if symbol.as_str() == key && sort_args.is_empty() && args.is_empty()
        )
    })
}

fn has_law_mark(attributes: &Attributes) -> bool {
    LAW_MARKS.iter().any(|law| has_bare(attributes, law))
}

fn hook_string(attributes: &Attributes) -> Option<&str> {
    attributes.0.iter().find_map(|attr| match attr {
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } if symbol.as_str() == HOOK && sort_args.is_empty() => match args.as_ref() {
            [Pattern::StringLiteral(value)] => Some(value.as_str()),
            _ => None,
        },
        _ => None,
    })
}

fn has_hook(attributes: &Attributes) -> bool {
    hook_string(attributes).is_some()
}

/// `function` is read by head name (`t811-by-name` in `kore-theory.k`):
/// `function{}()`, `function{}("x")`, and `function{SortS{}}()` all mark a function symbol.
fn has_function(attributes: &Attributes) -> bool {
    attributes.0.iter().any(|attr| {
        matches!(
            attr,
            Pattern::Application { symbol, .. } if symbol.as_str() == FUNCTION
        )
    })
}

fn has_not_constructor_mark(attributes: &Attributes) -> bool {
    has_hook(attributes)
        || has_function(attributes)
        || NOT_CONSTRUCTOR_BARE_MARKS
            .iter()
            .any(|mark| has_bare(attributes, mark))
}

fn has_not_constructor_mark_except_injection(attributes: &Attributes) -> bool {
    has_hook(attributes)
        || has_function(attributes)
        || NOT_CONSTRUCTOR_BARE_MARKS
            .iter()
            .filter(|mark| **mark != SORT_INJECTION)
            .any(|mark| has_bare(attributes, mark))
}

/// Whether the attributes carry the claim mark in its declared form (`claimAttr` / `claimForm`
/// in `kore-theory.k`, rulings SIMPFORM and `kk:t217-simp-ens`).
///
/// The declared forms are `simplification{}()` and `simplification{}("N")`,
/// where the decoded text `N` is empty or an ASCII decimal numeral (`simpNumeral`).
/// Any other `simplification` form states nothing, so the sentence stays in the theory.
/// Every reader that asks whether a sentence is a claim must use this predicate.
#[must_use]
pub fn is_claim(attributes: &Attributes) -> bool {
    attributes.0.iter().any(|attr| match attr {
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } if symbol.as_str() == SIMPLIFICATION && sort_args.is_empty() => match args.as_ref() {
            [] => true,
            [Pattern::StringLiteral(text)] => simp_numeral(text),
            _ => false,
        },
        _ => false,
    })
}

/// `simpNumeral` over the decoded literal: the parser has already applied `decodeLit`, and an
/// escape never decodes to the empty text, so "empty or decimal digits" is the whole rule.
fn simp_numeral(decoded: &str) -> bool {
    decoded.bytes().all(|byte| byte.is_ascii_digit())
}

fn element_symbol(attributes: &Attributes) -> Option<&str> {
    attributes.0.iter().find_map(|attr| match attr {
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } if symbol.as_str() == ELEMENT && sort_args.is_empty() => match args.as_ref() {
            [
                Pattern::Application {
                    symbol: elem,
                    sort_args: elem_sorts,
                    args: elem_args,
                },
            ] if elem_sorts.is_empty() && elem_args.is_empty() => Some(elem.as_str()),
            _ => None,
        },
        _ => None,
    })
}

fn sort_to_string(sort: &Sort) -> String {
    sort.to_kore_string()
}

fn concrete_sort(sort: &Sort) -> bool {
    let mut work = vec![sort];
    while let Some(node) = work.pop() {
        match node {
            Sort::Variable(_) => return false,
            Sort::Actual { args, .. } => work.extend(args.iter()),
        }
    }
    true
}

fn variables_declared(sort: &Sort, parameters: &[Identifier]) -> bool {
    let mut work = vec![sort];
    while let Some(node) = work.pop() {
        match node {
            Sort::Variable(name) => {
                if !parameters.iter().any(|p| p == name) {
                    return false;
                }
            }
            Sort::Actual { args, .. } => work.extend(args.iter()),
        }
    }
    true
}

fn applied_symbols(pattern: &Pattern) -> BTreeSet<&str> {
    let mut result = BTreeSet::new();
    let mut work = vec![pattern];
    let mut children = Vec::new();
    while let Some(node) = work.pop() {
        if let Pattern::Application { symbol, .. }
        | Pattern::LeftAssoc { symbol, .. }
        | Pattern::RightAssoc { symbol, .. } = node
        {
            result.insert(symbol.as_str());
        }
        children.clear();
        node.direct_children(&mut children);
        work.extend(children.iter().copied());
    }
    result
}

fn collect_all_variable_names(pattern: &Pattern, out: &mut BTreeSet<String>) {
    let _ = visit_pattern(pattern, &mut |node| {
        match node {
            Pattern::ElementVariable { name, .. } | Pattern::SetVariable { name, .. } => {
                out.insert(name.as_str().to_owned());
            }
            Pattern::Exists { variable, .. }
            | Pattern::Forall { variable, .. }
            | Pattern::Mu { variable, .. }
            | Pattern::Nu { variable, .. } => {
                out.insert(variable.name.as_str().to_owned());
            }
            _ => {}
        }
        ControlFlow::Continue(())
    });
}

fn pattern_free_var_keys(pattern: &Pattern) -> BTreeSet<(VariableKind, String)> {
    let fv = kayo_kore::tools::free_variables(pattern);
    fv.element_vars
        .into_iter()
        .chain(fv.set_vars)
        .map(|v| (v.kind, v.name.as_str().to_owned()))
        .collect()
}

fn pattern_node_count(pattern: &Pattern) -> usize {
    let mut count = 0_usize;
    let _ = visit_pattern(pattern, &mut |_| {
        count += 1;
        ControlFlow::Continue(())
    });
    count
}

fn renamed_by_first_occurrence(pattern: &Pattern) -> Pattern {
    let mut cloned = pattern.clone();
    let mut given: BTreeMap<(VariableKind, String, Sort), String> = BTreeMap::new();
    let mut next = 0_usize;
    let mut work: Vec<&mut Pattern> = vec![&mut cloned];
    let mut children = Vec::new();
    while let Some(node) = work.pop() {
        match node {
            Pattern::ElementVariable { name, sort } => {
                let key = (VariableKind::Element, name.as_str().to_owned(), sort.clone());
                let mapped = given.entry(key).or_insert_with(|| {
                    let candidate = format!("VarAlpha{next}");
                    next += 1;
                    candidate
                });
                *name = Identifier::new(mapped.clone());
            }
            Pattern::SetVariable { name, sort } => {
                let key = (VariableKind::Set, name.as_str().to_owned(), sort.clone());
                let mapped = given.entry(key).or_insert_with(|| {
                    let candidate = format!("@VarAlpha{next}");
                    next += 1;
                    candidate
                });
                *name = Identifier::new(mapped.clone());
            }
            Pattern::Exists { variable, .. }
            | Pattern::Forall { variable, .. }
            | Pattern::Mu { variable, .. }
            | Pattern::Nu { variable, .. } => {
                let key = (
                    variable.kind,
                    variable.name.as_str().to_owned(),
                    variable.sort.clone(),
                );
                let mapped = given.entry(key).or_insert_with(|| {
                    let candidate = if variable.kind == VariableKind::Set {
                        format!("@VarAlpha{next}")
                    } else {
                        format!("VarAlpha{next}")
                    };
                    next += 1;
                    candidate
                });
                variable.name = Identifier::new(mapped.clone());
            }
            _ => {}
        }
        children.clear();
        node.direct_children_mut(&mut children);
        for child in children.drain(..).rev() {
            work.push(child);
        }
    }
    cloned
}

// -----------------------------------------------------------------------------
// Alias expansion
// -----------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
enum Stop {
    Recursive(String),
    Unread { alias: String, construct: String },
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Expansion {
    Unchanged,
    Expanded(Pattern),
    Stops(Stop),
}

struct AliasInfo<'a> {
    sort_parameters: Vec<&'a str>,
    parameters: Vec<(VariableKind, &'a str)>,
    right: &'a Pattern,
}

struct Aliases<'a> {
    declared: BTreeMap<&'a str, AliasInfo<'a>>,
    arities: BTreeMap<&'a str, usize>,
    applies: BTreeMap<&'a str, BTreeSet<&'a str>>,
    recursive: BTreeSet<&'a str>,
}

impl<'a> Aliases<'a> {
    fn declared_in(modules: impl IntoIterator<Item = &'a Module>) -> Self {
        let mut declared = BTreeMap::new();
        for module in modules {
            for sentence in &module.sentences {
                let Sentence::AliasDecl {
                    alias,
                    sort_vars,
                    left,
                    right,
                    ..
                } = sentence
                else {
                    continue;
                };
                let Pattern::Application { args, .. } = left.as_ref() else {
                    continue;
                };
                let parameters: Option<Vec<(VariableKind, &'a str)>> = args
                    .iter()
                    .map(|arg| match arg {
                        Pattern::ElementVariable { name, .. } => {
                            Some((VariableKind::Element, name.as_str()))
                        }
                        Pattern::SetVariable { name, .. } => {
                            Some((VariableKind::Set, name.as_str()))
                        }
                        _ => None,
                    })
                    .collect();
                let Some(parameters) = parameters else {
                    continue;
                };
                let sort_parameters: Vec<&'a str> =
                    sort_vars.iter().map(Identifier::as_str).collect();
                declared.insert(
                    alias.as_str(),
                    AliasInfo {
                        sort_parameters,
                        parameters,
                        right,
                    },
                );
            }
        }
        let arities: BTreeMap<&str, usize> = declared
            .iter()
            .map(|(&name, alias)| (name, alias.parameters.len()))
            .collect();
        let applies: BTreeMap<&str, BTreeSet<&str>> = declared
            .iter()
            .map(|(&name, alias)| (name, applied_aliases(&arities, alias.right)))
            .collect();
        let recursive: BTreeSet<&str> = declared
            .keys()
            .copied()
            .filter(|name| reach(&applies, applies[name].iter().copied()).contains(name))
            .collect();
        Self {
            declared,
            arities,
            applies,
            recursive,
        }
    }

    fn is_empty(&self) -> bool {
        self.declared.is_empty()
    }

    fn expand(&self, pattern: &Pattern) -> Expansion {
        if self.declared.is_empty() {
            return Expansion::Unchanged;
        }
        let applied = applied_aliases(&self.arities, pattern);
        if applied.is_empty() {
            return Expansion::Unchanged;
        }
        if let Some(recursive) = reach(&self.applies, applied.iter().copied())
            .into_iter()
            .find(|name| self.recursive.contains(name))
        {
            return Expansion::Stops(Stop::Recursive(recursive.to_owned()));
        }
        let mut built = 0_usize;
        match self.expand_within(pattern, &mut built) {
            Ok(expanded) => Expansion::Expanded(expanded),
            Err(stop) => Expansion::Stops(stop),
        }
    }

    fn expand_within(&self, pattern: &Pattern, built: &mut usize) -> Result<Pattern, Stop> {
        let mut stack: Vec<(&Pattern, Vec<Pattern>, usize)> = Vec::new();
        let mut children_buf = Vec::new();
        pattern.direct_children(&mut children_buf);
        stack.push((pattern, Vec::with_capacity(children_buf.len()), 0));

        while let Some((node, _, next_idx)) = stack.last() {
            children_buf.clear();
            node.direct_children(&mut children_buf);
            if *next_idx < children_buf.len() {
                let child = children_buf[*next_idx];
                if let Some(top) = stack.last_mut() {
                    top.2 += 1;
                }
                let mut grand = Vec::new();
                child.direct_children(&mut grand);
                stack.push((child, Vec::with_capacity(grand.len()), 0));
                continue;
            }
            let Some((node, args, _)) = stack.pop() else {
                break;
            };
            let result = match node {
                Pattern::Application {
                    symbol, sort_args, ..
                } if self.declared.contains_key(symbol.as_str()) => {
                    let instance = self.instantiate(symbol.as_str(), sort_args, args, built)?;
                    self.expand_within(&instance, built)?
                }
                Pattern::LeftAssoc {
                    symbol, sort_args, ..
                } if self.declared.contains_key(symbol.as_str()) => {
                    let alias = &self.declared[symbol.as_str()];
                    if alias.parameters.len() != 2 || args.is_empty() {
                        return Err(Stop::Unread {
                            alias: symbol.as_str().to_owned(),
                            construct: format!(
                                "an associative chain of {} operands at an alias of {} parameters",
                                args.len(),
                                alias.parameters.len()
                            ),
                        });
                    }
                    let chain = chain_assoc(true, symbol, sort_args, args);
                    self.expand_within(&chain, built)?
                }
                Pattern::RightAssoc {
                    symbol, sort_args, ..
                } if self.declared.contains_key(symbol.as_str()) => {
                    let alias = &self.declared[symbol.as_str()];
                    if alias.parameters.len() != 2 || args.is_empty() {
                        return Err(Stop::Unread {
                            alias: symbol.as_str().to_owned(),
                            construct: format!(
                                "an associative chain of {} operands at an alias of {} parameters",
                                args.len(),
                                alias.parameters.len()
                            ),
                        });
                    }
                    let chain = chain_assoc(false, symbol, sort_args, args);
                    self.expand_within(&chain, built)?
                }
                _ => {
                    *built += 1;
                    if *built > EXPANSION_LIMIT {
                        return Err(Stop::Unread {
                            alias: String::new(),
                            construct: format!(
                                "an expansion of more than {EXPANSION_LIMIT} nodes"
                            ),
                        });
                    }
                    rebuild_node_with_children(node, args)
                }
            };
            if let Some(parent) = stack.last_mut() {
                parent.1.push(result);
            } else {
                return Ok(result);
            }
        }
        Ok(pattern.clone())
    }

    fn instantiate(
        &self,
        name: &str,
        sort_args: &[Sort],
        args: Vec<Pattern>,
        built: &mut usize,
    ) -> Result<Pattern, Stop> {
        let alias = &self.declared[name];
        if alias.sort_parameters.len() != sort_args.len() || alias.parameters.len() != args.len() {
            return Err(Stop::Unread {
                alias: name.to_owned(),
                construct: "an application with another number of sort arguments or arguments than the alias declares".to_owned(),
            });
        }
        let sorts: BTreeMap<&str, &Sort> = alias
            .sort_parameters
            .iter()
            .copied()
            .zip(sort_args.iter())
            .collect();
        let mut avoid = BTreeSet::new();
        for arg in &args {
            collect_all_variable_names(arg, &mut avoid);
        }
        collect_all_variable_names(alias.right, &mut avoid);
        let free: BTreeSet<(VariableKind, String)> =
            args.iter().flat_map(pattern_free_var_keys).collect();
        let replacements: BTreeMap<(VariableKind, &str), Pattern> =
            alias.parameters.iter().copied().zip(args).collect();
        let mut subst = Substitution {
            sorts: &sorts,
            free: &free,
            avoid,
            next: 0,
            built,
        };
        subst.apply(alias.right, &replacements)
    }
}

fn chain_assoc(left_assoc: bool, symbol: &Identifier, sort_args: &[Sort], args: Vec<Pattern>) -> Pattern {
    let mut iter = args.into_iter();
    let Some(first) = iter.next() else {
        return Pattern::Application {
            symbol: symbol.clone(),
            sort_args: sort_args.to_vec().into_boxed_slice(),
            args: Box::new([]),
        };
    };
    if left_assoc {
        iter.fold(first, |acc, item| Pattern::Application {
            symbol: symbol.clone(),
            sort_args: sort_args.to_vec().into_boxed_slice(),
            args: Box::new([acc, item]),
        })
    } else {
        let mut all = vec![first];
        all.extend(iter);
        let mut rev = all.into_iter().rev();
        let Some(last) = rev.next() else {
            return Pattern::Application {
                symbol: symbol.clone(),
                sort_args: sort_args.to_vec().into_boxed_slice(),
                args: Box::new([]),
            };
        };
        rev.fold(last, |acc, item| Pattern::Application {
            symbol: symbol.clone(),
            sort_args: sort_args.to_vec().into_boxed_slice(),
            args: Box::new([item, acc]),
        })
    }
}

fn applied_aliases<'a>(arities: &BTreeMap<&'a str, usize>, pattern: &Pattern) -> BTreeSet<&'a str> {
    let mut found = BTreeSet::new();
    let _ = visit_pattern(pattern, &mut |node| {
        if let Pattern::Application { symbol, .. }
        | Pattern::LeftAssoc { symbol, .. }
        | Pattern::RightAssoc { symbol, .. } = node
            && let Some((&alias_name, _)) = arities.get_key_value(symbol.as_str())
        {
            found.insert(alias_name);
        }
        ControlFlow::Continue(())
    });
    found
}

fn reach<'a>(
    applies: &BTreeMap<&'a str, BTreeSet<&'a str>>,
    starts: impl IntoIterator<Item = &'a str>,
) -> BTreeSet<&'a str> {
    let mut seen = BTreeSet::new();
    let mut work: Vec<&'a str> = starts.into_iter().collect();
    while let Some(name) = work.pop() {
        if seen.insert(name)
            && let Some(next) = applies.get(name)
        {
            work.extend(next.iter().copied());
        }
    }
    seen
}

struct Substitution<'s, 'b> {
    sorts: &'s BTreeMap<&'s str, &'s Sort>,
    free: &'s BTreeSet<(VariableKind, String)>,
    avoid: BTreeSet<String>,
    next: usize,
    built: &'b mut usize,
}

impl Substitution<'_, '_> {
    fn apply(
        &mut self,
        pattern: &Pattern,
        replacements: &BTreeMap<(VariableKind, &str), Pattern>,
    ) -> Result<Pattern, Stop> {
        *self.built += 1;
        if *self.built > EXPANSION_LIMIT {
            return Err(Stop::Unread {
                alias: String::new(),
                construct: format!("an expansion of more than {EXPANSION_LIMIT} nodes"),
            });
        }
        match pattern {
            Pattern::ElementVariable { name, sort } => {
                if let Some(rep) = replacements.get(&(VariableKind::Element, name.as_str())) {
                    *self.built += pattern_node_count(rep);
                    return Ok(rep.clone());
                }
                Ok(Pattern::ElementVariable {
                    name: name.clone(),
                    sort: self.sort(sort),
                })
            }
            Pattern::SetVariable { name, sort } => {
                if let Some(rep) = replacements.get(&(VariableKind::Set, name.as_str())) {
                    *self.built += pattern_node_count(rep);
                    return Ok(rep.clone());
                }
                Ok(Pattern::SetVariable {
                    name: name.clone(),
                    sort: self.sort(sort),
                })
            }
            Pattern::Exists {
                sort,
                variable,
                body,
            } => {
                let (bound, inner_body) = self.apply_binder(variable, body, replacements)?;
                Ok(Pattern::Exists {
                    sort: self.sort(sort),
                    variable: Box::new(bound),
                    body: Box::new(inner_body),
                })
            }
            Pattern::Forall {
                sort,
                variable,
                body,
            } => {
                let (bound, inner_body) = self.apply_binder(variable, body, replacements)?;
                Ok(Pattern::Forall {
                    sort: self.sort(sort),
                    variable: Box::new(bound),
                    body: Box::new(inner_body),
                })
            }
            Pattern::Mu { variable, body } => {
                let (bound, inner_body) = self.apply_binder(variable, body, replacements)?;
                Ok(Pattern::Mu {
                    variable: Box::new(bound),
                    body: Box::new(inner_body),
                })
            }
            Pattern::Nu { variable, body } => {
                let (bound, inner_body) = self.apply_binder(variable, body, replacements)?;
                Ok(Pattern::Nu {
                    variable: Box::new(bound),
                    body: Box::new(inner_body),
                })
            }
            _ => {
                let mut children = Vec::new();
                pattern.direct_children(&mut children);
                let mut parts = Vec::with_capacity(children.len());
                for child in children {
                    parts.push(self.apply(child, replacements)?);
                }
                Ok(self.with_sorts(rebuild_node_with_children(pattern, parts)))
            }
        }
    }

    fn apply_binder(
        &mut self,
        variable: &Variable,
        body: &Pattern,
        replacements: &BTreeMap<(VariableKind, &str), Pattern>,
    ) -> Result<(Variable, Pattern), Stop> {
        let key = (variable.kind, variable.name.as_str());
        let mut inner: BTreeMap<(VariableKind, &str), Pattern> = replacements
            .iter()
            .filter(|(param, _)| **param != key)
            .map(|(param, rep)| (*param, rep.clone()))
            .collect();
        let mut bound = Variable {
            kind: variable.kind,
            name: variable.name.clone(),
            sort: self.sort(&variable.sort),
        };
        if self
            .free
            .contains(&(variable.kind, variable.name.as_str().to_owned()))
            && !inner.is_empty()
        {
            let fresh = self.fresh(variable.name.as_str());
            bound.name = Identifier::new(fresh.clone());
            let renamed = match variable.kind {
                VariableKind::Element => Pattern::ElementVariable {
                    name: Identifier::new(fresh),
                    sort: bound.sort.clone(),
                },
                VariableKind::Set => Pattern::SetVariable {
                    name: Identifier::new(fresh),
                    sort: bound.sort.clone(),
                },
            };
            inner.insert(key, renamed);
        }
        let body = self.apply(body, &inner)?;
        Ok((bound, body))
    }

    fn sort(&self, sort: &Sort) -> Sort {
        substitute_sort(sort, self.sorts)
    }

    fn fresh(&mut self, base: &str) -> String {
        loop {
            let candidate = format!("{base}'Alias{}", self.next);
            self.next += 1;
            if self.avoid.insert(candidate.clone()) {
                return candidate;
            }
        }
    }

    fn with_sorts(&self, mut pattern: Pattern) -> Pattern {
        let subst = |sort: &mut Sort| *sort = substitute_sort(sort, self.sorts);
        match &mut pattern {
            Pattern::StringLiteral(_)
            | Pattern::ElementVariable { .. }
            | Pattern::SetVariable { .. }
            | Pattern::Mu { .. }
            | Pattern::Nu { .. } => {}
            Pattern::Application { sort_args, .. }
            | Pattern::LeftAssoc { sort_args, .. }
            | Pattern::RightAssoc { sort_args, .. } => {
                for s in sort_args.iter_mut() {
                    subst(s);
                }
            }
            Pattern::Top { sort }
            | Pattern::Bottom { sort }
            | Pattern::Not { sort, .. }
            | Pattern::And { sort, .. }
            | Pattern::Or { sort, .. }
            | Pattern::Implies { sort, .. }
            | Pattern::Iff { sort, .. }
            | Pattern::Next { sort, .. }
            | Pattern::Rewrites { sort, .. }
            | Pattern::DomainValue { sort, .. }
            | Pattern::Exists { sort, .. }
            | Pattern::Forall { sort, .. } => subst(sort),
            Pattern::Ceil {
                operand_sort,
                result_sort,
                ..
            }
            | Pattern::Floor {
                operand_sort,
                result_sort,
                ..
            }
            | Pattern::Equals {
                operand_sort,
                result_sort,
                ..
            }
            | Pattern::In {
                operand_sort,
                result_sort,
                ..
            } => {
                subst(operand_sort);
                subst(result_sort);
            }
        }
        pattern
    }
}

fn substitute_sort(sort: &Sort, sorts: &BTreeMap<&str, &Sort>) -> Sort {
    match sort {
        Sort::Variable(name) => sorts
            .get(name.as_str())
            .map_or_else(|| sort.clone(), |rep| (*rep).clone()),
        Sort::Actual { name, args } => Sort::Actual {
            name: name.clone(),
            args: args
                .iter()
                .map(|arg| substitute_sort(arg, sorts))
                .collect::<Vec<_>>()
                .into_boxed_slice(),
        },
    }
}

fn pop_binary_children(children: &mut Vec<Pattern>, fallback_sort: &Sort) -> (Box<Pattern>, Box<Pattern>) {
    let right = children
        .pop()
        .unwrap_or_else(|| Pattern::Top { sort: fallback_sort.clone() });
    let left = children
        .pop()
        .unwrap_or_else(|| Pattern::Top { sort: fallback_sort.clone() });
    (Box::new(left), Box::new(right))
}

fn rebuild_node_with_children(node: &Pattern, mut children: Vec<Pattern>) -> Pattern {
    match node {
        Pattern::ElementVariable { .. }
        | Pattern::SetVariable { .. }
        | Pattern::StringLiteral(_)
        | Pattern::DomainValue { .. }
        | Pattern::Top { .. }
        | Pattern::Bottom { .. } => node.clone(),
        Pattern::Application { symbol, sort_args, .. } => Pattern::Application {
            symbol: symbol.clone(),
            sort_args: sort_args.clone(),
            args: children.into_boxed_slice(),
        },
        Pattern::LeftAssoc { symbol, sort_args, .. } => Pattern::LeftAssoc {
            symbol: symbol.clone(),
            sort_args: sort_args.clone(),
            args: children.into_boxed_slice(),
        },
        Pattern::RightAssoc { symbol, sort_args, .. } => Pattern::RightAssoc {
            symbol: symbol.clone(),
            sort_args: sort_args.clone(),
            args: children.into_boxed_slice(),
        },
        Pattern::And { sort, .. } => Pattern::And {
            sort: sort.clone(),
            args: children.into_boxed_slice(),
        },
        Pattern::Or { sort, .. } => Pattern::Or {
            sort: sort.clone(),
            args: children.into_boxed_slice(),
        },
        Pattern::Not { sort, .. } => Pattern::Not {
            sort: sort.clone(),
            arg: Box::new(children.remove(0)),
        },
        Pattern::Next { sort, .. } => Pattern::Next {
            sort: sort.clone(),
            arg: Box::new(children.remove(0)),
        },
        Pattern::Ceil { operand_sort, result_sort, .. } => Pattern::Ceil {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            arg: Box::new(children.remove(0)),
        },
        Pattern::Floor { operand_sort, result_sort, .. } => Pattern::Floor {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            arg: Box::new(children.remove(0)),
        },
        Pattern::Exists { sort, variable, .. } => Pattern::Exists {
            sort: sort.clone(),
            variable: variable.clone(),
            body: Box::new(children.remove(0)),
        },
        Pattern::Forall { sort, variable, .. } => Pattern::Forall {
            sort: sort.clone(),
            variable: variable.clone(),
            body: Box::new(children.remove(0)),
        },
        Pattern::Mu { variable, .. } => Pattern::Mu {
            variable: variable.clone(),
            body: Box::new(children.remove(0)),
        },
        Pattern::Nu { variable, .. } => Pattern::Nu {
            variable: variable.clone(),
            body: Box::new(children.remove(0)),
        },
        Pattern::Implies { sort, .. } => {
            let (left, right) = pop_binary_children(&mut children, sort);
            Pattern::Implies { sort: sort.clone(), left, right }
        }
        Pattern::Iff { sort, .. } => {
            let (left, right) = pop_binary_children(&mut children, sort);
            Pattern::Iff { sort: sort.clone(), left, right }
        }
        Pattern::Rewrites { sort, .. } => {
            let (left, right) = pop_binary_children(&mut children, sort);
            Pattern::Rewrites { sort: sort.clone(), left, right }
        }
        Pattern::Equals { operand_sort, result_sort, .. } => {
            let (left, right) = pop_binary_children(&mut children, result_sort);
            Pattern::Equals {
                operand_sort: operand_sort.clone(),
                result_sort: result_sort.clone(),
                left,
                right,
            }
        }
        Pattern::In { operand_sort, result_sort, .. } => {
            let (left, right) = pop_binary_children(&mut children, result_sort);
            Pattern::In {
                operand_sort: operand_sort.clone(),
                result_sort: result_sort.clone(),
                left,
                right,
            }
        }
    }
}

// -----------------------------------------------------------------------------
// Declarations index, cell collections, and unit shapes
// -----------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct SymbolDeclInfo<'a> {
    name: &'a str,
    sort_vars: &'a [Identifier],
    arg_sorts: &'a [Sort],
    result_sort: &'a Sort,
    attributes: &'a Attributes,
}

struct Declarations<'a> {
    definition: &'a Definition,
    index: HashMap<&'a str, Option<SymbolDeclInfo<'a>>>,
    aliases: Aliases<'a>,
    subsorts: OnceLock<BTreeMap<&'a Sort, BTreeSet<&'a Sort>>>,
    subsort_scope: Option<BTreeSet<String>>,
}

impl<'a> Declarations<'a> {
    fn indexed(definition: &'a Definition) -> Self {
        let mut index = HashMap::new();
        for info in all_symbol_decls(definition) {
            index
                .entry(info.name)
                .and_modify(|entry| *entry = None)
                .or_insert(Some(info));
        }
        Self {
            definition,
            index,
            aliases: Aliases::declared_in(&definition.modules),
            subsorts: OnceLock::new(),
            subsort_scope: None,
        }
    }

    fn with_subsort_scope<S: Into<String>>(
        mut self,
        scope: impl IntoIterator<Item = S>,
    ) -> Self {
        self.subsort_scope = Some(scope.into_iter().map(Into::into).collect());
        self.subsorts = OnceLock::new();
        self
    }

    fn sole(&self, name: &str) -> Option<SymbolDeclInfo<'a>> {
        self.index.get(name).copied().flatten()
    }

    fn below(&self, sub: &Sort, sup: &Sort) -> bool {
        self.subsorts
            .get_or_init(|| subsort_closure(self.definition, self.subsort_scope.as_ref()))
            .get(sup)
            .is_some_and(|below| below.contains(sub))
    }

    /// Returns `true` iff `a` and `b` share any common lower sort `D` (including `D = a` or
    /// `D = b`, i.e., `a == b || a < b || b < a || exists D. D < a && D < b`).
    fn shares_lower_bound(&self, a: &Sort, b: &Sort) -> bool {
        if a == b || self.below(a, b) || self.below(b, a) {
            return true;
        }
        let map = self
            .subsorts
            .get_or_init(|| subsort_closure(self.definition, self.subsort_scope.as_ref()));
        match (map.get(a), map.get(b)) {
            (Some(below_a), Some(below_b)) => below_a.iter().any(|d| below_b.contains(d)),
            _ => false,
        }
    }
}

fn all_symbol_decls(definition: &Definition) -> impl Iterator<Item = SymbolDeclInfo<'_>> {
    definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDecl {
                symbol,
                sort_vars,
                arg_sorts,
                result_sort,
                attributes,
            }
            | Sentence::HookedSymbolDecl {
                symbol,
                sort_vars,
                arg_sorts,
                result_sort,
                attributes,
            } => Some(SymbolDeclInfo {
                name: symbol.as_str(),
                sort_vars,
                arg_sorts,
                result_sort,
                attributes,
            }),
            _ => None,
        })
}

fn subsort_closure<'d>(
    definition: &'d Definition,
    scope: Option<&BTreeSet<String>>,
) -> BTreeMap<&'d Sort, BTreeSet<&'d Sort>> {
    let mut written: BTreeMap<&Sort, BTreeSet<&Sort>> = BTreeMap::new();
    for sentence in definition
        .modules
        .iter()
        .filter(|module| scope.is_none_or(|s| s.contains(module.name.as_str())))
        .flat_map(|module| &module.sentences)
    {
        let Sentence::Axiom { attributes, .. } = sentence else {
            continue;
        };
        for pair in &attributes.0 {
            if let Some((sub, sup)) = subsort_pair_attr(pair) {
                written.entry(sup).or_default().insert(sub);
            }
        }
    }
    written
        .keys()
        .map(|&sup| {
            let mut seen = BTreeSet::new();
            let mut work: Vec<&Sort> = written[sup].iter().copied().collect();
            while let Some(sub) = work.pop() {
                if seen.insert(sub)
                    && let Some(next) = written.get(sub)
                {
                    work.extend(next.iter().copied());
                }
            }
            (sup, seen)
        })
        .collect()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CellCollectionHook {
    Set,
    Map,
    List,
}

struct CellCollectionParts<'a> {
    hook: CellCollectionHook,
    has_collection_cell: bool,
    element_arg_sorts: Option<&'a [Sort]>,
    has_matching_instance: bool,
}

impl<'a> CellCollectionParts<'a> {
    const fn passes(&self) -> bool {
        self.has_collection_cell && self.has_matching_instance
    }

    fn instance_sort(&self) -> Option<&'a Sort> {
        if !self.passes() {
            return None;
        }
        self.element_arg_sorts?.last()
    }
}

fn sort_is(sort: &Sort, name: &str) -> bool {
    matches!(sort, Sort::Actual { name: found, args } if found.as_str() == name && args.is_empty())
}

fn cell_collection_parts<'a>(
    definition: &'a Definition,
    name: &str,
) -> Option<CellCollectionParts<'a>> {
    let sort_attrs: Vec<&'a Attributes> = definition
        .modules
        .iter()
        .flat_map(|m| &m.sentences)
        .filter_map(|s| match s {
            Sentence::SortDecl {
                name: declared,
                attributes,
                ..
            }
            | Sentence::HookedSortDecl {
                name: declared,
                attributes,
                ..
            } if declared.as_str() == name => Some(attributes),
            _ => None,
        })
        .collect();
    let [attributes] = sort_attrs.as_slice() else {
        return None;
    };
    let hook = match hook_string(attributes)? {
        "SET.Set" => CellCollectionHook::Set,
        "MAP.Map" => CellCollectionHook::Map,
        "LIST.List" => CellCollectionHook::List,
        _ => return None,
    };
    let all_syms: Vec<SymbolDeclInfo<'a>> = all_symbol_decls(definition).collect();
    let cell_syms: Vec<SymbolDeclInfo<'a>> = all_syms
        .iter()
        .copied()
        .filter(|sym| has_bare(sym.attributes, CELL))
        .collect();
    let has_collection_cell = cell_syms
        .iter()
        .any(|cell| matches!(cell.arg_sorts, [arg] if sort_is(arg, name)));

    let named = element_symbol(attributes)
        .and_then(|elem_name| all_syms.iter().copied().find(|sym| sym.name == elem_name));
    let element = match named {
        Some(sym) if has_hook(sym.attributes) => Some(sym),
        _ => {
            let element_hook = match hook {
                CellCollectionHook::Set => "SET.element",
                CellCollectionHook::Map => "MAP.element",
                CellCollectionHook::List => "LIST.element",
            };
            let mut hooked = all_syms.iter().copied().filter(|sym| {
                hook_string(sym.attributes) == Some(element_hook)
                    && sort_is(sym.result_sort, name)
            });
            match (hooked.next(), hooked.next()) {
                (Some(one), None) => Some(one),
                _ => None,
            }
        }
    };
    let has_matching_instance = element.is_some_and(|elem| {
        cell_syms.iter().any(|cell| match (hook, elem.arg_sorts) {
            (CellCollectionHook::Set | CellCollectionHook::List, [instance]) => {
                instance == cell.result_sort
            }
            (CellCollectionHook::Map, [key, instance]) => {
                instance == cell.result_sort && cell.arg_sorts.first() == Some(key)
            }
            _ => false,
        })
    });
    Some(CellCollectionParts {
        hook,
        has_collection_cell,
        element_arg_sorts: element.map(|e| e.arg_sorts),
        has_matching_instance,
    })
}

fn library_set_sort(definition: &Definition, name: &str) -> bool {
    let sort_decls: Vec<(&[Identifier], &Attributes)> = definition
        .modules
        .iter()
        .flat_map(|m| &m.sentences)
        .filter_map(|s| match s {
            Sentence::SortDecl {
                name: declared,
                sort_vars,
                attributes,
            }
            | Sentence::HookedSortDecl {
                name: declared,
                sort_vars,
                attributes,
            } if declared.as_str() == name => Some((sort_vars.as_ref(), attributes)),
            _ => None,
        })
        .collect();
    let [(sort_vars, attributes)] = sort_decls.as_slice() else {
        return false;
    };
    if !sort_vars.is_empty() || hook_string(attributes) != Some("SET.Set") {
        return false;
    }
    let Some(elem_sym) = element_symbol(attributes) else {
        return false;
    };
    let elem_decls: Vec<SymbolDeclInfo<'_>> = all_symbol_decls(definition)
        .filter(|sym| sym.name == elem_sym)
        .collect();
    let [decl] = elem_decls.as_slice() else {
        return false;
    };
    decl.sort_vars.is_empty()
        && matches!(decl.arg_sorts, [only] if sort_is(only, "SortKItem"))
}

fn cell_collection_sort(definition: &Definition, name: &str) -> bool {
    cell_collection_parts(definition, name)
        .is_some_and(|parts| parts.hook != CellCollectionHook::List && parts.passes())
}

fn cell_collection_instance_sort<'a>(definition: &'a Definition, name: &str) -> Option<&'a Sort> {
    cell_collection_parts(definition, name)?.instance_sort()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UnitShape {
    NoUnit,
    Law,
    Void,
    Other,
}

fn unit_named(attribute: &Pattern) -> Option<&str> {
    let Pattern::Application {
        symbol,
        sort_args,
        args,
    } = attribute
    else {
        return None;
    };
    if symbol.as_str() != UNIT || !sort_args.is_empty() {
        return None;
    }
    match args.as_ref() {
        [
            Pattern::Application {
                symbol: e,
                sort_args: e_sorts,
                args: e_args,
            },
        ] if e_sorts.is_empty() && e_args.is_empty() => Some(e.as_str()),
        _ => None,
    }
}

fn has_unit(attributes: &Attributes) -> bool {
    attributes.0.iter().any(|attr| unit_named(attr).is_some())
}

fn unit_shape(declarations: &Declarations<'_>, symbol: &str) -> Option<UnitShape> {
    let decl = declarations.sole(symbol)?;
    let sort_params_empty = decl.sort_vars.is_empty();
    let units: Vec<&Pattern> = decl
        .attributes
        .0
        .iter()
        .filter(|attr| unit_named(attr).is_some())
        .collect();
    if units.is_empty() {
        return Some(UnitShape::NoUnit);
    }
    let named: Vec<&Pattern> = units
        .iter()
        .copied()
        .filter(|attr| unit_named(attr).is_none_or(|e| declarations.sole(e).is_some()))
        .collect();
    if named.is_empty() {
        return Some(UnitShape::Void);
    }
    if let ([attr], true) = (units.as_slice(), sort_params_empty)
        && decl.arg_sorts.len() == 2
        && decl.arg_sorts.iter().all(|s| s == decl.result_sort)
        && let Some(e) = unit_named(attr)
        && let Some(unit_decl) = declarations.sole(e)
        && unit_decl.sort_vars.is_empty()
        && unit_decl.arg_sorts.is_empty()
        && unit_decl.result_sort == decl.result_sort
    {
        return Some(UnitShape::Law);
    }
    let place = |arg: &Sort, sort: Option<&Sort>| {
        sort.is_none_or(|s| arg == s || declarations.below(s, arg))
    };
    let unit_sort = |attr: &Pattern| {
        unit_named(attr)
            .and_then(|e| declarations.sole(e))
            .filter(|u| u.sort_vars.is_empty() && u.arg_sorts.is_empty())
            .map(|u| u.result_sort)
    };
    let two_places = |unit: Option<&Sort>| {
        decl.arg_sorts.iter().enumerate().any(|(i, op_place)| {
            declarations.shares_lower_bound(op_place, decl.result_sort)
                && decl
                    .arg_sorts
                    .iter()
                    .enumerate()
                    .any(|(j, u_place)| i != j && place(u_place, unit))
        })
    };
    if sort_params_empty && !named.iter().any(|attr| two_places(unit_sort(attr))) {
        return Some(UnitShape::Void);
    }
    Some(UnitShape::Other)
}

// -----------------------------------------------------------------------------
// Errata, held-open, silence, and stated facts
// -----------------------------------------------------------------------------

/// A sentence together with its single alias expansion.
///
/// Every reader that consults the alias-expanded form of an axiom
/// (errata, held-open idempotence, parametric silence, variant facts)
/// shares this one expansion instead of re-expanding the written pattern.
/// The expansion is complete,
/// so the expanded form holds no alias application
/// and re-expanding it is the identity.
struct ReadAxiom<'s> {
    written: &'s Sentence,
    expanded: Option<Sentence>,
    stop: Option<Stop>,
}

impl<'s> ReadAxiom<'s> {
    fn read(declarations: &Declarations<'_>, written: &'s Sentence) -> Self {
        let mut read = Self {
            written,
            expanded: None,
            stop: None,
        };
        let Sentence::Axiom {
            sort_vars,
            pattern,
            attributes,
        } = written
        else {
            return read;
        };
        if declarations.aliases.is_empty() {
            return read;
        }
        match declarations.aliases.expand(pattern) {
            Expansion::Unchanged => {}
            Expansion::Expanded(expanded) => {
                read.expanded = Some(Sentence::Axiom {
                    sort_vars: sort_vars.clone(),
                    pattern: Box::new(normalize_idem_and_vacuous(&expanded)),
                    attributes: attributes.clone(),
                });
            }
            Expansion::Stops(stop) => read.stop = Some(stop),
        }
        read
    }

    fn reading(&self) -> &Sentence {
        self.expanded.as_ref().unwrap_or(self.written)
    }
}

fn matching_read(declarations: &Declarations<'_>, axiom: &ReadAxiom<'_>) -> Option<Erratum> {
    matching_written(declarations, axiom.reading())
}

fn matching_written(declarations: &Declarations<'_>, sentence: &Sentence) -> Option<Erratum> {
    if unit_no_confusion(declarations, sentence) {
        Some(Erratum::ConstructorUnitOverlap)
    } else if idempotent_set_concatenation(declarations, sentence) {
        Some(Erratum::SetConcatOverlap)
    } else if cell_collection_injection_no_junk(declarations, sentence) {
        Some(Erratum::CellCollectionNoJunk)
    } else {
        None
    }
}

fn idempotent_set_concatenation(declarations: &Declarations<'_>, sentence: &Sentence) -> bool {
    let def = declarations.definition;
    set_concatenation_idempotency(declarations, sentence).is_some_and(|result_name| {
        library_set_sort(def, result_name) && !cell_collection_sort(def, result_name)
    })
}

fn held_open(declarations: &Declarations<'_>, axiom: &ReadAxiom<'_>) -> Option<HeldOpen> {
    let def = declarations.definition;
    let name = set_concatenation_idempotency(declarations, axiom.reading())?;
    if cell_collection_parts(def, name)
        .is_some_and(|parts| parts.hook == CellCollectionHook::Set && parts.passes())
    {
        return Some(HeldOpen::CellSetIdempotence);
    }
    let is_library_set_concat =
        library_set_sort(def, name) && !cell_collection_sort(def, name);
    (!is_library_set_concat).then_some(HeldOpen::OtherSignatureIdempotence)
}

fn set_concatenation_idempotency<'d>(
    declarations: &Declarations<'d>,
    reading: &Sentence,
) -> Option<&'d str> {
    let Sentence::Axiom {
        sort_vars, pattern, ..
    } = reading
    else {
        return None;
    };
    let [result_param] = sort_vars.as_ref() else {
        return None;
    };
    let Pattern::Equals {
        operand_sort,
        result_sort: Sort::Variable(result_var),
        left,
        right,
    } = pattern.as_ref()
    else {
        return None;
    };
    if result_var != result_param {
        return None;
    }
    let (
        Pattern::Application {
            symbol,
            sort_args,
            args,
        },
        Pattern::ElementVariable {
            name: var_name,
            sort: var_sort,
        },
    ) = (left.as_ref(), right.as_ref())
    else {
        return None;
    };
    let [
        Pattern::ElementVariable {
            name: first_name,
            sort: first_sort,
        },
        Pattern::ElementVariable {
            name: second_name,
            sort: second_sort,
        },
    ] = args.as_ref()
    else {
        return None;
    };
    if first_name != var_name
        || first_sort != var_sort
        || second_name != var_name
        || second_sort != var_sort
        || var_sort != operand_sort.as_ref()
        || !sort_args.is_empty()
    {
        return None;
    }
    let decl = declarations.sole(symbol.as_str())?;
    if !decl.sort_vars.is_empty() || hook_string(decl.attributes) != Some("SET.concat")
    {
        return None;
    }
    let Sort::Actual {
        name: result_name,
        args: result_args,
    } = decl.result_sort
    else {
        return None;
    };
    result_args.is_empty().then_some(result_name.as_str())
}

fn cell_collection_injection_no_junk(declarations: &Declarations<'_>, sentence: &Sentence) -> bool {
    let Sentence::Axiom {
        sort_vars, pattern, ..
    } = sentence
    else {
        return false;
    };
    if !sort_vars.is_empty() {
        return false;
    }
    let Pattern::Or {
        sort: collection,
        args: disjuncts,
    } = pattern.as_ref()
    else {
        return false;
    };
    let [
        Pattern::Exists {
            sort: exists_sort,
            variable,
            body,
        },
        Pattern::Bottom { sort: bottom_sort },
    ] = disjuncts.as_ref()
    else {
        return false;
    };
    let Pattern::Application {
        symbol: injection,
        sort_args,
        args: injected,
    } = body.as_ref()
    else {
        return false;
    };
    let [
        Pattern::ElementVariable {
            name: arg_name,
            sort: arg_sort,
        },
    ] = injected.as_ref()
    else {
        return false;
    };
    let [instance, target] = sort_args.as_ref() else {
        return false;
    };
    if exists_sort != collection
        || bottom_sort != collection
        || target != collection
        || variable.kind != VariableKind::Element
        || arg_name != &variable.name
        || arg_sort != &variable.sort
        || variable.sort != *instance
    {
        return false;
    }
    let Sort::Actual {
        name: collection_name,
        args: collection_args,
    } = collection
    else {
        return false;
    };
    if !collection_args.is_empty() {
        return false;
    }
    let Some(decl) = declarations.sole(injection.as_str()) else {
        return false;
    };
    has_bare(decl.attributes, SORT_INJECTION)
        && cell_collection_instance_sort(declarations.definition, collection_name.as_str())
            == Some(instance)
}

fn unit_no_confusion(declarations: &Declarations<'_>, sentence: &Sentence) -> bool {
    unit_no_confusion_pattern(declarations, sentence).is_some_and(<[Identifier]>::is_empty)
}

fn unit_no_confusion_under_sort_parameters(
    declarations: &Declarations<'_>,
    axiom: &ReadAxiom<'_>,
) -> bool {
    unit_no_confusion_pattern(declarations, axiom.reading())
        .is_some_and(|params| !params.is_empty())
}

fn unit_no_confusion_pattern<'s>(
    declarations: &Declarations<'_>,
    sentence: &'s Sentence,
) -> Option<&'s [Identifier]> {
    let Sentence::Axiom {
        sort_vars, pattern, ..
    } = sentence
    else {
        return None;
    };
    unit_no_confusion_form(declarations, pattern).then_some(sort_vars.as_ref())
}

fn unit_no_confusion_form(declarations: &Declarations<'_>, pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Not { sort, arg } => {
            let Some((left, right)) = binary_and_at(arg, sort) else {
                return false;
            };
            let (Some((c, xs)), Some((d, ys))) =
                (applied_to_elem_vars(left), applied_to_elem_vars(right))
            else {
                return false;
            };
            pairwise_different_vars(xs.iter().chain(&ys).copied())
                && (carries_unit(declarations, c) || carries_unit(declarations, d))
        }
        Pattern::Implies { sort, left, right } => {
            let Some((first, second)) = binary_and_at(left, sort) else {
                return false;
            };
            let (Some((c, xs)), Some((c_again, ys))) =
                (applied_to_elem_vars(first), applied_to_elem_vars(second))
            else {
                return false;
            };
            let Pattern::Application {
                symbol: c_result,
                sort_args,
                args,
            } = right.as_ref()
            else {
                return false;
            };
            c == c_again
                && c == c_result.as_str()
                && sort_args.is_empty()
                && xs.len() == ys.len()
                && args.len() == xs.len()
                && args.iter().zip(xs.iter().zip(&ys)).all(|(arg, (x, y))| {
                    binary_and_at(arg, x.1).is_some_and(|(inner_x, inner_y)| {
                        as_elem_var(inner_x) == Some(*x) && as_elem_var(inner_y) == Some(*y)
                    })
                })
                && pairwise_different_vars(xs.iter().chain(&ys).copied())
                && carries_unit(declarations, c)
        }
        _ => false,
    }
}

fn binary_and_at<'a>(pattern: &'a Pattern, sort: &Sort) -> Option<(&'a Pattern, &'a Pattern)> {
    match pattern {
        Pattern::And {
            sort: and_sort,
            args,
        } if and_sort == sort => match args.as_ref() {
            [left, right] => Some((left, right)),
            _ => None,
        },
        _ => None,
    }
}

fn as_elem_var(pattern: &Pattern) -> Option<(&str, &Sort)> {
    match pattern {
        Pattern::ElementVariable { name, sort } => Some((name.as_str(), sort)),
        _ => None,
    }
}

fn applied_to_elem_vars(pattern: &Pattern) -> Option<(&str, Vec<(&str, &Sort)>)> {
    let Pattern::Application {
        symbol,
        sort_args,
        args,
    } = pattern
    else {
        return None;
    };
    if !sort_args.is_empty() {
        return None;
    }
    let vars = args.iter().map(as_elem_var).collect::<Option<Vec<_>>>()?;
    Some((symbol.as_str(), vars))
}

fn pairwise_different_vars<'a>(vars: impl Iterator<Item = (&'a str, &'a Sort)>) -> bool {
    let mut seen: Vec<(&str, &Sort)> = Vec::new();
    for var in vars {
        if seen.contains(&var) {
            return false;
        }
        seen.push(var);
    }
    true
}

fn carries_unit(declarations: &Declarations<'_>, symbol: &str) -> bool {
    let Some(decl) = declarations.sole(symbol) else {
        return false;
    };
    decl.sort_vars.is_empty()
        && unit_shape(declarations, symbol) != Some(UnitShape::Void)
        && has_unit(decl.attributes)
}

fn passed_silence(declarations: &Declarations<'_>, sentence: &Sentence) -> Option<Silence> {
    passed_silence_read(declarations, &ReadAxiom::read(declarations, sentence))
}

fn passed_silence_read(declarations: &Declarations<'_>, axiom: &ReadAxiom<'_>) -> Option<Silence> {
    (!is_claim(axiom.written.attributes())
        && unit_no_confusion_under_sort_parameters(declarations, axiom))
    .then(Silence::unit_no_confusion_under_sort_parameters)
}

fn variant_fact(declarations: &Declarations<'_>, axiom: &ReadAxiom<'_>) -> Option<StatedFact> {
    passed_silence_read(declarations, axiom)?;
    let Sentence::Axiom {
        sort_vars, pattern, ..
    } = axiom.reading()
    else {
        return None;
    };
    stated_fact_form(declarations, sort_vars, pattern)
}

fn stated_fact_read(declarations: &Declarations<'_>, axiom: &ReadAxiom<'_>) -> Option<StatedFact> {
    let Sentence::Axiom {
        sort_vars, pattern, ..
    } = axiom.written
    else {
        return None;
    };
    let fact = stated_fact_form(declarations, sort_vars, pattern)?;
    if is_claim(axiom.written.attributes())
        || matching_read(declarations, axiom).is_some()
        || passed_silence_read(declarations, axiom).is_some()
    {
        return None;
    }
    Some(fact)
}

fn stated_fact_form(
    declarations: &Declarations<'_>,
    parameters: &[Identifier],
    pattern: &Pattern,
) -> Option<StatedFact> {
    match pattern {
        Pattern::Exists { variable, body, .. } => {
            one_value_form(declarations, parameters, variable, body).map(|(fact, _)| fact)
        }
        Pattern::Forall { .. } => {
            let mut binders = Vec::new();
            let mut inner = pattern;
            while let Pattern::Forall { variable, body, .. } = inner {
                binders.push(variable.as_ref());
                inner = body;
            }
            let Pattern::Exists { variable, body, .. } = inner else {
                return None;
            };
            let (fact, xs) = one_value_form(declarations, parameters, variable, body)?;
            let mut seen = BTreeSet::new();
            let all_ok = binders.iter().all(|b| {
                b.kind == VariableKind::Element
                    && xs.contains(&(b.name.as_str(), &b.sort))
                    && seen.insert(b.name.as_str())
            });
            all_ok.then_some(fact)
        }
        Pattern::Not { arg, .. } => {
            let [left, right] = two_conjuncts(arg)?;
            let (f, xs) = plain_application(declarations, left)?;
            let (g, ys) = plain_application(declarations, right)?;
            let mut seen = BTreeSet::new();
            (f != g && all_new_names(&mut seen, &xs) && all_new_names(&mut seen, &ys)).then(|| {
                StatedFact::Apart {
                    left: f.to_owned(),
                    right: g.to_owned(),
                }
            })
        }
        Pattern::Implies { left, right, .. } => {
            let [first, second] = two_conjuncts(left)?;
            let (f, xs) = plain_application(declarations, first)?;
            let (f_again, ys) = plain_application(declarations, second)?;
            let Pattern::Application {
                symbol,
                sort_args,
                args,
            } = right.as_ref()
            else {
                return None;
            };
            let mut seen = BTreeSet::new();
            let paired = args.len() == xs.len()
                && xs.len() == ys.len()
                && args.iter().zip(xs.iter().zip(&ys)).all(|(z, (x, y))| {
                    two_conjuncts(z).is_some_and(|[a, b]| {
                        let (a, b) = (as_elem_var(a), as_elem_var(b));
                        (a == Some(*x) && b == Some(*y)) || (a == Some(*y) && b == Some(*x))
                    })
                });
            (f == f_again
                && symbol.as_str() == f
                && sort_args.is_empty()
                && paired
                && all_new_names(&mut seen, &xs)
                && all_new_names(&mut seen, &ys))
            .then(|| StatedFact::OneWay {
                symbol: f.to_owned(),
            })
        }
        _ => None,
    }
}

fn one_value_form<'p>(
    declarations: &Declarations<'_>,
    parameters: &[Identifier],
    variable: &'p Variable,
    body: &'p Pattern,
) -> Option<(StatedFact, Vec<(&'p str, &'p Sort)>)> {
    if variable.kind != VariableKind::Element {
        return None;
    }
    let Pattern::Equals { left, right, .. } = body else {
        return None;
    };
    let bound_key = (variable.name.as_str(), &variable.sort);
    let application = if as_elem_var(left) == Some(bound_key) {
        right.as_ref()
    } else if as_elem_var(right) == Some(bound_key) {
        left.as_ref()
    } else {
        return None;
    };
    let (symbol, xs, instance) = if let Some((sym, args)) = plain_application(declarations, application)
    {
        (sym, args, None)
    } else {
        let inst = instance_application(declarations, parameters, application)?;
        (inst.symbol, inst.arguments, inst.instance)
    };
    let mut seen = BTreeSet::from([variable.name.as_str()]);
    all_new_names(&mut seen, &xs).then(|| {
        let fact = match instance {
            None => StatedFact::OneValue {
                symbol: symbol.to_owned(),
            },
            Some(sort_arguments) => StatedFact::OneValueAt {
                symbol: symbol.to_owned(),
                sort_arguments: sort_arguments.to_vec(),
            },
        };
        (fact, xs)
    })
}

fn parametric_one_way(declarations: &Declarations<'_>, axiom: &ReadAxiom<'_>) -> Option<String> {
    fn applied_head(p: &Pattern) -> Option<(&str, &[Sort])> {
        match p {
            Pattern::Application {
                symbol, sort_args, ..
            } => Some((symbol.as_str(), sort_args.as_ref())),
            _ => None,
        }
    }
    let sentence = axiom.written;
    let Sentence::Axiom {
        sort_vars, pattern, ..
    } = sentence
    else {
        return None;
    };
    let Pattern::Implies { left, right, .. } = pattern.as_ref() else {
        return None;
    };
    let [first, second] = two_conjuncts(left)?;
    let (f, instance) = applied_head(first)?;
    if applied_head(second)? != (f, instance) || applied_head(right)? != (f, instance) {
        return None;
    }
    let decl = declarations.sole(f)?;
    let mut distinct = BTreeSet::new();
    if decl.sort_vars.is_empty()
        || instance.len() != decl.sort_vars.len()
        || !instance.iter().all(|s| {
            matches!(s, Sort::Variable(name) if sort_vars.iter().any(|p| p == name) && distinct.insert(name.as_str()))
        })
    {
        return None;
    }
    let xs = element_arguments(first)?;
    let ys = element_arguments(second)?;
    let Pattern::Application { args, .. } = right.as_ref() else {
        return None;
    };
    let mut seen = BTreeSet::new();
    let paired = args.len() == xs.len()
        && xs.len() == ys.len()
        && args.iter().zip(xs.iter().zip(&ys)).all(|(z, (x, y))| {
            two_conjuncts(z).is_some_and(|[a, b]| {
                let (a, b) = (as_elem_var(a), as_elem_var(b));
                (a == Some(*x) && b == Some(*y)) || (a == Some(*y) && b == Some(*x))
            })
        });
    (paired
        && all_new_names(&mut seen, &xs)
        && all_new_names(&mut seen, &ys)
        && !is_claim(sentence.attributes())
        && matching_read(declarations, axiom).is_none())
    .then(|| f.to_owned())
}

fn element_arguments(pattern: &Pattern) -> Option<Vec<(&str, &Sort)>> {
    let Pattern::Application { args, .. } = pattern else {
        return None;
    };
    args.iter().map(as_elem_var).collect()
}

fn two_conjuncts(pattern: &Pattern) -> Option<[&Pattern; 2]> {
    match pattern {
        Pattern::And { args, .. } => match args.as_ref() {
            [left, right] => Some([left, right]),
            _ => None,
        },
        _ => None,
    }
}

fn plain_application<'p>(
    declarations: &Declarations<'_>,
    pattern: &'p Pattern,
) -> Option<(&'p str, Vec<(&'p str, &'p Sort)>)> {
    let Pattern::Application {
        symbol,
        sort_args,
        args,
    } = pattern
    else {
        return None;
    };
    let decl = declarations.sole(symbol.as_str())?;
    if !sort_args.is_empty() || !decl.sort_vars.is_empty() {
        return None;
    }
    let vars = args.iter().map(as_elem_var).collect::<Option<Vec<_>>>()?;
    Some((symbol.as_str(), vars))
}

struct InstanceApplication<'p> {
    symbol: &'p str,
    arguments: Vec<(&'p str, &'p Sort)>,
    instance: Option<&'p [Sort]>,
}

fn instance_application<'p>(
    declarations: &Declarations<'_>,
    parameters: &[Identifier],
    pattern: &'p Pattern,
) -> Option<InstanceApplication<'p>> {
    let Pattern::Application {
        symbol,
        sort_args,
        args,
    } = pattern
    else {
        return None;
    };
    let decl = declarations.sole(symbol.as_str())?;
    if decl.sort_vars.is_empty()
        || sort_args.len() != decl.sort_vars.len()
        || !sort_args.iter().all(|s| variables_declared(s, parameters))
    {
        return None;
    }
    let mut seen_sort_vars = BTreeSet::new();
    let every_instance = sort_args.iter().all(|s| match s {
        Sort::Variable(name) => seen_sort_vars.insert(name.as_str()),
        Sort::Actual { .. } => false,
    });
    let instance = (!every_instance).then_some(sort_args.as_ref());
    let vars = args.iter().map(as_elem_var).collect::<Option<Vec<_>>>()?;
    Some(InstanceApplication {
        symbol: symbol.as_str(),
        arguments: vars,
        instance,
    })
}

fn all_new_names<'v>(seen: &mut BTreeSet<&'v str>, vars: &[(&'v str, &'v Sort)]) -> bool {
    vars.iter().all(|(name, _)| seen.insert(*name))
}

/// Stated no-confusion pairs, keyed by the lesser symbol of each canonically ordered pair.
#[derive(Clone, Default)]
struct ApartIndex {
    by_lower: BTreeMap<String, BTreeSet<String>>,
}

impl ApartIndex {
    fn insert(&mut self, left: String, right: String) {
        let (lower, upper) = if left <= right {
            (left, right)
        } else {
            (right, left)
        };
        self.by_lower.entry(lower).or_default().insert(upper);
    }

    fn contains(&self, f: &str, g: &str) -> bool {
        let (lower, upper) = if f <= g { (f, g) } else { (g, f) };
        self.by_lower
            .get(lower)
            .is_some_and(|uppers| uppers.contains(upper))
    }
}

#[derive(Clone, Default)]
struct StatedFacts {
    one_value: BTreeSet<String>,
    one_value_at: BTreeMap<String, BTreeSet<Vec<Sort>>>,
    apart: ApartIndex,
    one_way: BTreeSet<String>,
    nullary: BTreeSet<String>,
}

impl StatedFacts {
    fn one_value(&self, symbol: &str) -> bool {
        self.one_value.contains(symbol)
    }

    fn has_one_value_instances(&self, symbol: &str) -> bool {
        self.one_value_at
            .get(symbol)
            .is_some_and(|set| !set.is_empty())
    }

    fn apart(&self, f: &str, g: &str) -> bool {
        self.apart.contains(f, g)
    }

    fn one_way(&self, symbol: &str) -> bool {
        self.one_way.contains(symbol) || self.nullary.contains(symbol)
    }

    fn record(&mut self, fact: StatedFact) {
        match fact {
            StatedFact::OneValue { symbol } => {
                self.one_value.insert(symbol);
            }
            StatedFact::OneValueAt {
                symbol,
                sort_arguments,
            } => {
                self.one_value_at
                    .entry(symbol)
                    .or_default()
                    .insert(sort_arguments);
            }
            StatedFact::Apart { left, right } => self.apart.insert(left, right),
            StatedFact::OneWay { symbol } => {
                self.one_way.insert(symbol);
            }
        }
    }
}

fn collect_stated_facts<'m>(
    declarations: &Declarations<'_>,
    modules: impl IntoIterator<Item = &'m Module>,
) -> StatedFacts {
    let mut facts = StatedFacts::default();
    for module in modules {
        for sentence in &module.sentences {
            match sentence {
                Sentence::SymbolDecl {
                    symbol,
                    sort_vars,
                    arg_sorts,
                    ..
                }
                | Sentence::HookedSymbolDecl {
                    symbol,
                    sort_vars,
                    arg_sorts,
                    ..
                } if arg_sorts.is_empty()
                    && sort_vars.is_empty()
                    && declarations.sole(symbol.as_str()).is_some() =>
                {
                    facts.nullary.insert(symbol.as_str().to_owned());
                }
                _ => {
                    if let Some(fact) =
                        stated_fact_read(declarations, &ReadAxiom::read(declarations, sentence))
                    {
                        facts.record(fact);
                    }
                }
            }
        }
    }
    facts
}

// -----------------------------------------------------------------------------
// Boundary checker helpers
// -----------------------------------------------------------------------------

fn import_closure<'d>(
    definition: &'d Definition,
    main_module: &str,
    unjudged: &mut Vec<BoundaryReason>,
) -> Vec<&'d Module> {
    let by_name: BTreeMap<&str, &Module> = definition
        .modules
        .iter()
        .map(|module| (module.name.as_str(), module))
        .collect();
    let Some(&main) = by_name.get(main_module) else {
        unjudged.push(BoundaryReason {
            module: main_module.to_owned(),
            sentence: None,
            clause: BoundaryClause::MainModuleAbsent,
            symbols: Vec::new(),
        });
        return Vec::new();
    };
    let mut reached = BTreeSet::from([main.name.as_str()]);
    let mut pending = vec![main];
    while let Some(module) = pending.pop() {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Import { module: target, .. } = sentence else {
                continue;
            };
            match by_name.get(target.as_str()) {
                Some(&imported) => {
                    if reached.insert(target.as_str()) {
                        pending.push(imported);
                    }
                }
                None => unjudged.push(BoundaryReason {
                    module: module.name.as_str().to_owned(),
                    sentence: Some(index),
                    clause: BoundaryClause::ImportAbsent,
                    symbols: vec![target.as_str().to_owned()],
                }),
            }
        }
    }
    definition
        .modules
        .iter()
        .filter(|module| reached.contains(module.name.as_str()))
        .collect()
}

struct SpineEquation<'a> {
    premises: Vec<&'a Pattern>,
    left: &'a Pattern,
    right: &'a Pattern,
}

fn spine_equations(pattern: &Pattern) -> Vec<(&Pattern, &Pattern)> {
    let mut equations = Vec::new();
    let mut work = vec![pattern];
    while let Some(node) = work.pop() {
        match node {
            Pattern::And { args, .. } => work.extend(args.iter().rev()),
            Pattern::Implies { right, .. } => work.push(right),
            Pattern::Equals { left, right, .. } => equations.push((left.as_ref(), right.as_ref())),
            _ => {}
        }
    }
    equations
}

fn spine_equations_with_premises(pattern: &Pattern) -> Vec<SpineEquation<'_>> {
    let mut equations = Vec::new();
    let mut work: Vec<(Vec<&Pattern>, &Pattern)> = vec![(Vec::new(), pattern)];
    while let Some((premises, node)) = work.pop() {
        match node {
            Pattern::And { args, .. } => {
                for arg in args.iter().rev() {
                    work.push((premises.clone(), arg));
                }
            }
            Pattern::Implies { left, right, .. } => {
                let mut next = premises;
                next.push(left.as_ref());
                work.push((next, right.as_ref()));
            }
            Pattern::Equals { left, right, .. } => equations.push(SpineEquation {
                premises,
                left: left.as_ref(),
                right: right.as_ref(),
            }),
            _ => {}
        }
    }
    equations
}

fn strip_and_top(mut pattern: &Pattern) -> &Pattern {
    loop {
        match pattern {
            Pattern::And { args, .. } => {
                let mut rest = args.iter().filter(|op| !matches!(op, Pattern::Top { .. }));
                match (rest.next(), rest.next()) {
                    (Some(only), None) if args.len() > 1 => pattern = only,
                    _ => return pattern,
                }
            }
            _ => return pattern,
        }
    }
}

/// Direct element-variable argument names of an application (`varNames` in `kore-theory.k`).
fn app_arg_var_names(pattern: &Pattern) -> Option<BTreeSet<&str>> {
    let Pattern::Application { args, .. } = strip_and_top(pattern) else {
        return None;
    };
    let mut vars = BTreeSet::new();
    for arg in args {
        if let Pattern::ElementVariable { name, .. } = arg {
            vars.insert(name.as_str());
        }
    }
    Some(vars)
}

/// Matches `anyBindsIn` in `kore-theory.k`: every `\in` conjunct in `premise` has a bare element
/// variable operand (in either order) whose name is in `arg_vars`.
fn premise_binds_vars(premise: &Pattern, arg_vars: &BTreeSet<&str>) -> bool {
    let mut work = vec![premise];
    while let Some(node) = work.pop() {
        match node {
            Pattern::And { args, .. } => work.extend(args.iter()),
            Pattern::In { left, right, .. } => {
                let is_bound_var = |p: &Pattern| {
                    matches!(
                        p,
                        Pattern::ElementVariable { name, .. } if arg_vars.contains(name.as_str())
                    )
                };
                if !(is_bound_var(left) || is_bound_var(right)) {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

/// Matches `anyBinds` in `kore-theory.k`: `side` is an application (after stripping `\and(_, \top)`)
/// whose direct element-variable arguments bind every `\in` conjunct of `premises`.
fn any_premise_binds_side(premises: &[&Pattern], side: &Pattern) -> bool {
    let Some(arg_vars) = app_arg_var_names(side) else {
        return false;
    };
    premises.iter().all(|p| premise_binds_vars(p, &arg_vars))
}

fn any_key_head(pattern: &Pattern) -> Option<&str> {
    match strip_and_top(pattern) {
        Pattern::Application {
            symbol, sort_args, ..
        } if sort_args.is_empty() => Some(symbol.as_str()),
        _ => None,
    }
}

enum AnyMatch<'a> {
    /// Premise binds exactly one side (its matched side); t818's key is that side's head.
    BoundSide {
        matched: &'a Pattern,
        other: &'a Pattern,
        key: Option<&'a str>,
    },
    /// No single side bound (neither or both bound), and both sides share one head symbol.
    SharedHead {
        head: &'a str,
        left: &'a Pattern,
        right: &'a Pattern,
        key: Option<&'a str>,
    },
    /// No single side bound and sides do not share one head -> no t818 key.
    NoKey {
        left: &'a Pattern,
        right: &'a Pattern,
    },
}

/// Applies ruling ANYKEY (`kore-theory.k`: `anyConclBy`, `anyOneHead`, `anyBinds`):
/// - Exactly one side bound by the premise -> key is that matched side's head.
/// - Neither or both sides bound -> key is the shared head when both sides have the same head;
///   otherwise no key.
fn any_match<'a>(eq: &SpineEquation<'a>) -> AnyMatch<'a> {
    let binds_left = any_premise_binds_side(&eq.premises, eq.left);
    let binds_right = any_premise_binds_side(&eq.premises, eq.right);
    match (binds_left, binds_right) {
        (true, false) => AnyMatch::BoundSide {
            matched: eq.left,
            other: eq.right,
            key: any_key_head(eq.left),
        },
        (false, true) => AnyMatch::BoundSide {
            matched: eq.right,
            other: eq.left,
            key: any_key_head(eq.right),
        },
        _ => match (head_symbol(eq.left), head_symbol(eq.right)) {
            (Some(hl), Some(hr)) if hl == hr => AnyMatch::SharedHead {
                head: hl,
                left: eq.left,
                right: eq.right,
                key: any_key_head(eq.left).filter(|k| any_key_head(eq.right) == Some(*k)),
            },
            _ => AnyMatch::NoKey {
                left: eq.left,
                right: eq.right,
            },
        },
    }
}

fn spine_leaves(pattern: &Pattern) -> Vec<&Pattern> {
    let mut leaves = Vec::new();
    let mut work = vec![pattern];
    while let Some(node) = work.pop() {
        match node {
            Pattern::And { args, .. } => work.extend(args.iter().rev()),
            Pattern::Implies { right, .. } => work.push(right),
            other => leaves.push(other),
        }
    }
    leaves
}

/// Classifies every spine conjunct of a non-rewrite axiom.
///
/// A sentence is read only when it has at least one read `\equals` conjunct (whose LHS head is a
/// function, marked constructor, or anywhere symbol) and every other spine conjunct is either a
/// read `\equals` or a `\top` tautology. Any other conjunct (for example `\ceil`, `\bottom`, or
/// an unmarked-head `\equals`) marks the sentence unread.
fn classify_spine_unread(
    pattern: &Pattern,
    function: &BTreeSet<&str>,
    marked_constructor: &BTreeSet<&str>,
    anywhere: &BTreeSet<&str>,
) -> Option<String> {
    let mut has_read_equation = false;
    let mut first_unread: Option<String> = None;
    let top = connective_name(pattern);

    for leaf in spine_leaves(pattern) {
        match leaf {
            Pattern::Top { .. } => {}
            Pattern::Equals { left, right, .. } => {
                if head_symbol(left).is_some_and(|h| {
                    function.contains(h) || marked_constructor.contains(h) || anywhere.contains(h)
                }) || head_symbol(right).is_some_and(|h| anywhere.contains(h))
                {
                    has_read_equation = true;
                } else if head_symbol(left).is_some() {
                    first_unread.get_or_insert_with(|| "unmarked-equation".to_owned());
                } else {
                    first_unread.get_or_insert_with(|| {
                        format!("{top}>equals({})", connective_name(left))
                    });
                }
            }
            _ => {
                first_unread.get_or_insert_with(|| top.to_owned());
            }
        }
    }

    if let Some(form) = first_unread {
        Some(form)
    } else if has_read_equation {
        None
    } else {
        Some(unread_form(pattern))
    }
}

fn head_symbol(pattern: &Pattern) -> Option<&str> {
    let mut cur = pattern;
    loop {
        match cur {
            Pattern::Application { symbol, .. } => return Some(symbol.as_str()),
            Pattern::And { args, .. } => {
                let mut rest = args.iter().filter(|op| !matches!(op, Pattern::Top { .. }));
                match (rest.next(), rest.next()) {
                    (Some(only), None) if args.len() > 1 => cur = only,
                    _ => return None,
                }
            }
            _ => return None,
        }
    }
}

fn bare_variable(pattern: &Pattern) -> bool {
    let mut cur = pattern;
    loop {
        match cur {
            Pattern::ElementVariable { .. } => return true,
            Pattern::And { args, .. } => {
                let mut rest = args.iter().filter(|op| !matches!(op, Pattern::Top { .. }));
                match (rest.next(), rest.next()) {
                    (Some(only), None) if args.len() > 1 => cur = only,
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Generator {
    Symbol(String),
    Injection(Sort),
}

enum NoJunk {
    Listed(BTreeSet<Generator>),
    Vacuous,
}

fn no_junk_of<'s>(
    declarations: &Declarations<'_>,
    sentence: &'s Sentence,
    collapsed_or_sort: Option<&'s Sort>,
) -> Option<(&'s Sort, NoJunk)> {
    let Sentence::Axiom {
        sort_vars, pattern, ..
    } = sentence
    else {
        return None;
    };
    let (sort, disjuncts): (&Sort, &[Pattern]) = match pattern.as_ref() {
        Pattern::Or { sort, args } => (sort, args.as_ref()),
        other => (collapsed_or_sort?, std::slice::from_ref(other)),
    };
    if !sort_vars.is_empty() || !matches!(sort, Sort::Actual { .. }) {
        return None;
    }
    let mut generators = BTreeSet::new();
    let mut vacuous = false;
    for disjunct in disjuncts {
        match disjunct {
            Pattern::Bottom { sort: at } if at == sort => {}
            Pattern::Top { sort: at } if at == sort => vacuous = true,
            _ => {
                generators.insert(no_junk_generator(declarations, sort, disjunct)?);
            }
        }
    }
    Some((
        sort,
        if vacuous {
            NoJunk::Vacuous
        } else {
            NoJunk::Listed(generators)
        },
    ))
}

fn no_junk_generator(
    declarations: &Declarations<'_>,
    sort: &Sort,
    disjunct: &Pattern,
) -> Option<Generator> {
    let mut bound = BTreeSet::new();
    let mut node = disjunct;
    while let Pattern::Exists {
        sort: at,
        variable,
        body,
    } = node
    {
        if at != sort
            || variable.kind != VariableKind::Element
            || !bound.insert(variable.name.as_str())
        {
            return None;
        }
        node = body;
    }
    let Pattern::Application {
        symbol,
        sort_args,
        args,
    } = node
    else {
        return None;
    };
    let mut used = BTreeSet::new();
    let exact = args.len() == bound.len()
        && args.iter().all(|arg| {
            matches!(arg, Pattern::ElementVariable { name, .. }
                if bound.contains(name.as_str()) && used.insert(name.as_str()))
        });
    if !exact {
        return None;
    }
    let decl = declarations.sole(symbol.as_str())?;
    match sort_args.as_ref() {
        [] if decl.sort_vars.is_empty() && decl.result_sort == sort => {
            Some(Generator::Symbol(symbol.as_str().to_owned()))
        }
        [sub, target] if target == sort && has_bare(decl.attributes, SORT_INJECTION) => {
            Some(Generator::Injection(sub.clone()))
        }
        _ => None,
    }
}

fn is_carrier_bound(sort_vars: &[Identifier], pattern: &Pattern) -> bool {
    let Pattern::Forall {
        sort: outer_sort, ..
    } = pattern
    else {
        return false;
    };
    if !variables_declared(outer_sort, sort_vars) {
        return false;
    }
    let mut domain_sort: Option<&Sort> = None;
    let mut binder_index: BTreeMap<&str, usize> = BTreeMap::new();
    let mut body = pattern;
    while let Pattern::Forall {
        sort,
        variable,
        body: inner,
    } = body
    {
        if sort != outer_sort || variable.kind != VariableKind::Element {
            return false;
        }
        match domain_sort {
            None => {
                if !concrete_sort(&variable.sort) {
                    return false;
                }
                domain_sort = Some(&variable.sort);
            }
            Some(expected) if expected != &variable.sort => return false,
            Some(_) => {}
        }
        let next_idx = binder_index.len();
        if binder_index
            .insert(variable.name.as_str(), next_idx)
            .is_some()
        {
            return false;
        }
        body = inner;
    }
    let Some(domain_sort) = domain_sort else {
        return false;
    };
    let count = binder_index.len();
    if count < 2 {
        return false;
    }
    let Some(expected_pairs) = count.checked_mul(count - 1).map(|n| n / 2) else {
        return false;
    };

    let mut seen_pairs: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut work = vec![body];
    while let Some(node) = work.pop() {
        match node {
            Pattern::Or { sort, args } if sort == outer_sort => {
                work.extend(args.iter());
            }
            Pattern::Equals {
                operand_sort,
                result_sort,
                left,
                right,
            }
            | Pattern::In {
                operand_sort,
                result_sort,
                left,
                right,
            } if operand_sort.as_ref() == domain_sort && result_sort == outer_sort => {
                let (Some((lx, lsort)), Some((rx, rsort))) =
                    (as_elem_var(left), as_elem_var(right))
                else {
                    return false;
                };
                if lsort != domain_sort || rsort != domain_sort {
                    return false;
                }
                let (Some(&li), Some(&ri)) = (binder_index.get(lx), binder_index.get(rx)) else {
                    return false;
                };
                if li == ri {
                    return false;
                }
                let pair = if li < ri { (li, ri) } else { (ri, li) };
                if !seen_pairs.insert(pair) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    seen_pairs.len() == expected_pairs
}

fn unread_form(pattern: &Pattern) -> String {
    let top = connective_name(pattern);
    let mut work = vec![pattern];
    while let Some(node) = work.pop() {
        match node {
            Pattern::And { args, .. } => work.extend(args.iter().rev()),
            Pattern::Implies { right, .. } => work.push(right),
            Pattern::Equals { left, .. } => {
                return format!("{top}>equals({})", connective_name(left));
            }
            _ => {}
        }
    }
    top.to_owned()
}

const fn connective_name(pattern: &Pattern) -> &'static str {
    match pattern {
        Pattern::StringLiteral(_) => "string",
        Pattern::ElementVariable { .. } | Pattern::SetVariable { .. } => "variable",
        Pattern::Application { .. }
        | Pattern::LeftAssoc { .. }
        | Pattern::RightAssoc { .. } => "application",
        Pattern::Top { .. } => "top",
        Pattern::Bottom { .. } => "bottom",
        Pattern::And { .. } => "and",
        Pattern::Or { .. } => "or",
        Pattern::Not { .. } => "not",
        Pattern::Next { .. } => "next",
        Pattern::Implies { .. } => "implies",
        Pattern::Iff { .. } => "iff",
        Pattern::Rewrites { .. } => "rewrites",
        Pattern::Exists { .. } => "exists",
        Pattern::Forall { .. } => "forall",
        Pattern::Mu { .. } => "mu",
        Pattern::Nu { .. } => "nu",
        Pattern::Ceil { .. } => "ceil",
        Pattern::Floor { .. } => "floor",
        Pattern::Equals { .. } => "equals",
        Pattern::In { .. } => "in",
        Pattern::DomainValue { .. } => "dv",
    }
}

fn overload_pair_attr(attr: &Pattern) -> Option<(&str, &str)> {
    let Pattern::Application {
        symbol,
        sort_args,
        args,
    } = attr
    else {
        return None;
    };
    if symbol.as_str() != SYMBOL_OVERLOAD || !sort_args.is_empty() {
        return None;
    }
    match args.as_ref() {
        [
            Pattern::Application {
                symbol: f,
                args: f_args,
                ..
            },
            Pattern::Application {
                symbol: g,
                args: g_args,
                ..
            },
        ] if f_args.is_empty() && g_args.is_empty() => Some((f.as_str(), g.as_str())),
        _ => None,
    }
}

fn overload_pair_bare_attr(attr: &Pattern) -> Option<(&str, &str)> {
    let Pattern::Application {
        symbol,
        sort_args,
        args,
    } = attr
    else {
        return None;
    };
    if symbol.as_str() != SYMBOL_OVERLOAD || !sort_args.is_empty() {
        return None;
    }
    match args.as_ref() {
        [
            Pattern::Application {
                symbol: f,
                sort_args: f_sorts,
                args: f_args,
            },
            Pattern::Application {
                symbol: g,
                sort_args: g_sorts,
                args: g_args,
            },
        ] if f_sorts.is_empty()
            && f_args.is_empty()
            && g_sorts.is_empty()
            && g_args.is_empty() =>
        {
            Some((f.as_str(), g.as_str()))
        }
        _ => None,
    }
}

fn overload_pair(attributes: &Attributes) -> Option<(&str, &str)> {
    attributes.0.iter().find_map(overload_pair_attr)
}

fn has_symbol_overload(attributes: &Attributes) -> bool {
    overload_pair(attributes).is_some()
}

fn overload_equation_declared<'d>(
    declared: impl Fn(&str) -> Option<(&'d [Sort], &'d Sort)>,
    overloading: &str,
    overloaded: &str,
) -> Option<(Vec<Identifier>, Pattern)> {
    let (f_args, f_sort) = declared(overloading)?;
    let (g_args, g_sort) = declared(overloaded)?;
    if f_args.len() != g_args.len() {
        return None;
    }
    let make_inj = |from: &Sort, to: &Sort, arg: Pattern| Pattern::Application {
        symbol: Identifier::new("inj"),
        sort_args: Box::new([from.clone(), to.clone()]),
        args: Box::new([arg]),
    };
    let left_args: Vec<Pattern> = f_args
        .iter()
        .zip(g_args)
        .enumerate()
        .map(|(pos, (f_arg, g_arg))| {
            let var = Pattern::ElementVariable {
                name: Identifier::new(format!("K{pos}")),
                sort: g_arg.clone(),
            };
            if f_arg == g_arg {
                var
            } else {
                make_inj(g_arg, f_arg, var)
            }
        })
        .collect();
    let right_args: Vec<Pattern> = g_args
        .iter()
        .enumerate()
        .map(|(pos, g_arg)| Pattern::ElementVariable {
            name: Identifier::new(format!("K{pos}")),
            sort: g_arg.clone(),
        })
        .collect();
    let applied = Pattern::Application {
        symbol: Identifier::new(overloaded),
        sort_args: Box::new([]),
        args: right_args.into_boxed_slice(),
    };
    let right = if f_sort == g_sort {
        applied
    } else {
        make_inj(g_sort, f_sort, applied)
    };
    Some((
        vec![Identifier::new("R")],
        Pattern::Equals {
            operand_sort: Box::new(f_sort.clone()),
            result_sort: Sort::variable("R"),
            left: Box::new(Pattern::Application {
                symbol: Identifier::new(overloading),
                sort_args: Box::new([]),
                args: left_args.into_boxed_slice(),
            }),
            right: Box::new(right),
        },
    ))
}

fn matches_equals_either_orientation(written: &Pattern, mut expected: Pattern) -> bool {
    let renamed_written = renamed_by_first_occurrence(written);
    if renamed_written == renamed_by_first_occurrence(&expected) {
        return true;
    }
    let Pattern::Equals { left, right, .. } = &mut expected else {
        return false;
    };
    std::mem::swap(left, right);
    renamed_written == renamed_by_first_occurrence(&expected)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum OverloadAxiom {
    Equation,
    Top,
    Unread,
}

struct Declared<'d> {
    module: &'d str,
    sentence: usize,
    name: &'d str,
    arity: usize,
    result_sort: &'d Sort,
    attributes: &'d Attributes,
}

fn is_function(declared: &Declared<'_>) -> bool {
    has_function(declared.attributes)
}

fn top_overload_family(attributes: &Attributes, symbols: &[Declared<'_>]) -> bool {
    let Some((f_name, g_name)) = attributes.0.iter().find_map(overload_pair_bare_attr) else {
        return false;
    };
    let member = |name: &str| {
        let mut found = symbols.iter().filter(|d| d.name == name);
        match (found.next(), found.next()) {
            (Some(d), None) if !has_not_constructor_mark(d.attributes) => Some(d),
            _ => None,
        }
    };
    match (member(f_name), member(g_name)) {
        (Some(f), Some(g)) => f.name != g.name && f.result_sort == g.result_sort,
        _ => false,
    }
}

fn family_root<'a>(family: &BTreeMap<&'a str, &'a str>, mut name: &'a str) -> &'a str {
    while let Some(&up) = family.get(name).filter(|&&up| up != name) {
        name = up;
    }
    name
}

struct SubsortRelation<'d> {
    lower: BTreeMap<&'d Sort, BTreeSet<&'d Sort>>,
}

impl<'d> SubsortRelation<'d> {
    fn closing(written_below: &BTreeMap<&'d Sort, BTreeSet<&'d Sort>>) -> Self {
        let mut lower = BTreeMap::new();
        for (&sup, subs) in written_below {
            let mut seen = BTreeSet::new();
            let mut work: Vec<&Sort> = subs.iter().copied().collect();
            while let Some(sub) = work.pop() {
                if seen.insert(sub)
                    && let Some(next) = written_below.get(sub)
                {
                    work.extend(next.iter().copied());
                }
            }
            lower.insert(sup, seen);
        }
        Self { lower }
    }

    fn holds(&self, sub: &Sort, sup: &Sort) -> bool {
        self.lower.get(sup).is_some_and(|below| below.contains(sub))
    }

    fn below<'r>(&'r self, sup: &Sort) -> impl Iterator<Item = &'d Sort> + 'r {
        self.lower.get(sup).into_iter().flatten().copied()
    }
}

enum SortMeet<'s> {
    Sort(&'s Sort),
    Empty,
    Open,
}

fn sort_meet<'s>(relation: &SubsortRelation<'_>, a: &'s Sort, b: &'s Sort) -> SortMeet<'s> {
    if a == b || relation.holds(a, b) {
        SortMeet::Sort(a)
    } else if relation.holds(b, a) {
        SortMeet::Sort(b)
    } else if relation.below(a).any(|lower| relation.holds(lower, b)) {
        SortMeet::Open
    } else {
        SortMeet::Empty
    }
}

fn meet_closed(relation: &SubsortRelation<'_>, members: &[(&Sort, &[Sort])]) -> bool {
    let tuples: Vec<Vec<&Sort>> = members
        .iter()
        .map(|(res, args)| std::iter::once(*res).chain(args.iter()).collect())
        .collect();
    let below_or_eq = |lower: &[&Sort], upper: &[&Sort]| {
        lower
            .iter()
            .zip(upper)
            .all(|(l, u)| l == u || relation.holds(l, u))
    };
    for (i, p) in tuples.iter().enumerate() {
        for q in &tuples[i + 1..] {
            if p.len() != q.len() {
                return false;
            }
            if p == q {
                if tuples.iter().any(|upper| upper != p && below_or_eq(p, upper)) {
                    return false;
                }
                continue;
            }
            let meets: Vec<SortMeet<'_>> = p
                .iter()
                .zip(q)
                .map(|(a, b)| sort_meet(relation, a, b))
                .collect();
            if meets.iter().any(|m| matches!(m, SortMeet::Empty)) {
                continue;
            }
            let Some(meet) = meets
                .iter()
                .map(|m| match m {
                    SortMeet::Sort(s) => Some(*s),
                    _ => None,
                })
                .collect::<Option<Vec<&Sort>>>()
            else {
                return false;
            };
            if !tuples.contains(&meet) {
                return false;
            }
        }
    }
    true
}

struct EquatedSite<'a> {
    module: &'a str,
    sentence: usize,
    symbol: &'a str,
}

fn equated_sites<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    marked: impl Fn(&str) -> bool,
    evaluated: impl Fn(&str) -> bool,
    exempt: impl Fn(&str, usize, usize) -> bool,
) -> Vec<EquatedSite<'a>> {
    let headed_eval = |op: &Pattern| {
        matches!(op, Pattern::Application { symbol, .. } if evaluated(symbol.as_str()))
    };
    let mut sites = Vec::new();
    for module in modules {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            for (ordinal, (left, right)) in spine_equations(pattern).into_iter().enumerate() {
                if exempt(module.name.as_str(), index, ordinal)
                    || headed_eval(left)
                    || headed_eval(right)
                {
                    continue;
                }
                for op in [left, right] {
                    let Pattern::Application { symbol, .. } = op else {
                        continue;
                    };
                    if marked(symbol.as_str()) {
                        sites.push(EquatedSite {
                            module: module.name.as_str(),
                            sentence: index,
                            symbol: symbol.as_str(),
                        });
                    }
                }
            }
        }
    }
    sites
}

fn subsort_pair_attr(attr: &Pattern) -> Option<(&Sort, &Sort)> {
    let Pattern::Application {
        symbol,
        sort_args,
        args,
    } = attr
    else {
        return None;
    };
    if symbol.as_str() != SUBSORT || !args.is_empty() {
        return None;
    }
    match sort_args.as_ref() {
        [sub, sup] => Some((sub, sup)),
        _ => None,
    }
}

fn subsort_pair(attributes: &Attributes) -> Option<(&Sort, &Sort)> {
    attributes.0.iter().find_map(subsort_pair_attr)
}

fn injection_one_value(
    injections: &BTreeSet<&str>,
    pattern: &Pattern,
    sub: &Sort,
    sup: &Sort,
) -> bool {
    let Pattern::Exists { variable, body, .. } = pattern else {
        return false;
    };
    let Pattern::Equals { left, right, .. } = body.as_ref() else {
        return false;
    };
    let bound = matches!(left.as_ref(), Pattern::ElementVariable { name, sort }
        if *name == variable.name && sort == sup && variable.sort == *sup);
    let applied = matches!(
        right.as_ref(),
        Pattern::Application { symbol, sort_args, args }
        if injections.contains(symbol.as_str())
            && sort_args.len() == 2
            && sort_args[0] == *sub
            && sort_args[1] == *sup
            && matches!(args.as_ref(), [Pattern::ElementVariable { sort, .. }] if sort == sub)
    );
    bound && applied
}

fn is_sort_k(sort: &Sort) -> bool {
    sort_is(sort, SORT_K)
}

fn injection_at(injection: &str, sub: &Sort, sup: &Sort) -> String {
    let mut out = String::new();
    let _ = write!(
        out,
        "{injection}{{{}, {}}}",
        sort_to_string(sub),
        sort_to_string(sup)
    );
    out
}

fn hooked_sorts(definition: &Definition) -> BTreeSet<&str> {
    definition
        .modules
        .iter()
        .flat_map(|m| &m.sentences)
        .filter_map(|s| match s {
            Sentence::HookedSortDecl { name, .. } => Some(name.as_str()),
            Sentence::SortDecl {
                name, attributes, ..
            } if has_hook(attributes) => Some(name.as_str()),
            _ => None,
        })
        .collect()
}

fn sort_is_hooked(hooked: &BTreeSet<&str>, sort: &Sort) -> bool {
    matches!(sort, Sort::Actual { name, .. } if hooked.contains(name.as_str()))
}

fn all_top(pattern: &Pattern) -> bool {
    let mut work = vec![pattern];
    while let Some(node) = work.pop() {
        match node {
            Pattern::Top { .. } => {}
            Pattern::And { args, .. } => work.extend(args.iter()),
            _ => return false,
        }
    }
    true
}

fn is_predicate(pattern: &Pattern) -> bool {
    let mut work = vec![pattern];
    while let Some(node) = work.pop() {
        match node {
            Pattern::Top { .. }
            | Pattern::Bottom { .. }
            | Pattern::Equals { .. }
            | Pattern::In { .. }
            | Pattern::Ceil { .. }
            | Pattern::Floor { .. } => {}
            Pattern::Not { arg, .. } => work.push(arg),
            Pattern::And { args, .. } | Pattern::Or { args, .. } => work.extend(args.iter()),
            Pattern::Implies { left, right, .. } | Pattern::Iff { left, right, .. } => {
                work.push(left);
                work.push(right);
            }
            Pattern::Exists { body, .. } | Pattern::Forall { body, .. } => work.push(body),
            _ => return false,
        }
    }
    true
}

fn one_valued_by_form(pattern: &Pattern) -> Result<(), &'static str> {
    match pattern {
        Pattern::ElementVariable { .. }
        | Pattern::DomainValue { .. }
        | Pattern::StringLiteral(_)
        | Pattern::Bottom { .. } => Ok(()),
        Pattern::SetVariable { .. } => Err("set-variable"),
        Pattern::Application { args, .. }
        | Pattern::LeftAssoc { args, .. }
        | Pattern::RightAssoc { args, .. } => args.iter().try_for_each(one_valued_by_form),
        Pattern::And { args, .. } => {
            let mut terms = args.iter().filter(|op| !is_predicate(op));
            let Some(first) = terms.next() else {
                return Err("top");
            };
            let first_res = one_valued_by_form(first);
            if first_res.is_ok() || terms.any(|t| one_valued_by_form(t).is_ok()) {
                Ok(())
            } else {
                first_res
            }
        }
        Pattern::Or { args, .. } if exclusive_alternatives(args) => Ok(()),
        other => Err(connective_name(other)),
    }
}

fn exclusive_alternatives(disjuncts: &[Pattern]) -> bool {
    let mut condition: Option<&Pattern> = None;
    let mut values: Vec<&Pattern> = Vec::new();
    for disjunct in disjuncts {
        let Pattern::And { args, .. } = disjunct else {
            return false;
        };
        let non_top: Vec<&Pattern> = args
            .iter()
            .filter(|op| !matches!(op, Pattern::Top { .. }))
            .collect();
        let [first, second] = non_top.as_slice() else {
            return false;
        };
        let (guard, term) = if is_predicate(first) {
            (first, second)
        } else {
            (second, first)
        };
        let Pattern::Equals { left, right, .. } = guard else {
            return false;
        };
        let ((value @ Pattern::DomainValue { .. }, tested)
        | (tested, value @ Pattern::DomainValue { .. })) = (left.as_ref(), right.as_ref())
        else {
            return false;
        };
        let is_bool = matches!(
            value,
            Pattern::DomainValue { sort, value }
                if sort_is(sort, SORT_BOOL) && matches!(value.as_str(), "true" | "false")
        );
        if !is_bool
            || one_valued_by_form(term).is_err()
            || one_valued_by_form(tested).is_err()
        {
            return false;
        }
        match condition {
            None => condition = Some(tested),
            Some(seen) if seen == tested => {}
            Some(_) => return false,
        }
        if values.contains(&value) {
            return false;
        }
        values.push(value);
    }
    !values.is_empty()
}

fn congruence_ruled(pattern: &Pattern, scope: &BTreeSet<&str>) -> bool {
    fn is_ruled_term(pattern: &Pattern, scope: &BTreeSet<&str>) -> bool {
        match pattern {
            Pattern::ElementVariable { .. } | Pattern::DomainValue { .. } => true,
            Pattern::Application {
                symbol,
                sort_args,
                args,
            } => {
                sort_args.is_empty()
                    && scope.contains(symbol.as_str())
                    && args.iter().all(|a| is_ruled_term(a, scope))
            }
            Pattern::And { args, .. } => {
                let mut rest = args.iter().filter(|op| !matches!(op, Pattern::Top { .. }));
                matches!((rest.next(), rest.next()), (Some(only), None) if is_ruled_term(only, scope))
            }
            _ => false,
        }
    }
    fn is_ruled_premise(pattern: &Pattern, scope: &BTreeSet<&str>) -> bool {
        match pattern {
            Pattern::Top { .. } => true,
            Pattern::And { args, .. } => args.iter().all(|op| is_ruled_premise(op, scope)),
            Pattern::In { left, right, .. } => {
                (matches!(left.as_ref(), Pattern::ElementVariable { .. })
                    && is_ruled_term(right, scope))
                    || (matches!(right.as_ref(), Pattern::ElementVariable { .. })
                        && is_ruled_term(left, scope))
            }
            _ => false,
        }
    }
    fn is_ruled_conclusion(pattern: &Pattern, scope: &BTreeSet<&str>) -> bool {
        match pattern {
            Pattern::Top { .. } => true,
            Pattern::And { args, .. } => args.iter().all(|op| is_ruled_conclusion(op, scope)),
            Pattern::Equals { left, right, .. } => {
                is_ruled_term(left, scope) && is_ruled_term(right, scope)
            }
            _ => false,
        }
    }
    match pattern {
        Pattern::Implies { left, right, .. } => {
            is_ruled_premise(left, scope) && is_ruled_conclusion(right, scope)
        }
        other => is_ruled_conclusion(other, scope),
    }
}

fn root_class<'a>(
    edges: &[(Option<&'a str>, Option<&'a str>)],
    root: &'a str,
) -> BTreeSet<&'a str> {
    let mut class = BTreeSet::from([root]);
    let mut work = vec![root];
    while let Some(name) = work.pop() {
        for &(left, right) in edges {
            let (Some(left), Some(right)) = (left, right) else {
                continue;
            };
            for (from, to) in [(left, right), (right, left)] {
                if from == name && class.insert(to) {
                    work.push(to);
                }
            }
        }
    }
    class
}

fn same_sort(symbols: &[Declared<'_>], f: &str, g: &str) -> bool {
    let sort_of = |name: &str| symbols.iter().find(|d| d.name == name).map(|d| d.result_sort);
    matches!((sort_of(f), sort_of(g)), (Some(a), Some(b)) if a == b)
}

fn argument_sorts_of<'d>(definition: &'d Definition, name: &str) -> Option<&'d [Sort]> {
    let mut found = all_symbol_decls(definition)
        .filter(|sym| sym.name == name)
        .map(|sym| sym.arg_sorts);
    let first = found.next()?;
    found.next().is_none().then_some(first)
}

/// Sentences, or single spine equations of a sentence, that the reading sets aside.
///
/// An equation is addressed by `(module, sentence, ordinal)`, where `ordinal` is its position in
/// [`spine_equations`] order. An anywhere equation in one conjunct of an `\and` axiom sets aside
/// that conjunct's ordinal only; it never exempts sibling conjuncts (Z2 §1.7).
#[derive(Default)]
struct SetAside<'d> {
    sentences: BTreeSet<(&'d str, usize)>,
    equations: BTreeMap<(&'d str, usize), BTreeSet<usize>>,
}

impl<'d> SetAside<'d> {
    fn insert(&mut self, position: (&'d str, usize)) {
        self.sentences.insert(position);
    }

    fn insert_equation(&mut self, position: (&'d str, usize), ordinal: usize) {
        self.equations.entry(position).or_default().insert(ordinal);
    }

    fn sentence(&self, module: &str, index: usize) -> bool {
        self.sentences.contains(&(module, index))
    }

    fn equation(&self, module: &str, index: usize, ordinal: usize) -> bool {
        self.sentence(module, index)
            || self
                .equations
                .get(&(module, index))
                .is_some_and(|ordinals| ordinals.contains(&ordinal))
    }
}

struct AnywhereScanState<'d> {
    function_same_head: BTreeSet<&'d str>,
    congruence_keyed: BTreeSet<&'d str>,
    anywhere_axioms: Vec<(&'d Pattern, bool)>,
    anywhere_sides: Vec<(Option<&'d str>, Option<&'d str>)>,
    anywhere_evaluated: BTreeSet<&'d str>,
    anywhere_heads: BTreeMap<(&'d str, usize), BTreeSet<&'d str>>,
    evaluated_everywhere: BTreeSet<&'d str>,
    same_head: BTreeSet<&'d str>,
}

#[expect(
    clippy::too_many_arguments,
    reason = "Helper keeps boundary_reading stack frame small while updating anywhere-axiom state"
)]
fn scan_anywhere_axiom<'d>(
    module_name: &'d str,
    index: usize,
    pattern: &'d Pattern,
    attributes: &'d Attributes,
    function: &BTreeSet<&'d str>,
    marked_constructor: &BTreeSet<&'d str>,
    anywhere: &BTreeSet<&'d str>,
    function_anywhere: &BTreeSet<&'d str>,
    set_aside: &mut SetAside<'d>,
    evaluations: &mut Vec<(&'d str, usize, &'d str, &'d Pattern)>,
    state: &mut AnywhereScanState<'d>,
    report: &mut KompileBoundaryReport,
) {
    let position = (module_name, index);
    let spine_eqs = spine_equations_with_premises(pattern);
    if has_bare(attributes, ANYWHERE) {
        for eq in &spine_eqs {
            let (hl, hr) = (head_symbol(eq.left), head_symbol(eq.right));
            if let Some(sym) = hl.filter(|h| function_anywhere.contains(h))
                && (hr == Some(sym) || bare_variable(eq.right))
            {
                state.function_same_head.insert(sym);
            }
            if let Some(sym) = hr.filter(|h| function_anywhere.contains(h))
                && bare_variable(eq.left)
            {
                state.function_same_head.insert(sym);
            }
        }
    }
    let mut matched_entries: Vec<(&'d str, &'d Pattern, Option<&'d str>, bool)> = Vec::new();
    let mut extra_evals: Vec<(&'d str, &'d Pattern)> = Vec::new();
    let mut eq_side_pairs: Vec<(Option<&'d str>, Option<&'d str>)> = Vec::new();
    let mut matched_ordinals: Vec<usize> = Vec::new();
    for (ordinal, eq) in spine_eqs.iter().enumerate() {
        // An equation whose LHS head is a function symbol is a kk:t12 function equation,
        // not a non-function anywhere equation.
        if head_symbol(eq.left).is_some_and(|h| function.contains(h)) {
            continue;
        }
        let before = matched_entries.len();
        match any_match(eq) {
            AnyMatch::BoundSide { matched, other, key } => {
                if let Some(sym) = head_symbol(matched).filter(|h| anywhere.contains(h)) {
                    let is_sh = head_symbol(other) == Some(sym) || bare_variable(other);
                    matched_entries.push((sym, other, key.filter(|&k| k == sym), is_sh));
                }
            }
            AnyMatch::SharedHead { head, left, right, key } => {
                if anywhere.contains(head) {
                    matched_entries.push((head, right, key.filter(|&k| k == head), true));
                    extra_evals.push((head, left));
                }
            }
            AnyMatch::NoKey { left, right } => {
                for (side, other) in [(left, right), (right, left)] {
                    if let Some(sym) = head_symbol(side).filter(|h| anywhere.contains(h)) {
                        matched_entries.push((sym, other, None, bare_variable(other)));
                    }
                }
            }
        }
        if matched_entries.len() > before {
            eq_side_pairs.push((head_symbol(eq.left), head_symbol(eq.right)));
            matched_ordinals.push(ordinal);
        }
    }
    if matched_entries.is_empty() {
        return;
    }
    if classify_spine_unread(pattern, function, marked_constructor, anywhere).is_none() {
        for ordinal in matched_ordinals {
            set_aside.insert_equation(position, ordinal);
        }
    }
    let unconditional = matches!(pattern, Pattern::Implies { left, .. } if all_top(left));
    let axiom_anywhere = has_bare(attributes, ANYWHERE);
    state.anywhere_axioms.push((pattern, axiom_anywhere));
    state.anywhere_sides.extend(eq_side_pairs);
    let mut repaired = false;
    for &(sym, other, t818_key, is_sh) in &matched_entries {
        if axiom_anywhere
            && let Some(key_sym) = t818_key
        {
            state.congruence_keyed.insert(key_sym);
        }
        state.anywhere_evaluated.insert(sym);
        state.anywhere_heads.entry(position).or_default().insert(sym);
        evaluations.push((module_name, index, sym, other));
        if unconditional {
            state.evaluated_everywhere.insert(sym);
        }
        if is_sh {
            state.same_head.insert(sym);
            repaired = true;
        }
    }
    for (sym, other) in extra_evals {
        evaluations.push((module_name, index, sym, other));
    }
    if repaired {
        let repair = RepairKind::SameHeadAnywhereInjective;
        report.repairs.push(BoundaryRepair {
            module: module_name.to_owned(),
            sentence: index,
            repair,
            entry: repair.id().to_owned(),
        });
    }
}

fn boundary_reading(definition: &Definition, main_module: &str) -> KompileBoundaryReport {
    let (normalized, norm_meta) = normalize_definition_for_boundary(definition);
    let definition = normalized.as_ref();
    let mut report = KompileBoundaryReport::default();
    let scope = import_closure(definition, main_module, &mut report.unjudged);
    report.scope = scope.iter().map(|m| m.name.as_str().to_owned()).collect();
    if scope.is_empty() {
        report.verdict = compute_verdict(&report.outside, &report.unjudged);
        return report;
    }
    let declarations = Box::new(
        Declarations::indexed(definition)
            .with_subsort_scope(scope.iter().map(|m| m.name.as_str().to_owned())),
    );
    let mut scan = Box::new(BoundaryScan::declared(
        definition,
        &scope,
        &declarations,
        &norm_meta,
        report,
    ));
    scan.classify_axioms();
    scan.judge()
}

type OverloadRecord<'d> = (&'d str, usize, &'d str, &'d str, OverloadAxiom);

/// State threaded through the passes of one boundary reading.
///
/// The passes run in a fixed order:
/// [`Self::declared`] collects symbols and stated facts,
/// [`Self::classify_axioms`] sets axioms aside or records them,
/// and [`Self::judge`] runs the cross-sentence checks and orders the report.
struct BoundaryScan<'s, 'd> {
    definition: &'d Definition,
    scope: &'s [&'d Module],
    declarations: &'s Declarations<'d>,
    norm_meta: &'s NormalizedAxiomMeta,
    symbols: Vec<Declared<'d>>,
    function: BTreeSet<&'d str>,
    marked_constructor: BTreeSet<&'d str>,
    anywhere: BTreeSet<&'d str>,
    function_anywhere: BTreeSet<&'d str>,
    facts: StatedFacts,
    set_aside: SetAside<'d>,
    overloads: Vec<OverloadRecord<'d>>,
    parametric_one_ways: BTreeSet<String>,
    no_junk: BTreeMap<&'s Sort, Vec<(&'d str, usize, NoJunk)>>,
    not_theory: BTreeSet<(&'d str, usize)>,
    evaluations: Vec<(&'d str, usize, &'d str, &'d Pattern)>,
    overload_edges: Vec<(Option<&'d str>, Option<&'d str>)>,
    any_state: AnywhereScanState<'d>,
    report: KompileBoundaryReport,
}

struct OverloadSummary<'d> {
    linked: BTreeSet<(&'d str, &'d str)>,
    arguments: BTreeSet<&'d str>,
    equation_members: BTreeSet<&'d str>,
    family: BTreeMap<&'d str, &'d str>,
}

struct ConstructorMarks<'s, 'd> {
    declarations: &'s Declarations<'d>,
    overload_arguments: &'s BTreeSet<&'d str>,
}

impl ConstructorMarks<'_, '_> {
    fn unit_shape_at(&self, declared: &Declared<'_>) -> Option<UnitShape> {
        if has_law_mark(declared.attributes) {
            return None;
        }
        unit_shape(self.declarations, declared.name)
    }

    fn unit_repaired(&self, declared: &Declared<'_>) -> bool {
        has_unit(declared.attributes)
            && !matches!(
                self.unit_shape_at(declared),
                Some(UnitShape::Void | UnitShape::Other)
            )
    }

    fn unit_open(&self, declared: &Declared<'_>) -> bool {
        matches!(self.unit_shape_at(declared), Some(UnitShape::Other))
    }

    fn has_constructor_no_confusion(&self, declared: &Declared<'_>) -> bool {
        has_bare(declared.attributes, CONSTRUCTOR)
            && !is_function(declared)
            && !self.overload_arguments.contains(declared.name)
            && !has_law_mark(declared.attributes)
            && !self.unit_repaired(declared)
            && !self.unit_open(declared)
    }
}

impl<'s, 'd> BoundaryScan<'s, 'd> {
    #[inline(never)]
    fn declared(
        definition: &'d Definition,
        scope: &'s [&'d Module],
        declarations: &'s Declarations<'d>,
        norm_meta: &'s NormalizedAxiomMeta,
        report: KompileBoundaryReport,
    ) -> Self {
        let mut symbols: Vec<Declared<'d>> = Vec::new();
        let mut function: BTreeSet<&'d str> = BTreeSet::new();
        for &module in scope {
            for (index, sentence) in module.sentences.iter().enumerate() {
                match sentence {
                    Sentence::HookedSymbolDecl { symbol, .. } => {
                        function.insert(symbol.as_str());
                    }
                    Sentence::SymbolDecl {
                        symbol,
                        arg_sorts,
                        result_sort,
                        attributes,
                        ..
                    } => {
                        if has_function(attributes) {
                            function.insert(symbol.as_str());
                        }
                        symbols.push(Declared {
                            module: module.name.as_str(),
                            sentence: index,
                            name: symbol.as_str(),
                            arity: arg_sorts.len(),
                            result_sort,
                            attributes,
                        });
                    }
                    _ => {}
                }
            }
        }
        let marked_constructor: BTreeSet<&'d str> = symbols
            .iter()
            .filter(|d| has_bare(d.attributes, CONSTRUCTOR) && !is_function(d))
            .map(|d| d.name)
            .collect();
        let anywhere: BTreeSet<&'d str> = symbols
            .iter()
            .filter(|d| has_bare(d.attributes, ANYWHERE) && !is_function(d))
            .map(|d| d.name)
            .collect();
        let function_anywhere: BTreeSet<&'d str> = symbols
            .iter()
            .filter(|d| has_bare(d.attributes, ANYWHERE) && is_function(d))
            .map(|d| d.name)
            .collect();
        let facts = collect_stated_facts(declarations, scope.iter().copied());
        Self {
            definition,
            scope,
            declarations,
            norm_meta,
            symbols,
            function,
            marked_constructor,
            anywhere,
            function_anywhere,
            facts,
            set_aside: SetAside::default(),
            overloads: Vec::new(),
            parametric_one_ways: BTreeSet::new(),
            no_junk: BTreeMap::new(),
            not_theory: BTreeSet::new(),
            evaluations: Vec::new(),
            overload_edges: Vec::new(),
            any_state: AnywhereScanState {
                function_same_head: BTreeSet::new(),
                congruence_keyed: BTreeSet::new(),
                anywhere_axioms: Vec::new(),
                anywhere_sides: Vec::new(),
                anywhere_evaluated: BTreeSet::new(),
                anywhere_heads: BTreeMap::new(),
                evaluated_everywhere: BTreeSet::new(),
                same_head: BTreeSet::new(),
            },
            report,
        }
    }

    #[inline(never)]
    fn classify_axioms(&mut self) {
        let scope = self.scope;
        for &module in scope {
            for (index, sentence) in module.sentences.iter().enumerate() {
                self.classify_axiom(module.name.as_str(), index, sentence);
            }
        }
    }

    #[inline(never)]
    fn classify_axiom(&mut self, module: &'d str, index: usize, sentence: &'d Sentence) {
        let Sentence::Axiom {
            sort_vars,
            pattern,
            attributes,
        } = sentence
        else {
            return;
        };
        let declarations = self.declarations;
        let norm_meta = self.norm_meta;
        let position = (module, index);
        if is_claim(attributes) {
            self.set_aside.insert(position);
            self.not_theory.insert(position);
            return;
        }
        let mut axiom = ReadAxiom::read(declarations, sentence);
        if let Some(stop) = axiom.stop.take() {
            self.report_alias_stop(module, index, stop);
        }
        if let Some(erratum) = matching_read(declarations, &axiom) {
            self.repair(position, RepairKind::Erratum(erratum));
        } else if let Some(held) = held_open(declarations, &axiom) {
            self.repair(position, RepairKind::HeldOpen(held));
        } else if let Some(fact) = variant_fact(declarations, &axiom) {
            self.record_variant_fact(position, fact);
        } else if stated_fact_read(declarations, &axiom).is_some() {
            self.set_aside.insert(position);
        } else if let Some(symbol) = parametric_one_way(declarations, &axiom) {
            self.parametric_one_ways.insert(symbol);
            self.set_aside.insert(position);
        } else if let Some((sort, stated)) = no_junk_of(
            declarations,
            sentence,
            norm_meta.collapsed_or_sort(module, index),
        ) {
            self.no_junk
                .entry(sort)
                .or_default()
                .push((module, index, stated));
            self.set_aside.insert(position);
        } else if has_symbol_overload(attributes) {
            self.classify_overload(position, sort_vars, pattern, attributes);
        } else if matches!(pattern.as_ref(), Pattern::Top { .. })
            || is_carrier_bound(sort_vars, pattern)
        {
            self.set_aside.insert(position);
        } else if !matches!(pattern.as_ref(), Pattern::Rewrites { .. })
            || norm_meta.is_promoted_rewrite(module, index)
        {
            scan_anywhere_axiom(
                module,
                index,
                pattern.as_ref(),
                attributes,
                &self.function,
                &self.marked_constructor,
                &self.anywhere,
                &self.function_anywhere,
                &mut self.set_aside,
                &mut self.evaluations,
                &mut self.any_state,
                &mut self.report,
            );
        }
    }

    fn report_alias_stop(&mut self, module: &str, index: usize, stop: Stop) {
        let (clause, symbols) = match stop {
            Stop::Recursive(alias) => (BoundaryClause::RecursiveAliasApplied, vec![alias]),
            Stop::Unread { alias, construct } => (
                BoundaryClause::AliasExpansionUnread,
                [alias, construct]
                    .into_iter()
                    .filter(|s| !s.is_empty())
                    .collect(),
            ),
        };
        let reason = BoundaryReason {
            module: module.to_owned(),
            sentence: Some(index),
            clause,
            symbols,
        };
        if reason.clause.is_outside() {
            self.report.outside.push(reason);
        } else {
            self.report.unjudged.push(reason);
        }
    }

    fn repair(&mut self, position: (&'d str, usize), repair: RepairKind) {
        let (module, index) = position;
        self.report.repairs.push(BoundaryRepair {
            module: module.to_owned(),
            sentence: index,
            repair,
            entry: repair.id().to_owned(),
        });
        self.set_aside.insert(position);
        self.not_theory.insert(position);
    }

    fn record_variant_fact(&mut self, position: (&'d str, usize), fact: StatedFact) {
        let declarations = self.declarations;
        let law = fact
            .symbols()
            .into_iter()
            .find(|sym| matches!(unit_shape(declarations, sym), Some(UnitShape::Law)));
        if let Some(sym) = law {
            self.report.unjudged.push(BoundaryReason {
                module: position.0.to_owned(),
                sentence: Some(position.1),
                clause: BoundaryClause::VariantBesideUnitLaw,
                symbols: vec![sym.to_owned()],
            });
        }
        self.facts.record(fact);
        self.set_aside.insert(position);
    }

    #[inline(never)]
    fn classify_overload(
        &mut self,
        position: (&'d str, usize),
        sort_vars: &[Identifier],
        pattern: &'d Pattern,
        attributes: &'d Attributes,
    ) {
        let declarations = self.declarations;
        let definition = self.definition;
        let single = attributes
            .0
            .iter()
            .filter(|attr| overload_pair_attr(attr).is_some())
            .count()
            == 1;
        let pair = overload_pair(attributes).filter(|_| single);
        let is_equation = pair.is_some_and(|(f, g)| {
            let declared_fn = |name: &str| {
                declarations.sole(name).and_then(|decl| {
                    if !decl.sort_vars.is_empty() {
                        return None;
                    }
                    argument_sorts_of(definition, name).map(|sorts| (sorts, decl.result_sort))
                })
            };
            overload_equation_declared(declared_fn, f, g).is_some_and(|(params, equation)| {
                sort_vars == params.as_slice()
                    && matches_equals_either_orientation(pattern, equation)
            })
        });
        let is_top = single
            && !is_equation
            && matches!(pattern, Pattern::Top { .. })
            && top_overload_family(attributes, &self.symbols)
            && pair.is_some_and(|(f, g)| !self.function.contains(f) && !self.function.contains(g));
        let kind = if is_equation {
            OverloadAxiom::Equation
        } else if is_top {
            OverloadAxiom::Top
        } else {
            OverloadAxiom::Unread
        };
        if let Some((f, g)) = overload_pair(attributes) {
            self.overloads.push((position.0, position.1, f, g, kind));
        }
        if is_equation {
            for (left, right) in spine_equations(pattern) {
                self.overload_edges
                    .push((head_symbol(left), head_symbol(right)));
            }
        }
        if is_equation || is_top {
            self.set_aside.insert(position);
        }
    }

    #[inline(never)]
    fn judge(&mut self) -> KompileBoundaryReport {
        let overloads = self.overload_summary();
        let (unread_by_symbol, unread_positions) = second_pass_unread(
            self.scope,
            self.declarations,
            self.norm_meta,
            &self.set_aside,
            &self.function,
            &self.marked_constructor,
            &self.anywhere,
            &mut self.evaluations,
            &mut self.report,
        );
        self.report_overload_vs_no_confusion();
        let marks = ConstructorMarks {
            declarations: self.declarations,
            overload_arguments: &overloads.arguments,
        };
        let equated_members = self.report_equated_sites(&marks, &unread_positions);
        let subsort = collect_subsort_relation(
            self.scope,
            &self.symbols,
            &self.not_theory,
            &unread_positions,
            &mut self.report,
        );
        self.check_constructors(
            &overloads,
            &marks,
            &unread_by_symbol,
            &equated_members,
            &subsort,
        );
        self.finish()
    }

    #[inline(never)]
    fn overload_summary(&self) -> OverloadSummary<'d> {
        let equated = || {
            self.overloads
                .iter()
                .filter(|(_, _, _, _, kind)| *kind != OverloadAxiom::Top)
        };
        let linked = equated()
            .flat_map(|(_, _, f, g, _)| [(*f, *g), (*g, *f)])
            .collect();
        let arguments = self
            .overloads
            .iter()
            .flat_map(|(_, _, f, g, _)| [*f, *g])
            .collect();
        let equation_members = equated().flat_map(|(_, _, f, g, _)| [*f, *g]).collect();
        let mut family: BTreeMap<&'d str, &'d str> = BTreeMap::new();
        for &(_, _, f, g, _) in &self.overloads {
            let (rf, rg) = (family_root(&family, f), family_root(&family, g));
            family.entry(rf).or_insert(rf);
            family.insert(rg, rf);
        }
        OverloadSummary {
            linked,
            arguments,
            equation_members,
            family,
        }
    }

    fn report_overload_vs_no_confusion(&mut self) {
        for &(module, index, f, g, kind) in &self.overloads {
            if kind == OverloadAxiom::Equation && self.facts.apart(f, g) {
                self.report.outside.push(BoundaryReason {
                    module: module.to_owned(),
                    sentence: Some(index),
                    clause: BoundaryClause::OverloadVsNoConfusion,
                    symbols: vec![f.to_owned(), g.to_owned()],
                });
            }
        }
    }

    #[inline(never)]
    fn report_equated_sites(
        &mut self,
        marks: &ConstructorMarks<'_, 'd>,
        unread_positions: &BTreeSet<(&'d str, usize)>,
    ) -> BTreeSet<&'d str> {
        let equated_marked: BTreeSet<&str> = self
            .symbols
            .iter()
            .filter(|d| marks.has_constructor_no_confusion(d))
            .map(|d| d.name)
            .collect();
        let function_heads = &self.function;
        let any_state = &self.any_state;
        let set_aside = &self.set_aside;
        let evaluated = |name: &str| {
            function_heads.contains(name)
                || (any_state.anywhere_evaluated.contains(name) && !equated_marked.contains(name))
        };
        let sites = equated_sites(
            self.scope.iter().copied(),
            |name| equated_marked.contains(name),
            evaluated,
            |module, index, ordinal| {
                let marked_anywhere = any_state
                    .anywhere_heads
                    .get(&(module, index))
                    .is_some_and(|heads| heads.iter().any(|h| equated_marked.contains(h)));
                (set_aside.equation(module, index, ordinal) && !marked_anywhere)
                    || unread_positions.contains(&(module, index))
            },
        );
        for site in sites {
            self.report.outside.push(BoundaryReason {
                module: site.module.to_owned(),
                sentence: Some(site.sentence),
                clause: BoundaryClause::EquatedConstructor,
                symbols: vec![site.symbol.to_owned()],
            });
        }
        equated_sites(
            self.scope.iter().copied(),
            |name| marks.overload_arguments.contains(name),
            evaluated,
            |module, index, ordinal| {
                set_aside.equation(module, index, ordinal)
                    || unread_positions.contains(&(module, index))
            },
        )
        .into_iter()
        .map(|site| site.symbol)
        .collect()
    }

    #[inline(never)]
    fn check_constructors(
        &mut self,
        overloads: &OverloadSummary<'d>,
        marks: &ConstructorMarks<'_, 'd>,
        unread_by_symbol: &BTreeMap<&'d str, (&'d str, usize)>,
        equated_members: &BTreeSet<&'d str>,
        subsort: &SubsortScan<'d>,
    ) {
        let hooked_sort_set = hooked_sorts(self.definition);
        let any_state = &self.any_state;
        let anywhere = &self.anywhere;
        let constructor_like: Vec<&Declared<'d>> = self
            .symbols
            .iter()
            .filter(|d| {
                let not_ctor = is_function(d)
                    || any_state.anywhere_evaluated.contains(d.name)
                    || has_not_constructor_mark(d.attributes)
                    || (!has_bare(d.attributes, CONSTRUCTOR)
                        && !anywhere.contains(d.name)
                        && sort_is_hooked(&hooked_sort_set, d.result_sort));
                !not_ctor
            })
            .collect();
        let has_constructor_no_confusion =
            |d: &Declared<'_>| marks.has_constructor_no_confusion(d);
        check_constructor_like_facts(
            self.declarations,
            &constructor_like,
            &self.overloads,
            &overloads.arguments,
            &overloads.linked,
            &overloads.equation_members,
            equated_members,
            &overloads.family,
            unread_by_symbol,
            &self.parametric_one_ways,
            &self.facts,
            &subsort.relation,
            subsort.injection_name,
            &|d: &Declared<'_>| marks.unit_repaired(d),
            &|d: &Declared<'_>| marks.unit_open(d),
            &has_constructor_no_confusion,
            &mut self.report,
        );
        check_no_junk(
            &constructor_like,
            &self.no_junk,
            &subsort.relation,
            &mut self.report,
        );
        check_subsort_meetings(
            self.scope,
            &self.symbols,
            &constructor_like,
            &self.no_junk,
            &any_state.anywhere_evaluated,
            &overloads.arguments,
            &hooked_sort_set,
            &subsort.relation,
            &subsort.subsort_at,
            subsort.first_subsort,
            &mut self.report,
        );
        check_congruence_and_evaluated(
            &self.symbols,
            &self.function,
            &constructor_like,
            &overloads.arguments,
            &overloads.linked,
            &any_state.anywhere_evaluated,
            &any_state.evaluated_everywhere,
            &any_state.congruence_keyed,
            &any_state.anywhere_axioms,
            &any_state.anywhere_sides,
            &self.overload_edges,
            &any_state.same_head,
            &self.function_anywhere,
            &any_state.function_same_head,
            &self.parametric_one_ways,
            &self.facts,
            &subsort.relation,
            subsort.injection_name,
            &has_constructor_no_confusion,
            &self.evaluations,
            &mut self.report,
        );
    }

    #[inline(never)]
    fn finish(&mut self) -> KompileBoundaryReport {
        let module_order: BTreeMap<&str, usize> = self
            .definition
            .modules
            .iter()
            .enumerate()
            .map(|(order, m)| (m.name.as_str(), order))
            .collect();
        let sort_reasons = |reasons: &mut Vec<BoundaryReason>| {
            reasons.sort_by(|a, b| {
                (
                    module_order.get(a.module.as_str()),
                    a.sentence,
                    &a.clause,
                    &a.symbols,
                )
                    .cmp(&(
                        module_order.get(b.module.as_str()),
                        b.sentence,
                        &b.clause,
                        &b.symbols,
                    ))
            });
        };
        let mut report = std::mem::take(&mut self.report);
        sort_reasons(&mut report.outside);
        sort_reasons(&mut report.unjudged);
        report.verdict = compute_verdict(&report.outside, &report.unjudged);
        report
    }
}

type UnreadScan<'d> = (BTreeMap<&'d str, (&'d str, usize)>, BTreeSet<(&'d str, usize)>);

#[expect(
    clippy::too_many_arguments,
    reason = "Second-pass unread scan checks function, marked-constructor, and anywhere sets"
)]
fn second_pass_unread<'d>(
    scope: &[&'d Module],
    declarations: &Declarations<'d>,
    norm_meta: &NormalizedAxiomMeta,
    set_aside: &SetAside<'d>,
    function: &BTreeSet<&'d str>,
    marked_constructor: &BTreeSet<&'d str>,
    anywhere: &BTreeSet<&'d str>,
    evaluations: &mut Vec<(&'d str, usize, &'d str, &'d Pattern)>,
    report: &mut KompileBoundaryReport,
) -> UnreadScan<'d> {
    let mut unread_by_symbol: BTreeMap<&'d str, (&'d str, usize)> = BTreeMap::new();
    let mut unread_positions: BTreeSet<(&'d str, usize)> = BTreeSet::new();
    for module in scope {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            let position = (module.name.as_str(), index);
            let unread = if set_aside.sentence(position.0, index) {
                None
            } else if passed_silence(declarations, sentence).is_some() {
                Some("parametric-variant".to_owned())
            } else if matches!(pattern.as_ref(), Pattern::Rewrites { .. })
                && !norm_meta.is_promoted_rewrite(module.name.as_str(), index)
            {
                None
            } else if has_symbol_overload(sentence.attributes()) {
                Some("overload".to_owned())
            } else if let Some(form) =
                classify_spine_unread(pattern, function, marked_constructor, anywhere)
            {
                Some(form)
            } else {
                for (ordinal, (left, right)) in spine_equations(pattern).into_iter().enumerate() {
                    if set_aside.equation(position.0, index, ordinal) {
                        continue;
                    }
                    if let Some(sym) = head_symbol(left).filter(|h| function.contains(h)) {
                        evaluations.push((module.name.as_str(), index, sym, right));
                    }
                }
                None
            };
            if let Some(form) = unread {
                unread_positions.insert(position);
                for name in applied_symbols(pattern) {
                    unread_by_symbol.entry(name).or_insert(position);
                }
                report.unjudged.push(BoundaryReason {
                    module: module.name.as_str().to_owned(),
                    sentence: Some(index),
                    clause: BoundaryClause::UnreadAxiom { form },
                    symbols: Vec::new(),
                });
            }
        }
    }
    (unread_by_symbol, unread_positions)
}

struct SubsortScan<'d> {
    relation: SubsortRelation<'d>,
    subsort_at: BTreeMap<(&'d Sort, &'d Sort), (&'d str, usize)>,
    first_subsort: Option<(&'d str, usize)>,
    injection_name: &'d str,
}

#[expect(clippy::too_many_lines, reason = "Subsort and injection scan pass")]
fn collect_subsort_relation<'d>(
    scope: &[&'d Module],
    symbols: &[Declared<'d>],
    not_theory: &BTreeSet<(&'d str, usize)>,
    unread_positions: &BTreeSet<(&'d str, usize)>,
    report: &mut KompileBoundaryReport,
) -> SubsortScan<'d> {
    let injections: Vec<&Declared<'d>> = symbols
        .iter()
        .filter(|d| has_bare(d.attributes, SORT_INJECTION))
        .collect();
    let injection_names: BTreeSet<&str> = injections.iter().map(|d| d.name).collect();
    if let [_, second, ..] = injections.as_slice() {
        report.unjudged.push(BoundaryReason {
            module: second.module.to_owned(),
            sentence: Some(second.sentence),
            clause: BoundaryClause::InjectionNotUnique,
            symbols: injection_names.iter().map(|n| (*n).to_owned()).collect(),
        });
    }

    let mut written_below: BTreeMap<&Sort, BTreeSet<&Sort>> = BTreeMap::new();
    let mut subsort_at: BTreeMap<(&Sort, &Sort), (&str, usize)> = BTreeMap::new();
    let mut first_subsort: Option<(&str, usize)> = None;
    for module in scope {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            let Some((sub, sup)) = subsort_pair(attributes) else {
                continue;
            };
            first_subsort.get_or_insert((module.name.as_str(), index));
            if !injection_one_value(&injection_names, pattern, sub, sup) {
                report.unjudged.push(BoundaryReason {
                    module: module.name.as_str().to_owned(),
                    sentence: Some(index),
                    clause: BoundaryClause::SubsortAxiomNotInjection,
                    symbols: vec![sort_to_string(sub), sort_to_string(sup)],
                });
            }
            written_below.entry(sup).or_default().insert(sub);
            subsort_at
                .entry((sub, sup))
                .or_insert((module.name.as_str(), index));
        }
    }
    let relation = SubsortRelation::closing(&written_below);
    report.conventions.subsort_pairs = relation.lower.values().map(BTreeSet::len).sum();
    let on_cycle: Vec<String> = relation
        .lower
        .keys()
        .filter(|sort| relation.holds(sort, sort))
        .map(|s| sort_to_string(s))
        .collect();
    let cycle_at = subsort_at
        .iter()
        .filter(|((sub, sup), _)| relation.holds(sup, sub))
        .map(|(_, at)| *at)
        .min_by_key(|(_, idx)| *idx);
    if let (Some((module, index)), false) = (cycle_at, on_cycle.is_empty()) {
        report.unjudged.push(BoundaryReason {
            module: module.to_owned(),
            sentence: Some(index),
            clause: BoundaryClause::SubsortCycle,
            symbols: on_cycle,
        });
    }

    let mut off_relation: BTreeMap<(&Sort, &Sort), (&str, usize, &str)> = BTreeMap::new();
    for module in scope {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let position = (module.name.as_str(), index);
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            if not_theory.contains(&position) || unread_positions.contains(&position) {
                continue;
            }
            let mut work = vec![pattern.as_ref()];
            let mut children = Vec::new();
            while let Some(node) = work.pop() {
                if let Pattern::Application {
                    symbol, sort_args, ..
                } = node
                    && injection_names.contains(symbol.as_str())
                    && let [sub, sup] = sort_args.as_ref()
                    && concrete_sort(sub)
                    && concrete_sort(sup)
                    && !relation.holds(sub, sup)
                {
                    off_relation.entry((sub, sup)).or_insert((
                        module.name.as_str(),
                        index,
                        symbol.as_str(),
                    ));
                }
                children.clear();
                node.direct_children(&mut children);
                work.extend(children.iter().copied());
            }
        }
    }
    for ((sub, sup), (module, index, inj)) in off_relation {
        report.unjudged.push(BoundaryReason {
            module: module.to_owned(),
            sentence: Some(index),
            clause: BoundaryClause::InjectionOffRelation,
            symbols: vec![inj.to_owned(), sort_to_string(sub), sort_to_string(sup)],
        });
    }
    let injection_name = injections.first().map_or("inj", |d| d.name);
    SubsortScan {
        relation,
        subsort_at,
        first_subsort,
        injection_name,
    }
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "Internal constructor-like facts pass"
)]
fn check_constructor_like_facts<'d>(
    declarations: &Declarations<'d>,
    constructor_like: &[&Declared<'d>],
    overloads: &[(&'d str, usize, &'d str, &'d str, OverloadAxiom)],
    overload_arguments: &BTreeSet<&'d str>,
    overload_linked: &BTreeSet<(&'d str, &'d str)>,
    equation_members: &BTreeSet<&'d str>,
    equated_members: &BTreeSet<&'d str>,
    family: &BTreeMap<&'d str, &'d str>,
    unread_by_symbol: &BTreeMap<&'d str, (&'d str, usize)>,
    parametric_one_ways: &BTreeSet<String>,
    facts: &StatedFacts,
    relation: &SubsortRelation<'d>,
    injection_name: &'d str,
    unit_repaired: &dyn Fn(&Declared<'_>) -> bool,
    unit_open: &dyn Fn(&Declared<'_>) -> bool,
    has_constructor_no_confusion: &dyn Fn(&Declared<'_>) -> bool,
    report: &mut KompileBoundaryReport,
) {
    let family_of = |name: &str| family_root(family, name).to_owned();
    let same_family = |a: &str, b: &str| {
        overload_arguments.contains(a)
            && overload_arguments.contains(b)
            && family_of(a) == family_of(b)
    };
    let unread_families: BTreeSet<String> = overloads
        .iter()
        .filter(|(_, _, _, _, kind)| *kind == OverloadAxiom::Unread)
        .map(|(_, _, f, _, _)| family_of(f))
        .collect();
    let mut families: BTreeMap<String, Vec<&str>> = BTreeMap::new();
    for &member in overload_arguments {
        families.entry(family_of(member)).or_default().push(member);
    }
    let closed_families: BTreeSet<String> = families
        .into_iter()
        .filter(|(root, members)| {
            if unread_families.contains(root)
                || members.iter().any(|m| equated_members.contains(m))
            {
                return false;
            }
            let sorts: Option<Vec<(&Sort, &[Sort])>> = members
                .iter()
                .map(|member| {
                    let declared = constructor_like.iter().find(|d| d.name == *member)?;
                    if has_law_mark(declared.attributes) || has_unit(declared.attributes) {
                        return None;
                    }
                    let decl = declarations.sole(member)?;
                    (decl.sort_vars.is_empty()
                        && std::iter::once(decl.result_sort)
                            .chain(decl.arg_sorts)
                            .all(|s| !relation.holds(s, s)))
                    .then_some((decl.result_sort, decl.arg_sorts))
                })
                .collect();
            sorts.is_some_and(|s| meet_closed(relation, &s))
        })
        .map(|(root, _)| root)
        .collect();
    let closed = |name: &str| {
        overload_arguments.contains(name) && closed_families.contains(&family_of(name))
    };

    let mut overload_family_facts = 0_usize;
    let mut missing =
        |declared: &Declared<'_>, fact: BoundaryFact, others: Vec<&str>, extra: Option<&str>| {
            let unread = std::iter::once(declared.name)
                .chain(others.iter().copied())
                .chain(extra)
                .find_map(|name| unread_by_symbol.get(name));
            let mut names: Vec<String> = std::iter::once(declared.name)
                .chain(others.iter().copied())
                .map(str::to_owned)
                .collect();
            match unread {
                Some((module, index)) => {
                    names.push(format!("{module}#{index}"));
                    report.unjudged.push(BoundaryReason {
                        module: declared.module.to_owned(),
                        sentence: Some(declared.sentence),
                        clause: BoundaryClause::FactInUnreadAxiom(fact),
                        symbols: names,
                    });
                }
                None => report.outside.push(BoundaryReason {
                    module: declared.module.to_owned(),
                    sentence: Some(declared.sentence),
                    clause: BoundaryClause::UnstatedFact(fact),
                    symbols: names,
                }),
            }
        };

    let mut laws: Vec<BoundaryReason> = Vec::new();
    let mut instances: Vec<BoundaryReason> = Vec::new();
    let mut member_facts: Vec<BoundaryReason> = Vec::new();
    let member_reason = |declared: &Declared<'_>, fact: BoundaryFact, other: Option<&str>| {
        BoundaryReason {
            module: declared.module.to_owned(),
            sentence: Some(declared.sentence),
            clause: BoundaryClause::OverloadMemberFact(fact),
            symbols: std::iter::once(declared.name)
                .chain(other)
                .map(str::to_owned)
                .collect(),
        }
    };

    let mut constructor_subsort_apart = 0_usize;
    for (position, declared) in constructor_like.iter().enumerate() {
        let attributes = declared.attributes;
        if has_law_mark(attributes) {
            laws.push(BoundaryReason {
                module: declared.module.to_owned(),
                sentence: Some(declared.sentence),
                clause: BoundaryClause::LawOnConstructor,
                symbols: vec![declared.name.to_owned()],
            });
            continue;
        }
        if !(facts.one_value(declared.name) || has_bare(attributes, FUNCTIONAL)) {
            if facts.has_one_value_instances(declared.name) {
                instances.push(BoundaryReason {
                    module: declared.module.to_owned(),
                    sentence: Some(declared.sentence),
                    clause: BoundaryClause::OneValueAtSomeInstances,
                    symbols: vec![declared.name.to_owned()],
                });
            } else {
                missing(declared, BoundaryFact::OneValue, Vec::new(), None);
            }
        }
        if unit_repaired(declared) {
            continue;
        }
        if unit_open(declared) {
            laws.push(BoundaryReason {
                module: declared.module.to_owned(),
                sentence: Some(declared.sentence),
                clause: BoundaryClause::UnitShapeOpen,
                symbols: vec![declared.name.to_owned()],
            });
            continue;
        }
        let member = overload_arguments.contains(declared.name);
        if declared.arity > 0
            && !(facts.one_way(declared.name)
                || parametric_one_ways.contains(declared.name)
                || has_constructor_no_confusion(declared)
                || has_bare(attributes, INJECTIVE))
        {
            if member && closed(declared.name) {
                overload_family_facts += 1;
            } else if member {
                member_facts.push(member_reason(declared, BoundaryFact::OneWay, None));
            } else {
                missing(declared, BoundaryFact::OneWay, Vec::new(), None);
            }
        }
        let unapart: Vec<&str> = constructor_like[position + 1..]
            .iter()
            .filter(|other| {
                other.result_sort == declared.result_sort
                    && !unit_repaired(other)
                    && !unit_open(other)
                    && !has_law_mark(other.attributes)
                    && !overload_linked.contains(&(declared.name, other.name))
                    && !facts.apart(declared.name, other.name)
                    && !(has_constructor_no_confusion(declared)
                        && has_constructor_no_confusion(other))
            })
            .map(|other| other.name)
            .collect();
        for other in unapart {
            let marked = |name: &str| {
                constructor_like
                    .iter()
                    .any(|s| s.name == name && has_bare(s.attributes, CONSTRUCTOR))
            };
            let is_plain_constructor = |name: &str| {
                !overload_arguments.contains(name)
                    && constructor_like.iter().any(|s| {
                        s.name == name
                            && has_bare(s.attributes, CONSTRUCTOR)
                            && !has_bare(s.attributes, ANYWHERE)
                    })
            };
            let stated_by_family = (same_family(declared.name, other) && closed(declared.name))
                || (member && closed(declared.name) && is_plain_constructor(other))
                || (is_plain_constructor(declared.name) && closed(other));
            if stated_by_family {
                overload_family_facts += 1;
            } else if (member || overload_arguments.contains(other))
                && ((has_bare(attributes, CONSTRUCTOR) && marked(other))
                    || same_family(declared.name, other)
                    || (member && marked(other) && !overload_arguments.contains(other))
                    || (!member && has_bare(attributes, CONSTRUCTOR)))
            {
                member_facts.push(member_reason(declared, BoundaryFact::Apart, Some(other)));
            } else {
                missing(declared, BoundaryFact::Apart, vec![other], None);
            }
        }
        if equation_members.contains(declared.name) {
            continue;
        }
        let sort = declared.result_sort;
        for sub in relation.below(sort) {
            if sub == sort || relation.holds(sort, sub) {
                continue;
            }
            if member && !is_sort_k(sort) {
                if closed(declared.name) {
                    overload_family_facts += 1;
                } else if !facts.apart(declared.name, injection_name) {
                    let image = injection_at(injection_name, sub, sort);
                    member_facts.push(member_reason(declared, BoundaryFact::Apart, Some(&image)));
                }
            } else if !member && !has_bare(attributes, ANYWHERE) && !is_sort_k(sort) {
                constructor_subsort_apart += 1;
            } else if !facts.apart(declared.name, injection_name) {
                let image = injection_at(injection_name, sub, sort);
                missing(
                    declared,
                    BoundaryFact::Apart,
                    vec![image.as_str()],
                    Some(injection_name),
                );
            }
        }
    }
    report.unjudged.extend(laws);
    report.unjudged.extend(instances);
    report.unjudged.extend(member_facts);
    report.conventions.constructor_subsort_apart = constructor_subsort_apart;
    report.conventions.overload_family_facts = overload_family_facts;
}

fn check_no_junk<'d>(
    constructor_like: &[&Declared<'d>],
    no_junk: &BTreeMap<&'d Sort, Vec<(&'d str, usize, NoJunk)>>,
    relation: &SubsortRelation<'d>,
    report: &mut KompileBoundaryReport,
) {
    let mut sorts: Vec<&Sort> = Vec::new();
    for declared in constructor_like {
        if matches!(declared.result_sort, Sort::Actual { .. })
            && !sorts.contains(&declared.result_sort)
        {
            sorts.push(declared.result_sort);
        }
    }
    for sort in sorts {
        let of_sort: Vec<&&Declared<'_>> = constructor_like
            .iter()
            .filter(|d| d.result_sort == sort)
            .collect();
        let listed: Vec<(&str, usize, &BTreeSet<Generator>)> = no_junk
            .get(sort)
            .into_iter()
            .flatten()
            .filter_map(|(m, idx, stated)| match stated {
                NoJunk::Listed(gens) => Some((*m, *idx, gens)),
                NoJunk::Vacuous => None,
            })
            .collect();
        if !listed.is_empty() {
            for (module, index, generators) in listed {
                let omitted: Vec<String> = of_sort
                    .iter()
                    .filter(|d| {
                        has_bare(d.attributes, CONSTRUCTOR)
                            && !generators.contains(&Generator::Symbol(d.name.to_owned()))
                    })
                    .map(|d| d.name.to_owned())
                    .collect();
                if !omitted.is_empty() {
                    report.unjudged.push(BoundaryReason {
                        module: module.to_owned(),
                        sentence: Some(index),
                        clause: BoundaryClause::NoJunkOmitsConstructor,
                        symbols: omitted,
                    });
                }
            }
        } else if of_sort.iter().any(|d| !has_bare(d.attributes, CONSTRUCTOR)) {
            let first = of_sort[0];
            report.unjudged.push(BoundaryReason {
                module: first.module.to_owned(),
                sentence: Some(first.sentence),
                clause: BoundaryClause::NoJunkUnstated,
                symbols: std::iter::once(sort_to_string(sort))
                    .chain(
                        of_sort
                            .iter()
                            .filter(|d| !has_bare(d.attributes, CONSTRUCTOR))
                            .map(|d| d.name.to_owned()),
                    )
                    .collect(),
            });
        }
    }

    for (&sort, stated_list) in no_junk {
        for &(module, index, ref stated) in stated_list {
            let NoJunk::Listed(generators) = stated else {
                continue;
            };
            let listed: Vec<&Sort> = generators
                .iter()
                .filter_map(|g| match g {
                    Generator::Injection(sub) => Some(sub),
                    Generator::Symbol(_) => None,
                })
                .collect();
            let omitted: Vec<String> = relation
                .below(sort)
                .filter(|sub| {
                    *sub != sort
                        && !listed
                            .iter()
                            .any(|above| above == sub || relation.holds(sub, above))
                })
                .map(sort_to_string)
                .collect();
            if !omitted.is_empty() {
                report.unjudged.push(BoundaryReason {
                    module: module.to_owned(),
                    sentence: Some(index),
                    clause: BoundaryClause::NoJunkOmitsSubsort,
                    symbols: std::iter::once(sort_to_string(sort))
                        .chain(omitted)
                        .collect(),
                });
            }
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "Internal boundary pass helper")]
fn check_subsort_meetings<'d>(
    scope: &[&'d Module],
    symbols: &[Declared<'d>],
    constructor_like: &[&Declared<'d>],
    no_junk: &BTreeMap<&'d Sort, Vec<(&'d str, usize, NoJunk)>>,
    anywhere_evaluated: &BTreeSet<&'d str>,
    overload_arguments: &BTreeSet<&'d str>,
    hooked_sort_set: &BTreeSet<&'d str>,
    relation: &SubsortRelation<'d>,
    subsort_at: &BTreeMap<(&'d Sort, &'d Sort), (&'d str, usize)>,
    first_subsort: Option<(&'d str, usize)>,
    report: &mut KompileBoundaryReport,
) {
    let unscoped_sorts: BTreeSet<&Sort> = symbols
        .iter()
        .filter(|d| {
            anywhere_evaluated.contains(d.name)
                || (constructor_like.iter().any(|l| l.name == d.name)
                    && (has_bare(d.attributes, ANYWHERE)
                        || overload_arguments.contains(d.name)
                        || has_unit(d.attributes)
                        || has_law_mark(d.attributes)))
        })
        .map(|d| d.result_sort)
        .collect();
    let no_junk_stated = |sort: &Sort| {
        no_junk.get(sort).is_some_and(|stated| {
            stated
                .iter()
                .any(|(_, _, s)| matches!(s, NoJunk::Listed(_)))
        }) || {
            let mut of_sort = constructor_like
                .iter()
                .filter(|d| d.result_sort == sort)
                .peekable();
            of_sort.peek().is_some() && of_sort.all(|d| has_bare(d.attributes, CONSTRUCTOR))
        }
    };
    let function_sorts: BTreeSet<&Sort> = scope
        .iter()
        .flat_map(|m| &m.sentences)
        .filter_map(|s| match s {
            Sentence::HookedSymbolDecl { result_sort, .. } => Some(result_sort),
            Sentence::SymbolDecl {
                result_sort,
                attributes,
                ..
            } if has_function(attributes) => Some(result_sort),
            _ => None,
        })
        .filter(|sort| !no_junk_stated(sort))
        .collect();
    let unscoped = |sort: &Sort| {
        unscoped_sorts.contains(sort)
            || function_sorts.contains(sort)
            || sort_is_hooked(hooked_sort_set, sort)
    };
    let mut met: BTreeSet<(&Sort, &Sort)> = BTreeSet::new();
    if let Some(fallback) = first_subsort {
        for (&sort, subs) in &relation.lower {
            for (first_idx, &s1) in subs.iter().enumerate() {
                for &s2 in subs.iter().skip(first_idx + 1) {
                    if relation.holds(s1, s2) || relation.holds(s2, s1) {
                        continue;
                    }
                    let common = relation.below(s1).any(|d| relation.holds(d, s2));
                    if common && unscoped(s1) && unscoped(s2) && met.insert((s1, s2)) {
                        let (module, index) =
                            subsort_at.get(&(s1, sort)).copied().unwrap_or(fallback);
                        report.unjudged.push(BoundaryReason {
                            module: module.to_owned(),
                            sentence: Some(index),
                            clause: BoundaryClause::InjectionsMeetUnruled,
                            symbols: vec![
                                sort_to_string(sort),
                                sort_to_string(s1),
                                sort_to_string(s2),
                            ],
                        });
                    }
                }
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "Internal boundary pass helper for congruence-apart and evaluated symbols"
)]
fn check_congruence_and_evaluated<'d>(
    symbols: &[Declared<'d>],
    function: &BTreeSet<&'d str>,
    constructor_like: &[&Declared<'d>],
    overload_arguments: &BTreeSet<&'d str>,
    overload_linked: &BTreeSet<(&'d str, &'d str)>,
    anywhere_evaluated: &BTreeSet<&'d str>,
    evaluated_everywhere: &BTreeSet<&'d str>,
    congruence_keyed: &BTreeSet<&'d str>,
    anywhere_axioms: &[(&'d Pattern, bool)],
    anywhere_sides: &[(Option<&'d str>, Option<&'d str>)],
    overload_edges: &[(Option<&'d str>, Option<&'d str>)],
    same_head: &BTreeSet<&'d str>,
    function_anywhere: &BTreeSet<&'d str>,
    function_same_head: &BTreeSet<&'d str>,
    parametric_one_ways: &BTreeSet<String>,
    facts: &StatedFacts,
    relation: &SubsortRelation<'d>,
    injection_name: &'d str,
    has_constructor_no_confusion: &dyn Fn(&Declared<'_>) -> bool,
    evaluations: &[(&'d str, usize, &'d str, &'d Pattern)],
    report: &mut KompileBoundaryReport,
) {
    let declared_of = |name: &str| symbols.iter().find(|d| d.name == name);
    let unbounded_root = |root: Option<&str>| match root {
        None => true,
        Some(name) => {
            function.contains(name)
                || overload_arguments.contains(name)
                || declared_of(name).is_some_and(|d| {
                    has_unit(d.attributes)
                        || has_bare(d.attributes, "idem")
                        || has_not_constructor_mark_except_injection(d.attributes)
                })
        }
    };
    let congruence_bounded = !anywhere_sides
        .iter()
        .any(|&(left, right)| unbounded_root(left) || unbounded_root(right));
    let root_edges: Vec<(Option<&str>, Option<&str>)> = anywhere_sides
        .iter()
        .copied()
        .chain(overload_edges.iter().copied())
        .collect();
    let in_congruence_scope =
        |d: &Declared<'_>| congruence_keyed.contains(d.name) && !has_bare(d.attributes, CONSTRUCTOR);
    let congruence_partner = |other: &Declared<'_>| {
        has_bare(other.attributes, CONSTRUCTOR)
            && !anywhere_evaluated.contains(other.name)
            && !has_unit(other.attributes)
            && !has_bare(other.attributes, "idem")
            && !overload_arguments.contains(other.name)
    };
    let scope_symbols: BTreeSet<&str> = symbols
        .iter()
        .filter(|d| {
            (congruence_partner(d) && !has_law_mark(d.attributes))
                || (in_congruence_scope(d)
                    && !has_law_mark(d.attributes)
                    && !has_unit(d.attributes)
                    && !overload_arguments.contains(d.name))
        })
        .map(|d| d.name)
        .collect();
    let congruence_ruled_all = !anywhere_axioms.is_empty()
        && anywhere_axioms
            .iter()
            .all(|&(pat, keyed)| keyed && congruence_ruled(pat, &scope_symbols));
    let (mut apart_by_class, mut apart_by_congruence, mut one_way_by_congruence) =
        (0_usize, 0_usize, 0_usize);

    let evaluated: Vec<&Declared<'_>> = symbols
        .iter()
        .filter(|d| {
            anywhere_evaluated.contains(d.name)
                && !(d.arity == 0 && evaluated_everywhere.contains(d.name))
        })
        .collect();
    for declared in &evaluated {
        let attributes = declared.attributes;
        let mut unstated = |fact: BoundaryFact, others: Vec<String>| {
            report.unjudged.push(BoundaryReason {
                module: declared.module.to_owned(),
                sentence: Some(declared.sentence),
                clause: BoundaryClause::EvaluatedFactUnstated(fact),
                symbols: std::iter::once(declared.name.to_owned())
                    .chain(others)
                    .collect(),
            });
        };
        if !(facts.one_value(declared.name) || has_bare(attributes, FUNCTIONAL)) {
            unstated(BoundaryFact::OneValue, Vec::new());
        }
        let in_congruence_here = in_congruence_scope(declared);
        if declared.arity > 0
            && !(facts.one_way(declared.name)
                || parametric_one_ways.contains(declared.name)
                || has_constructor_no_confusion(declared)
                || (has_bare(attributes, INJECTIVE) && !same_head.contains(declared.name)))
        {
            if in_congruence_here && congruence_ruled_all {
                one_way_by_congruence += 1;
            } else {
                unstated(BoundaryFact::OneWay, Vec::new());
            }
        }
        let sort = declared.result_sort;
        let class =
            (in_congruence_here && congruence_bounded).then(|| root_class(&root_edges, declared.name));
        let mut unapart: Vec<String> = Vec::new();
        for other in constructor_like.iter().copied().chain(
            evaluated
                .iter()
                .copied()
                .skip_while(|o| o.name != declared.name)
                .skip(1),
        ) {
            if !same_sort(symbols, declared.name, other.name)
                || overload_linked.contains(&(declared.name, other.name))
                || facts.apart(declared.name, other.name)
                || (has_constructor_no_confusion(declared)
                    && has_constructor_no_confusion(other))
            {
                continue;
            }
            if in_congruence_here && congruence_partner(other) {
                if class.as_ref().is_some_and(|c| !c.contains(other.name)) {
                    apart_by_class += 1;
                    continue;
                }
                if congruence_ruled_all && scope_symbols.contains(other.name) {
                    apart_by_congruence += 1;
                    continue;
                }
            }
            unapart.push(other.name.to_owned());
        }
        if !facts.apart(declared.name, injection_name) {
            for sub in relation.below(sort) {
                let on_cycle = sub == sort || relation.holds(sort, sub);
                if !on_cycle
                    && !is_sort_k(sort)
                    && class
                        .as_ref()
                        .is_some_and(|c| !c.contains(injection_name))
                {
                    apart_by_class += 1;
                    continue;
                }
                unapart.push(injection_at(injection_name, sub, sort));
            }
        }
        if !unapart.is_empty() {
            unstated(BoundaryFact::Apart, unapart);
        }
    }

    for declared in symbols
        .iter()
        .filter(|d| function_anywhere.contains(d.name) && d.arity > 0)
    {
        if !(facts.one_way(declared.name)
            || parametric_one_ways.contains(declared.name)
            || (has_bare(declared.attributes, INJECTIVE)
                && !function_same_head.contains(declared.name)))
        {
            report.unjudged.push(BoundaryReason {
                module: declared.module.to_owned(),
                sentence: Some(declared.sentence),
                clause: BoundaryClause::EvaluatedFactUnstated(BoundaryFact::OneWay),
                symbols: vec![declared.name.to_owned()],
            });
        }
    }

    report.conventions.congruence_apart = CongruenceApartCounts {
        apart_by_class,
        apart_by_congruence,
        one_way: one_way_by_congruence,
    };

    let mut many_valued: BTreeSet<(&str, usize)> = BTreeSet::new();
    for &(module, index, symbol, right) in evaluations {
        if let Err(form) = one_valued_by_form(right)
            && many_valued.insert((module, index))
        {
            report.unjudged.push(BoundaryReason {
                module: module.to_owned(),
                sentence: Some(index),
                clause: BoundaryClause::ManyValuedRightSide,
                symbols: vec![symbol.to_owned(), form.to_owned()],
            });
        }
    }
}

const fn compute_verdict(
    outside: &[BoundaryReason],
    unjudged: &[BoundaryReason],
) -> BoundaryVerdict {
    if !outside.is_empty() {
        BoundaryVerdict::Outside
    } else if !unjudged.is_empty() {
        BoundaryVerdict::Unjudged
    } else {
        BoundaryVerdict::Inside
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use kayo_kore::parse_definition;

    fn linear_apart(stated: &BTreeSet<(String, String)>, f: &str, g: &str) -> bool {
        let pair = if f <= g { (f, g) } else { (g, f) };
        stated
            .iter()
            .any(|(a, b)| (a.as_str(), b.as_str()) == pair)
    }

    fn record_apart(
        facts: &mut StatedFacts,
        linear: &mut BTreeSet<(String, String)>,
        left: &str,
        right: &str,
    ) {
        facts.record(StatedFact::Apart {
            left: left.to_owned(),
            right: right.to_owned(),
        });
        linear.insert(if left <= right {
            (left.to_owned(), right.to_owned())
        } else {
            (right.to_owned(), left.to_owned())
        });
    }

    #[test]
    fn stated_apart_index_agrees_with_linear_scan() {
        let names: Vec<String> = (0..48).map(|i| format!("sym{i}")).collect();
        let mut facts = StatedFacts::default();
        let mut linear = BTreeSet::new();
        for (i, left) in names.iter().enumerate() {
            for (j, right) in names.iter().enumerate() {
                if (i * 7 + j * 3) % 5 == 0 {
                    record_apart(&mut facts, &mut linear, left, right);
                }
            }
        }
        let probes = names
            .iter()
            .map(String::as_str)
            .chain(["", "absent", "sym"]);
        for f in probes.clone() {
            for g in probes.clone() {
                assert_eq!(
                    facts.apart(f, g),
                    linear_apart(&linear, f, g),
                    "apart({f}, {g})"
                );
                assert_eq!(facts.apart(f, g), facts.apart(g, f), "apart({f}, {g}) symmetry");
            }
        }
    }

    #[test]
    fn stated_apart_lookup_scales_with_many_stated_pairs() {
        const SYMBOLS: usize = 600;
        let names: Vec<String> = (0..SYMBOLS).map(|i| format!("sym{i}")).collect();
        let mut facts = StatedFacts::default();
        for (i, left) in names.iter().enumerate() {
            for right in &names[i + 1..] {
                facts.record(StatedFact::Apart {
                    left: right.clone(),
                    right: left.clone(),
                });
            }
        }
        let started = std::time::Instant::now();
        let mut apart = 0_usize;
        for f in &names {
            for g in &names {
                if facts.apart(f, g) {
                    apart += 1;
                }
            }
        }
        let elapsed = started.elapsed();
        assert_eq!(apart, SYMBOLS * (SYMBOLS - 1));
        assert!(
            elapsed < std::time::Duration::from_secs(10),
            "{} lookups over {} stated pairs took {elapsed:?}",
            SYMBOLS * SYMBOLS,
            SYMBOLS * (SYMBOLS - 1) / 2
        );
    }

    fn overload_control(overload_axioms: &str) -> String {
        format!(
            r"[]
module M
  sort SortInt{{}} []
  sort SortKey{{}} []
  sort SortExp{{}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}(), injective{{}}()]
  symbol one{{}}() : SortInt{{}} [constructor{{}}(), functional{{}}()]
  symbol key{{}}() : SortKey{{}} [constructor{{}}(), functional{{}}()]
  symbol c{{}}() : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol done{{}}() : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol g{{}}(SortExp{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol p{{}}(SortInt{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol s{{}}(SortKey{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}()]
  axiom{{R}} \exists{{R}}(V:SortExp{{}}, \equals{{SortExp{{}}, R}}(V:SortExp{{}}, inj{{SortInt{{}}, SortExp{{}}}}(F:SortInt{{}})))
      [subsort{{SortInt{{}}, SortExp{{}}}}()]
  axiom{{R}} \exists{{R}}(V:SortExp{{}}, \equals{{SortExp{{}}, R}}(V:SortExp{{}}, inj{{SortKey{{}}, SortExp{{}}}}(F:SortKey{{}})))
      [subsort{{SortKey{{}}, SortExp{{}}}}()]
{overload_axioms}
  axiom{{}} \not{{SortExp{{}}}}(\and{{SortExp{{}}}}(c{{}}(), done{{}}())) [constructor{{}}()]
  axiom{{}} \implies{{SortExp{{}}}}(\and{{SortExp{{}}}}(g{{}}(X0:SortExp{{}}), g{{}}(Y0:SortExp{{}})), g{{}}(\and{{SortExp{{}}}}(X0:SortExp{{}}, Y0:SortExp{{}}))) [constructor{{}}()]
  axiom{{}} \implies{{SortExp{{}}}}(\and{{SortExp{{}}}}(p{{}}(X0:SortInt{{}}), p{{}}(Y0:SortInt{{}})), p{{}}(\and{{SortInt{{}}}}(X0:SortInt{{}}, Y0:SortInt{{}}))) [constructor{{}}()]
  axiom{{}} \implies{{SortExp{{}}}}(\and{{SortExp{{}}}}(s{{}}(X0:SortKey{{}}), s{{}}(Y0:SortKey{{}})), s{{}}(\and{{SortKey{{}}}}(X0:SortKey{{}}, Y0:SortKey{{}}))) [constructor{{}}()]
  sort SortTop{{}} []
  symbol top{{}}(SortExp{{}}) : SortTop{{}} [constructor{{}}(), functional{{}}()]
  symbol fin{{}}() : SortTop{{}} [constructor{{}}(), functional{{}}()]
  axiom{{}} \not{{SortTop{{}}}}(\and{{SortTop{{}}}}(top{{}}(X0:SortExp{{}}), fin{{}}())) [constructor{{}}()]
  axiom{{}} \implies{{SortTop{{}}}}(\and{{SortTop{{}}}}(top{{}}(X0:SortExp{{}}), top{{}}(Y0:SortExp{{}})), top{{}}(\and{{SortExp{{}}}}(X0:SortExp{{}}, Y0:SortExp{{}}))) [constructor{{}}()]
  axiom{{}} \rewrites{{SortTop{{}}}}(top{{}}(p{{}}(X:SortInt{{}})), fin{{}}()) []
endmodule []
"
        )
    }

    #[test]
    fn overload_axiom_both_orientations_classify_identically_inside() {
        let kompile = overload_control(
            r"  axiom{R} \equals{SortExp{}, R}(g{}(inj{SortInt{}, SortExp{}}(X:SortInt{})), p{}(X:SortInt{}))
      [symbol-overload{}(g{}(), p{}())]
  axiom{R} \equals{SortExp{}, R}(g{}(inj{SortKey{}, SortExp{}}(X:SortKey{})), s{}(X:SortKey{}))
      [symbol-overload{}(g{}(), s{}())]",
        );
        let commuted = overload_control(
            r"  axiom{R} \equals{SortExp{}, R}(p{}(X:SortInt{}), g{}(inj{SortInt{}, SortExp{}}(X:SortInt{})))
      [symbol-overload{}(g{}(), p{}())]
  axiom{R} \equals{SortExp{}, R}(s{}(X:SortKey{}), g{}(inj{SortKey{}, SortExp{}}(X:SortKey{})))
      [symbol-overload{}(g{}(), s{}())]",
        );
        let kompile_report = kompile_boundary(
            &parse_definition(&kompile).expect("kompile overload parses"),
            Some("M"),
        );
        let commuted_report = kompile_boundary(
            &parse_definition(&commuted).expect("commuted overload parses"),
            Some("M"),
        );
        assert_eq!(kompile_report.verdict, BoundaryVerdict::Inside);
        assert_eq!(commuted_report, kompile_report);
    }

    #[test]
    fn overload_axiom_with_subsort_result_and_multiple_args_accepts_both_orientations() {
        let make = |axiom: &str| {
            format!(
                r"[]
module M
  sort SortInt{{}} []
  sort SortKey{{}} []
  sort SortExp{{}} []
  sort SortTop{{}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}(), injective{{}}()]
  symbol one{{}}() : SortInt{{}} [constructor{{}}(), functional{{}}()]
  symbol key{{}}() : SortKey{{}} [constructor{{}}(), functional{{}}()]
  symbol g{{}}(SortExp{{}}, SortKey{{}}) : SortTop{{}} [constructor{{}}(), functional{{}}()]
  symbol p{{}}(SortInt{{}}, SortKey{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}()]
  axiom{{R}} \exists{{R}}(V:SortExp{{}}, \equals{{SortExp{{}}, R}}(V:SortExp{{}}, inj{{SortInt{{}}, SortExp{{}}}}(F:SortInt{{}})))
      [subsort{{SortInt{{}}, SortExp{{}}}}()]
  axiom{{R}} \exists{{R}}(V:SortTop{{}}, \equals{{SortTop{{}}, R}}(V:SortTop{{}}, inj{{SortExp{{}}, SortTop{{}}}}(F:SortExp{{}})))
      [subsort{{SortExp{{}}, SortTop{{}}}}()]
  {axiom}
  axiom{{}} \implies{{SortTop{{}}}}(\and{{SortTop{{}}}}(g{{}}(X0:SortExp{{}}, X1:SortKey{{}}), g{{}}(Y0:SortExp{{}}, Y1:SortKey{{}})), g{{}}(\and{{SortExp{{}}}}(X0:SortExp{{}}, Y0:SortExp{{}}), \and{{SortKey{{}}}}(X1:SortKey{{}}, Y1:SortKey{{}}))) [constructor{{}}()]
  axiom{{}} \implies{{SortExp{{}}}}(\and{{SortExp{{}}}}(p{{}}(X0:SortInt{{}}, X1:SortKey{{}}), p{{}}(Y0:SortInt{{}}, Y1:SortKey{{}})), p{{}}(\and{{SortInt{{}}}}(X0:SortInt{{}}, Y0:SortInt{{}}), \and{{SortKey{{}}}}(X1:SortKey{{}}, Y1:SortKey{{}}))) [constructor{{}}()]
endmodule []
"
            )
        };
        let kompile = make(
            r"axiom{R} \equals{SortTop{}, R}(g{}(inj{SortInt{}, SortExp{}}(A:SortInt{}), B:SortKey{}), inj{SortExp{}, SortTop{}}(p{}(A:SortInt{}, B:SortKey{})))
      [symbol-overload{}(g{}(), p{}())]",
        );
        let commuted = make(
            r"axiom{R} \equals{SortTop{}, R}(inj{SortExp{}, SortTop{}}(p{}(A:SortInt{}, B:SortKey{})), g{}(inj{SortInt{}, SortExp{}}(A:SortInt{}), B:SortKey{}))
      [symbol-overload{}(g{}(), p{}())]",
        );
        let kompile_report = kompile_boundary(
            &parse_definition(&kompile).expect("kompile subsort overload parses"),
            Some("M"),
        );
        let commuted_report = kompile_boundary(
            &parse_definition(&commuted).expect("commuted subsort overload parses"),
            Some("M"),
        );
        assert_eq!(kompile_report.verdict, BoundaryVerdict::Inside);
        assert_eq!(commuted_report, kompile_report);
    }

    #[test]
    fn overload_axiom_rejects_attribute_role_and_injection_violations() {
        let cases = [
            (
                "swapped attribute roles",
                r"  axiom{R} \equals{SortExp{}, R}(p{}(X:SortInt{}), g{}(inj{SortInt{}, SortExp{}}(X:SortInt{})))
      [symbol-overload{}(p{}(), g{}())]
  axiom{R} \equals{SortExp{}, R}(s{}(X:SortKey{}), g{}(inj{SortKey{}, SortExp{}}(X:SortKey{})))
      [symbol-overload{}(g{}(), s{}())]",
            ),
            (
                "wrong injection direction",
                r"  axiom{R} \equals{SortExp{}, R}(p{}(inj{SortExp{}, SortInt{}}(X:SortExp{})), g{}(X:SortExp{}))
      [symbol-overload{}(g{}(), p{}())]
  axiom{R} \equals{SortExp{}, R}(s{}(X:SortKey{}), g{}(inj{SortKey{}, SortExp{}}(X:SortKey{})))
      [symbol-overload{}(g{}(), s{}())]",
            ),
            (
                "wrong symbol on commuted side",
                r"  axiom{R} \equals{SortExp{}, R}(s{}(X:SortKey{}), g{}(inj{SortKey{}, SortExp{}}(X:SortKey{})))
      [symbol-overload{}(g{}(), p{}())]
  axiom{R} \equals{SortExp{}, R}(s{}(X:SortKey{}), g{}(inj{SortKey{}, SortExp{}}(X:SortKey{})))
      [symbol-overload{}(g{}(), s{}())]",
            ),
        ];
        for (label, axioms) in cases {
            let src = overload_control(axioms);
            let report = kompile_boundary(
                &parse_definition(&src).expect("invalid overload case parses"),
                Some("M"),
            );
            assert_eq!(
                report.verdict,
                BoundaryVerdict::Unjudged,
                "expected Unjudged for {label}: {report:?}"
            );
            assert!(
                report.unjudged.iter().any(|r| {
                    r.clause
                        == BoundaryClause::UnreadAxiom {
                            form: "overload".to_owned(),
                        }
                }),
                "expected UnreadAxiom(overload) for {label}: {report:?}"
            );
        }
    }

    #[test]
    fn overload_axiom_rejects_swapped_variables_in_commuted_orientation() {
        let src = r"[]
module M
  sort SortInt{} []
  sort SortExp{} []
  symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
  symbol one{}() : SortInt{} [constructor{}(), functional{}()]
  symbol g{}(SortExp{}, SortExp{}) : SortExp{} [constructor{}(), functional{}()]
  symbol p{}(SortInt{}, SortInt{}) : SortExp{} [constructor{}(), functional{}()]
  axiom{R} \exists{R}(V:SortExp{}, \equals{SortExp{}, R}(V:SortExp{}, inj{SortInt{}, SortExp{}}(F:SortInt{})))
      [subsort{SortInt{}, SortExp{}}()]
  axiom{R} \equals{SortExp{}, R}(p{}(X:SortInt{}, Y:SortInt{}), g{}(inj{SortInt{}, SortExp{}}(Y:SortInt{}), inj{SortInt{}, SortExp{}}(X:SortInt{})))
      [symbol-overload{}(g{}(), p{}())]
  axiom{} \implies{SortExp{}}(\and{SortExp{}}(g{}(X0:SortExp{}, X1:SortExp{}), g{}(Y0:SortExp{}, Y1:SortExp{})), g{}(\and{SortExp{}}(X0:SortExp{}, Y0:SortExp{}), \and{SortExp{}}(X1:SortExp{}, Y1:SortExp{}))) [constructor{}()]
  axiom{} \implies{SortExp{}}(\and{SortExp{}}(p{}(X0:SortInt{}, X1:SortInt{}), p{}(Y0:SortInt{}, Y1:SortInt{})), p{}(\and{SortInt{}}(X0:SortInt{}, Y0:SortInt{}), \and{SortInt{}}(X1:SortInt{}, Y1:SortInt{}))) [constructor{}()]
endmodule []
";
        let report = kompile_boundary(
            &parse_definition(src).expect("swapped-var overload parses"),
            Some("M"),
        );
        assert_eq!(report.verdict, BoundaryVerdict::Unjudged);
        assert!(report.unjudged.iter().any(|r| {
            r.clause
                == BoundaryClause::UnreadAxiom {
                    form: "overload".to_owned(),
                }
        }));
    }

    fn minimal_inside_with(extra_axioms: &str) -> String {
        format!(
            r"[]
module M
  sort SortS{{}} []
  sort SortT{{}} []
  symbol a{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol b{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol f{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [function{{}}()]
  axiom{{}} \rewrites{{SortS{{}}}}(b{{}}(), a{{}}()) []
{extra_axioms}
endmodule []
"
        )
    }

    #[test]
    fn top_axiom_preserves_inside_verdict() {
        let base_report = kompile_boundary(
            &parse_definition(&minimal_inside_with("")).expect("base parses"),
            Some("M"),
        );
        assert_eq!(base_report.verdict, BoundaryVerdict::Inside);

        for (label, axiom) in [
            ("polymorphic top", "  axiom{R} \\top{R}() []"),
            ("concrete sort top", "  axiom{} \\top{SortS{}}() []"),
        ] {
            let src = minimal_inside_with(axiom);
            let report = kompile_boundary(
                &parse_definition(&src).expect("top axiom case parses"),
                Some("M"),
            );
            assert_eq!(
                report.verdict,
                BoundaryVerdict::Inside,
                "expected Inside for {label}: {report:?}"
            );
            assert!(report.outside.is_empty());
            assert!(report.unjudged.is_empty());
        }

        let bottom_src = minimal_inside_with("  axiom{R} \\bottom{R}() []");
        let bottom_report = kompile_boundary(
            &parse_definition(&bottom_src).expect("bottom axiom parses"),
            Some("M"),
        );
        assert_eq!(bottom_report.verdict, BoundaryVerdict::Unjudged);
        assert!(bottom_report.unjudged.iter().any(|r| {
            r.clause
                == BoundaryClause::UnreadAxiom {
                    form: "bottom".to_owned(),
                }
        }));

        let bad_overload_src = minimal_inside_with(
            "  axiom{R} \\top{R}() [symbol-overload{}(f{}(), a{}())]",
        );
        let bad_overload_report = kompile_boundary(
            &parse_definition(&bad_overload_src).expect("bad overload top parses"),
            Some("M"),
        );
        assert_eq!(bad_overload_report.verdict, BoundaryVerdict::Unjudged);
        assert!(bad_overload_report.unjudged.iter().any(|r| {
            r.clause
                == BoundaryClause::UnreadAxiom {
                    form: "overload".to_owned(),
                }
        }));

        let bad_subsort_src =
            minimal_inside_with("  axiom{} \\top{SortT{}}() [subsort{SortS{}, SortT{}}()]");
        let bad_subsort_report = kompile_boundary(
            &parse_definition(&bad_subsort_src).expect("bad subsort top parses"),
            Some("M"),
        );
        assert_eq!(bad_subsort_report.verdict, BoundaryVerdict::Unjudged);
        assert!(bad_subsort_report.unjudged.iter().any(|r| {
            r.clause == BoundaryClause::SubsortAxiomNotInjection
        }));
    }

    #[test]
    fn carrier_bound_forall_axiom_preserves_inside_verdict() {
        let valid_cases = [
            (
                "three-var polymorphic equals",
                r"  axiom{R} \forall{R}(X:SortS{}, \forall{R}(Y:SortS{}, \forall{R}(Z:SortS{}, \or{R}(\equals{SortS{}, R}(X:SortS{}, Y:SortS{}), \equals{SortS{}, R}(Y:SortS{}, Z:SortS{}), \equals{SortS{}, R}(X:SortS{}, Z:SortS{}))))) []",
            ),
            (
                "three-var concrete sort nested or",
                r"  axiom{} \forall{SortS{}}(X:SortS{}, \forall{SortS{}}(Y:SortS{}, \forall{SortS{}}(Z:SortS{}, \or{SortS{}}(\equals{SortS{}, SortS{}}(X:SortS{}, Y:SortS{}), \or{SortS{}}(\equals{SortS{}, SortS{}}(Y:SortS{}, Z:SortS{}), \equals{SortS{}, SortS{}}(X:SortS{}, Z:SortS{})))))) []",
            ),
            (
                "two-var bare equals",
                r"  axiom{} \forall{SortS{}}(X:SortS{}, \forall{SortS{}}(Y:SortS{}, \equals{SortS{}, SortS{}}(X:SortS{}, Y:SortS{}))) []",
            ),
            (
                "two-var bare in",
                r"  axiom{} \forall{SortS{}}(X:SortS{}, \forall{SortS{}}(Y:SortS{}, \in{SortS{}, SortS{}}(X:SortS{}, Y:SortS{}))) []",
            ),
            (
                "four-var mixed equals and in with reversed pair",
                r"  axiom{R} \forall{R}(W:SortS{}, \forall{R}(X:SortS{}, \forall{R}(Y:SortS{}, \forall{R}(Z:SortS{}, \or{R}(\equals{SortS{}, R}(X:SortS{}, W:SortS{}), \in{SortS{}, R}(W:SortS{}, Y:SortS{}), \equals{SortS{}, R}(W:SortS{}, Z:SortS{}), \in{SortS{}, R}(X:SortS{}, Y:SortS{}), \equals{SortS{}, R}(Z:SortS{}, X:SortS{}), \equals{SortS{}, R}(Y:SortS{}, Z:SortS{})))))) []",
            ),
        ];

        for (label, axiom) in valid_cases {
            let src = minimal_inside_with(axiom);
            let report = kompile_boundary(
                &parse_definition(&src).expect("valid carrier-bound case parses"),
                Some("M"),
            );
            assert_eq!(
                report.verdict,
                BoundaryVerdict::Inside,
                "expected Inside for {label}: {report:?}"
            );
            assert!(report.outside.is_empty());
            assert!(report.unjudged.is_empty());
        }
    }

    #[test]
    fn non_carrier_bound_forall_axioms_stay_unjudged() {
        let invalid_cases = [
            (
                "term bound single quantifier",
                r"  axiom{R} \forall{R}(X:SortS{}, \or{R}(\equals{SortS{}, R}(X:SortS{}, a{}()), \equals{SortS{}, R}(X:SortS{}, b{}()))) []",
            ),
            (
                "single quantifier constant equality",
                r"  axiom{} \forall{SortS{}}(X:SortS{}, \equals{SortS{}, SortS{}}(X:SortS{}, a{}())) []",
            ),
            (
                "universal commutativity equation",
                r"  axiom{R} \forall{R}(X:SortS{}, \forall{R}(Y:SortS{}, \equals{SortS{}, R}(f{}(X:SortS{}, Y:SortS{}), f{}(Y:SortS{}, X:SortS{})))) []",
            ),
            (
                "missing pair among three variables",
                r"  axiom{R} \forall{R}(X:SortS{}, \forall{R}(Y:SortS{}, \forall{R}(Z:SortS{}, \or{R}(\equals{SortS{}, R}(X:SortS{}, Y:SortS{}), \equals{SortS{}, R}(Y:SortS{}, Z:SortS{}))))) []",
            ),
            (
                "duplicate reversed pair replacing missing pair",
                r"  axiom{R} \forall{R}(X:SortS{}, \forall{R}(Y:SortS{}, \forall{R}(Z:SortS{}, \or{R}(\equals{SortS{}, R}(X:SortS{}, Y:SortS{}), \equals{SortS{}, R}(Y:SortS{}, X:SortS{}), \equals{SortS{}, R}(Y:SortS{}, Z:SortS{}))))) []",
            ),
            (
                "self equality",
                r"  axiom{R} \forall{R}(X:SortS{}, \forall{R}(Y:SortS{}, \equals{SortS{}, R}(X:SortS{}, X:SortS{}))) []",
            ),
            (
                "sort variable domain",
                r"  axiom{S, R} \forall{R}(X:S, \forall{R}(Y:S, \equals{S, R}(X:S, Y:S))) []",
            ),
            (
                "mixed binder sorts",
                r"  axiom{R} \forall{R}(X:SortS{}, \forall{R}(Y:SortT{}, \equals{SortS{}, R}(X:SortS{}, X:SortS{}))) []",
            ),
            (
                "shadowed binder name",
                r"  axiom{R} \forall{R}(X:SortS{}, \forall{R}(X:SortS{}, \equals{SortS{}, R}(X:SortS{}, X:SortS{}))) []",
            ),
            (
                "free variable in disjunct",
                r"  axiom{R} \forall{R}(X:SortS{}, \forall{R}(Y:SortS{}, \equals{SortS{}, R}(X:SortS{}, W:SortS{}))) []",
            ),
            (
                "extra bottom disjunct",
                r"  axiom{R} \forall{R}(X:SortS{}, \forall{R}(Y:SortS{}, \or{R}(\equals{SortS{}, R}(X:SortS{}, Y:SortS{}), \bottom{R}()))) []",
            ),
        ];

        for (label, axiom) in invalid_cases {
            let src = minimal_inside_with(axiom);
            let report = kompile_boundary(
                &parse_definition(&src).expect("invalid forall case parses"),
                Some("M"),
            );
            assert_eq!(
                report.verdict,
                BoundaryVerdict::Unjudged,
                "expected Unjudged for {label}: {report:?}"
            );
            assert!(
                report.unjudged.iter().any(|r| {
                    r.clause
                        == BoundaryClause::UnreadAxiom {
                            form: "forall".to_owned(),
                        }
                }),
                "expected UnreadAxiom(forall) for {label}: {report:?}"
            );
        }
    }

    #[test]
    fn real_pigeonhole_control_has_no_unread_forall_axiom() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(
            "../../semantics/kore/controls/c1221-ksplitgate3-t423-unread-sort-bears/c1221-ksplitgate3-t423-unread-sort-bears.kore",
        );
        if !path.exists() {
            return;
        }
        let source = std::fs::read_to_string(&path).expect("c1221 kore reads");
        let def = parse_definition(&source).expect("c1221 kore parses");
        let report = kompile_boundary(&def, None);
        assert!(
            !report.unjudged.iter().any(|r| {
                r.clause
                    == BoundaryClause::UnreadAxiom {
                        form: "forall".to_owned(),
                    }
            }),
            "carrier-bound forall in c1221 should not be flagged unread: {report:?}"
        );
    }

    #[test]
    fn conjunctive_conclusion_requires_every_spine_conjunct_to_be_read() {
        let base_header = r"[]
module M
  sort SortS{} []
  symbol Lbla{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblb{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblc{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblf{}(SortS{}) : SortS{} [function{}(), functional{}(), total{}()]
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lbla{}())) [functional{}()]
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lblb{}())) [functional{}()]
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lblc{}())) [functional{}()]
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lblf{}(K0:SortS{}))) [functional{}()]
  axiom{} \not{SortS{}}(\and{SortS{}}(Lbla{}(), Lblb{}())) [constructor{}()]
  axiom{} \not{SortS{}}(\and{SortS{}}(Lbla{}(), Lblc{}())) [constructor{}()]
  axiom{} \not{SortS{}}(\and{SortS{}}(Lblb{}(), Lblc{}())) [constructor{}()]
  axiom{} \or{SortS{}}(Lbla{}(), Lblb{}(), Lblc{}(), \bottom{SortS{}}()) [constructor{}()]
";

        // 1. All conjuncts are read `\equals` (or `\top` tautology): stays Inside (g1/g2/g6/g7/g8).
        for (label, extra) in [
            (
                "g1-conj-same",
                r"  axiom{R} \implies{R}(\top{R}(), \and{R}(\equals{SortS{}, R}(Lblf{}(Lbla{}()), Lblb{}()), \equals{SortS{}, R}(Lblf{}(Lblb{}()), Lbla{}()))) []",
            ),
            (
                "g2-nested",
                r"  axiom{R} \implies{R}(\top{R}(), \implies{R}(\in{SortS{}, R}(X0:SortS{}, Lbla{}()), \equals{SortS{}, R}(Lblf{}(X0:SortS{}), Lblb{}()))) []",
            ),
            (
                "g6-conj-and-top",
                r"  axiom{R} \implies{R}(\top{R}(), \and{R}(\equals{SortS{}, R}(Lblf{}(Lbla{}()), Lblb{}()), \top{R}())) []",
            ),
            (
                "g7-nested-prem",
                r"  axiom{R} \implies{R}(\in{SortS{}, R}(X0:SortS{}, Lbla{}()), \implies{R}(\in{SortS{}, R}(X1:SortS{}, Lbla{}()), \equals{SortS{}, R}(Lblf{}(X0:SortS{}), Lblb{}()))) []",
            ),
            (
                "g8-conj-prem",
                r"  axiom{R} \implies{R}(\in{SortS{}, R}(X0:SortS{}, Lbla{}()), \and{R}(\equals{SortS{}, R}(Lblf{}(X0:SortS{}), Lblb{}()), \equals{SortS{}, R}(Lblf{}(Lblb{}()), Lbla{}()))) []",
            ),
        ] {
            let src = format!("{base_header}{extra}\nendmodule []\n");
            let report = kompile_boundary(&parse_definition(&src).expect(label), Some("M"));
            assert_eq!(
                report.verdict,
                BoundaryVerdict::Inside,
                "{label} must remain Inside: {report:?}"
            );
        }

        // 2. Conjunctive conclusion with an unread `\ceil` conjunct matches the split version
        //    (g5-conj-ceil vs g5s-split-ceil -> both Unjudged with UnreadAxiom { form: "implies" }).
        let conj_ceil = format!(
            "{base_header}  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\and{{R}}(\\equals{{SortS{{}}, R}}(Lblf{{}}(Lbla{{}}()), Lblb{{}}()), \\ceil{{SortS{{}}, R}}(Lblc{{}}()))) []\nendmodule []\n"
        );
        let split_ceil = format!(
            "{base_header}  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortS{{}}, R}}(Lblf{{}}(Lbla{{}}()), Lblb{{}}())) []\n  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\ceil{{SortS{{}}, R}}(Lblc{{}}())) []\nendmodule []\n"
        );
        let r_conj = kompile_boundary(&parse_definition(&conj_ceil).expect("conj"), Some("M"));
        let r_split = kompile_boundary(&parse_definition(&split_ceil).expect("split"), Some("M"));
        assert_eq!(r_conj.verdict, BoundaryVerdict::Unjudged);
        assert_eq!(r_conj.verdict, r_split.verdict);
        assert_eq!(r_conj.unjudged[0].clause, r_split.unjudged[0].clause);
        assert_eq!(
            r_conj.unjudged[0].clause,
            BoundaryClause::UnreadAxiom {
                form: "implies".to_owned(),
            }
        );

        // 3. Conjunctive conclusion pairing a read function equation with an unmarked-head
        //    equation is Unjudged (`unmarked-equation`), not hidden as Inside.
        let conj_unmarked = format!(
            "{base_header}  symbol Lblu{{}}(SortS{{}}) : SortS{{}} []\n  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\and{{R}}(\\equals{{SortS{{}}, R}}(Lblf{{}}(Lbla{{}}()), Lblb{{}}()), \\equals{{SortS{{}}, R}}(Lblu{{}}(Lbla{{}}()), Lblb{{}}()))) []\nendmodule []\n"
        );
        let r_unmarked =
            kompile_boundary(&parse_definition(&conj_unmarked).expect("unmarked"), Some("M"));
        assert!(
            r_unmarked.unjudged.iter().any(|r| {
                r.clause
                    == BoundaryClause::UnreadAxiom {
                        form: "unmarked-equation".to_owned(),
                    }
            }),
            "expected UnreadAxiom(unmarked-equation): {r_unmarked:?}"
        );
    }

    #[test]
    fn p005_inj_payload_matches_no_attribute_twin_outside() {
        let make = |inj_attrs: &str| {
            format!(
                r"[]
module M
  sort SortA{{}} []
  sort SortB{{}} []
  sort SortTop{{}} []
  symbol inj{{From, To}}(From) : To [{inj_attrs}]
  symbol a{{}}() : SortA{{}} [constructor{{}}(), functional{{}}()]
  symbol cb{{}}() : SortB{{}} [constructor{{}}(), functional{{}}()]
  symbol wrap{{}}(SortB{{}}) : SortTop{{}} [constructor{{}}(), functional{{}}()]
  symbol fin{{}}() : SortTop{{}} [constructor{{}}(), functional{{}}()]
  axiom{{R}} \exists{{R}}(Val:SortA{{}}, \equals{{SortA{{}}, R}}(Val:SortA{{}}, a{{}}())) [functional{{}}()]
  axiom{{R}} \exists{{R}}(Val:SortB{{}}, \equals{{SortB{{}}, R}}(Val:SortB{{}}, cb{{}}())) [functional{{}}()]
  axiom{{R}} \exists{{R}}(Val:SortTop{{}}, \equals{{SortTop{{}}, R}}(Val:SortTop{{}}, fin{{}}())) [functional{{}}()]
  axiom{{R}} \exists{{R}}(Val:SortTop{{}}, \equals{{SortTop{{}}, R}}(Val:SortTop{{}}, wrap{{}}(K0:SortB{{}}))) [functional{{}}()]
  axiom{{R}} \exists{{R}}(Val:SortB{{}}, \equals{{SortB{{}}, R}}(Val:SortB{{}}, inj{{SortA{{}}, SortB{{}}}}(From:SortA{{}}))) [subsort{{SortA{{}}, SortB{{}}}}()]
  axiom{{}} \not{{SortTop{{}}}}(\and{{SortTop{{}}}}(wrap{{}}(X0:SortB{{}}), fin{{}}())) [constructor{{}}()]
  axiom{{}} \rewrites{{SortTop{{}}}}(wrap{{}}(cb{{}}()), fin{{}}()) []
endmodule []
"
            )
        };

        let payload_report = kompile_boundary(
            &parse_definition(&make(r#"sortInjection{}("note")"#)).expect("p005 parses"),
            Some("M"),
        );
        let twin_report = kompile_boundary(
            &parse_definition(&make("")).expect("p005 twin parses"),
            Some("M"),
        );
        let exact_report = kompile_boundary(
            &parse_definition(&make("sortInjection{}()")).expect("exact sortInjection parses"),
            Some("M"),
        );

        assert_eq!(payload_report.verdict, BoundaryVerdict::Outside);
        assert_eq!(payload_report, twin_report);
        assert_eq!(exact_report.verdict, BoundaryVerdict::Inside);
    }

    #[test]
    fn non_exact_law_and_unit_attributes_on_constructor_are_ignored() {
        let make = |extra_attr: &str| {
            let suffix = if extra_attr.is_empty() {
                String::new()
            } else {
                format!(", {extra_attr}")
            };
            format!(
                r"[]
module M
  sort SortS{{}} []
  symbol a{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol c{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(){suffix}]
  axiom{{}} \rewrites{{SortS{{}}}}(c{{}}(a{{}}(), a{{}}()), a{{}}()) []
endmodule []
"
            )
        };

        let baseline = kompile_boundary(&parse_definition(&make("")).expect("base parses"), Some("M"));
        assert_eq!(baseline.verdict, BoundaryVerdict::Inside);

        for non_exact in [
            r#"comm{}("x")"#,
            r"comm{SortS{}}()",
            r"assoc{SortS{}}()",
            r#"assoc{}("x")"#,
            r#"idem{}("x")"#,
            r"idem{SortS{}}()",
            r#"unit{}("x")"#,
            r"unit{}()",
            r"unit{SortS{}}(a{}())",
            r"unit{}(a{SortS{}}())",
        ] {
            let report = kompile_boundary(
                &parse_definition(&make(non_exact)).expect("non-exact law/unit parses"),
                Some("M"),
            );
            assert_eq!(
                report, baseline,
                "non-exact attribute {non_exact} must be ignored as unknown"
            );
            assert!(
                !report.unjudged.iter().any(|r| {
                    matches!(
                        r.clause,
                        BoundaryClause::LawOnConstructor | BoundaryClause::UnitShapeOpen
                    )
                }),
                "non-exact attribute {non_exact} must not trigger LawOnConstructor or UnitShapeOpen"
            );
        }

        for exact_law in ["comm{}()", "assoc{}()", "idem{}()"] {
            let report = kompile_boundary(
                &parse_definition(&make(exact_law)).expect("exact law parses"),
                Some("M"),
            );
            assert_eq!(report.verdict, BoundaryVerdict::Unjudged);
            assert!(
                report
                    .unjudged
                    .iter()
                    .any(|r| r.clause == BoundaryClause::LawOnConstructor),
                "exact {exact_law} must still trigger LawOnConstructor: {report:?}"
            );
        }
    }

    #[test]
    fn non_exact_constructor_and_function_attributes_are_ignored() {
        // 1. Non-exact constructor{}("x") is not treated as a constructor.
        let ctor_case = |attr: &str| {
            format!(
                r"[]
module M
  sort SortS{{}} []
  symbol a{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol c{{}}(SortS{{}}) : SortS{{}} [{attr}]
endmodule []
"
            )
        };
        let ctor_payload = kompile_boundary(
            &parse_definition(&ctor_case(r#"constructor{}("x"), functional{}()"#)).expect("parses"),
            Some("M"),
        );
        let ctor_twin = kompile_boundary(
            &parse_definition(&ctor_case("functional{}()")).expect("parses"),
            Some("M"),
        );
        let ctor_exact = kompile_boundary(
            &parse_definition(&ctor_case("constructor{}(), functional{}()")).expect("parses"),
            Some("M"),
        );
        assert_eq!(ctor_payload.verdict, BoundaryVerdict::Outside);
        assert_eq!(ctor_payload, ctor_twin);
        assert_eq!(ctor_exact.verdict, BoundaryVerdict::Inside);

        // 2. function is read by name (t811-by-name in kore-theory.k): function{SortS{}}()
        //    and function{}("x") match function{}(), unlike the bare-only attributes.
        let fn_case = |attr: &str| {
            format!(
                r"[]
module M
  sort SortS{{}} []
  symbol a{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol f{{}}(SortS{{}}) : SortS{{}} [{attr}]
  axiom{{R}} \equals{{SortS{{}}, R}}(f{{}}(a{{}}()), a{{}}()) []
endmodule []
"
            )
        };
        let fn_sort_arg = kompile_boundary(
            &parse_definition(&fn_case("function{SortS{}}()")).expect("parses"),
            Some("M"),
        );
        let fn_str_arg = kompile_boundary(
            &parse_definition(&fn_case(r#"function{}("x")"#)).expect("parses"),
            Some("M"),
        );
        let fn_twin = kompile_boundary(&parse_definition(&fn_case("")).expect("parses"), Some("M"));
        let fn_exact = kompile_boundary(
            &parse_definition(&fn_case("function{}()")).expect("parses"),
            Some("M"),
        );
        assert_eq!(fn_sort_arg, fn_exact);
        assert_eq!(fn_str_arg, fn_exact);
        assert_eq!(fn_exact.verdict, BoundaryVerdict::Inside);
        assert!(fn_twin.unjudged.iter().any(|r| {
            r.clause
                == BoundaryClause::UnreadAxiom {
                    form: "unmarked-equation".to_owned(),
                }
        }));
    }

    #[test]
    fn non_exact_functional_injective_and_anywhere_attributes_are_ignored() {
        // 1. Non-exact functional{}("x") is ignored -> UnstatedFact(OneValue).
        let functional_case = |attr: &str| {
            format!(
                r"[]
module M
  sort SortS{{}} []
  symbol a{{}}() : SortS{{}} [constructor{{}}(){attr}]
endmodule []
"
            )
        };
        let functional_payload = kompile_boundary(
            &parse_definition(&functional_case(r#", functional{}("x")"#)).expect("parses"),
            Some("M"),
        );
        let functional_twin = kompile_boundary(
            &parse_definition(&functional_case("")).expect("parses"),
            Some("M"),
        );
        assert_eq!(functional_payload.verdict, BoundaryVerdict::Outside);
        assert_eq!(functional_payload, functional_twin);

        // 4. Non-exact injective{}("x") is ignored -> UnstatedFact(OneWay).
        let inj_case = |attr: &str| {
            format!(
                r"[]
module M
  sort SortS{{}} []
  symbol f{{}}(SortS{{}}) : SortS{{}} [functional{{}}(){attr}]
  axiom{{}} \or{{SortS{{}}}}(\exists{{SortS{{}}}}(X:SortS{{}}, f{{}}(X:SortS{{}})), \bottom{{SortS{{}}}}()) []
endmodule []
"
            )
        };
        let inj_payload = kompile_boundary(
            &parse_definition(&inj_case(r#", injective{}("x")"#)).expect("parses"),
            Some("M"),
        );
        let inj_twin = kompile_boundary(&parse_definition(&inj_case("")).expect("parses"), Some("M"));
        let inj_exact = kompile_boundary(
            &parse_definition(&inj_case(", injective{}()")).expect("parses"),
            Some("M"),
        );
        assert_eq!(inj_payload.verdict, BoundaryVerdict::Outside);
        assert_eq!(inj_payload, inj_twin);
        assert_eq!(inj_exact.verdict, BoundaryVerdict::Inside);

        // 5. Non-exact anywhere{}("x") is ignored.
        let any_case = |sym_attr: &str, ax_attr: &str| {
            format!(
                r"[]
module M
  sort SortS{{}} []
  symbol a{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol g{{}}(SortS{{}}) : SortS{{}} [functional{{}}(){sym_attr}]
  axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{SortS{{}}, R}}(g{{}}(a{{}}()), a{{}}())) [{ax_attr}]
endmodule []
"
            )
        };
        let any_payload = kompile_boundary(
            &parse_definition(&any_case(r#", anywhere{}("x")"#, r#"anywhere{}("x")"#))
                .expect("parses"),
            Some("M"),
        );
        let any_twin =
            kompile_boundary(&parse_definition(&any_case("", "")).expect("parses"), Some("M"));
        assert_eq!(any_payload, any_twin);
    }

    #[test]
    fn non_exact_simplification_and_structured_attributes_are_ignored() {
        // 1. Non-exact simplification forms are ignored (c11468's simplification{SortS{}}() and
        //    non-string arg), while declared forms simplification{}() and simplification{}("40")
        //    set the claim aside.
        for non_exact_simp in [
            "simplification{SortS{}}()",
            "simplification{}(a{}())",
            r#"simplification{}("40", "50")"#,
        ] {
            let src = minimal_inside_with(&format!("  axiom{{R}} \\bottom{{R}}() [{non_exact_simp}]"));
            let report = kompile_boundary(&parse_definition(&src).expect("parses"), Some("M"));
            assert_eq!(
                report.verdict,
                BoundaryVerdict::Unjudged,
                "non-exact {non_exact_simp} must not drop axiom as claim"
            );
            assert!(report.unjudged.iter().any(|r| {
                r.clause
                    == BoundaryClause::UnreadAxiom {
                        form: "bottom".to_owned(),
                    }
            }));
        }
        for exact_simp in [
            "simplification{}()",
            r#"simplification{}("")"#,
            r#"simplification{}("40")"#,
        ] {
            let src = minimal_inside_with(&format!("  axiom{{R}} \\bottom{{R}}() [{exact_simp}]"));
            let report = kompile_boundary(&parse_definition(&src).expect("parses"), Some("M"));
            assert_eq!(
                report.verdict,
                BoundaryVerdict::Inside,
                "declared {exact_simp} must be set aside as claim: {report:?}"
            );
        }

        // 7. Non-exact subsort, symbol-overload, and hook forms are ignored.
        let bad_subsort_payload = minimal_inside_with(
            r#"  axiom{} \top{SortT{}}() [subsort{SortS{}, SortT{}}("note")]"#,
        );
        assert_eq!(
            kompile_boundary(&parse_definition(&bad_subsort_payload).expect("parses"), Some("M"))
                .verdict,
            BoundaryVerdict::Inside
        );

        for non_exact_ovl in [
            "symbol-overload{SortS{}}(f{}(), a{}())",
            r#"symbol-overload{}("x")"#,
        ] {
            let src = minimal_inside_with(&format!("  axiom{{R}} \\top{{R}}() [{non_exact_ovl}]"));
            let report = kompile_boundary(&parse_definition(&src).expect("parses"), Some("M"));
            assert_eq!(
                report.verdict,
                BoundaryVerdict::Inside,
                "non-exact {non_exact_ovl} must be ignored as unknown: {report:?}"
            );
        }
        // Sorted member args in symbol-overload{}(f{SortS{}}(), a{}()) are recorded as
        // UnreadAxiom(overload), matching KDOVLARGS / c5502.
        let sorted_ovl = minimal_inside_with(
            "  axiom{R} \\top{R}() [symbol-overload{}(f{SortS{}}(), a{}())]",
        );
        let sorted_ovl_report =
            kompile_boundary(&parse_definition(&sorted_ovl).expect("parses"), Some("M"));
        assert_eq!(sorted_ovl_report.verdict, BoundaryVerdict::Unjudged);
        assert!(sorted_ovl_report.unjudged.iter().any(|r| {
            r.clause
                == BoundaryClause::UnreadAxiom {
                    form: "overload".to_owned(),
                }
        }));

        // Non-exact hook{SortS{}}("INT.Int") on a sort does not treat the sort as hooked.
        let hook_case = |attr: &str| {
            format!(
                r"[]
module M
  sort SortS{{}} [{attr}]
  symbol a{{}}() : SortS{{}} [functional{{}}()]
endmodule []
"
            )
        };
        let hook_sort_arg = kompile_boundary(
            &parse_definition(&hook_case(r#"hook{SortS{}}("INT.Int")"#)).expect("parses"),
            Some("M"),
        );
        let hook_twin = kompile_boundary(&parse_definition(&hook_case("")).expect("parses"), Some("M"));
        let hook_exact = kompile_boundary(
            &parse_definition(&hook_case(r#"hook{}("INT.Int")"#)).expect("parses"),
            Some("M"),
        );
        assert_eq!(hook_sort_arg, hook_twin);
        assert_eq!(hook_sort_arg.verdict, BoundaryVerdict::Unjudged);
        assert_eq!(hook_exact.verdict, BoundaryVerdict::Inside);
    }

    #[test]
    fn anywhere_key_follows_anykey_ruling_for_bound_side_unbound_distinct_and_shared_head() {
        let base_module = |anywhere_axiom: &str| {
            format!(
                r"[]
module C5787-ANYWHERE2-T818-ROOT-CLASS-APART
  sort SortS{{}} []
  sort SortT{{}} []
  symbol Lbla{{}}() : SortS{{}} [constructor{{}}()]
  symbol Lblb{{}}() : SortS{{}} [constructor{{}}()]
  symbol Lblc{{}}() : SortS{{}} [constructor{{}}()]
  symbol Lblf{{}}(SortS{{}}) : SortS{{}} [anywhere{{}}()]
  symbol Lblst{{}}(SortS{{}}) : SortT{{}} [constructor{{}}()]
  symbol Lblbad{{}}() : SortT{{}} [constructor{{}}()]
  axiom{{R}} \exists{{R}}(Val:SortS{{}}, \equals{{SortS{{}}, R}}(Val:SortS{{}}, Lbla{{}}())) [functional{{}}()]
  axiom{{R}} \exists{{R}}(Val:SortS{{}}, \equals{{SortS{{}}, R}}(Val:SortS{{}}, Lblb{{}}())) [functional{{}}()]
  axiom{{R}} \exists{{R}}(Val:SortS{{}}, \equals{{SortS{{}}, R}}(Val:SortS{{}}, Lblc{{}}())) [functional{{}}()]
  axiom{{R}} \exists{{R}}(Val:SortS{{}}, \equals{{SortS{{}}, R}}(Val:SortS{{}}, Lblf{{}}(K0:SortS{{}}))) [functional{{}}()]
  axiom{{R}} \exists{{R}}(Val:SortT{{}}, \equals{{SortT{{}}, R}}(Val:SortT{{}}, Lblst{{}}(K0:SortS{{}}))) [functional{{}}()]
  axiom{{R}} \exists{{R}}(Val:SortT{{}}, \equals{{SortT{{}}, R}}(Val:SortT{{}}, Lblbad{{}}())) [functional{{}}()]
  axiom{{}} \implies{{SortS{{}}}}(\and{{SortS{{}}}}(Lblf{{}}(X0:SortS{{}}), Lblf{{}}(Y0:SortS{{}})), Lblf{{}}(\and{{SortS{{}}}}(X0:SortS{{}}, Y0:SortS{{}}))) [constructor{{}}()]
  axiom{{}} \implies{{SortT{{}}}}(\and{{SortT{{}}}}(Lblst{{}}(X0:SortS{{}}), Lblst{{}}(Y0:SortS{{}})), Lblst{{}}(\and{{SortS{{}}}}(X0:SortS{{}}, Y0:SortS{{}}))) [constructor{{}}()]
  axiom{{}} \not{{SortS{{}}}}(\and{{SortS{{}}}}(Lbla{{}}(), Lblb{{}}())) [constructor{{}}()]
  axiom{{}} \not{{SortS{{}}}}(\and{{SortS{{}}}}(Lbla{{}}(), Lblc{{}}())) [constructor{{}}()]
  axiom{{}} \not{{SortS{{}}}}(\and{{SortS{{}}}}(Lblb{{}}(), Lblc{{}}())) [constructor{{}}()]
  axiom{{}} \not{{SortT{{}}}}(\and{{SortT{{}}}}(Lblst{{}}(X0:SortS{{}}), Lblbad{{}}())) [constructor{{}}()]
  axiom{{}} \or{{SortS{{}}}}(Lbla{{}}(), Lblb{{}}(), Lblc{{}}(), \exists{{SortS{{}}}}(X0:SortS{{}}, Lblf{{}}(X0:SortS{{}})), \bottom{{SortS{{}}}}()) [constructor{{}}()]
  axiom{{}} \or{{SortT{{}}}}(\exists{{SortT{{}}}}(X0:SortS{{}}, Lblst{{}}(X0:SortS{{}})), Lblbad{{}}(), \bottom{{SortT{{}}}}()) [constructor{{}}()]
  axiom{{}} \rewrites{{SortT{{}}}}(Lblst{{}}(Lbla{{}}()), Lblbad{{}}()) []
  {anywhere_axiom}
endmodule []
"
            )
        };

        // 1. c5787 vs c11815: premise binds X0 on f(X0) only -> f is keyed regardless of \equals order.
        let c5787_src = base_module(
            r"axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(X0:SortS{}, Lbla{}()), \top{R}())), \equals{SortS{}, R}(Lblf{}(X0:SortS{}), \and{SortS{}}(Lblc{}(), \top{SortS{}}()))) [anywhere{}()]",
        );
        let c11815_src = base_module(
            r"axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(X0:SortS{}, Lbla{}()), \top{R}())), \equals{SortS{}, R}(\and{SortS{}}(Lblc{}(), \top{SortS{}}()), Lblf{}(X0:SortS{}))) [anywhere{}()]",
        );
        let c11786_src = base_module(
            r"axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(Lbla{}(), X0:SortS{}), \top{R}())), \equals{SortS{}, R}(Lblf{}(X0:SortS{}), \and{SortS{}}(Lblc{}(), \top{SortS{}}()))) [anywhere{}()]",
        );
        let r_c5787 = kompile_boundary(&parse_definition(&c5787_src).expect("c5787"), None);
        let r_c11815 = kompile_boundary(&parse_definition(&c11815_src).expect("c11815"), None);
        let r_c11786 = kompile_boundary(&parse_definition(&c11786_src).expect("c11786"), None);
        assert_eq!(r_c5787.verdict, BoundaryVerdict::Inside);
        assert_eq!(r_c5787, r_c11815, "c5787 and its mirror c11815 must agree");
        assert_eq!(r_c5787, r_c11786, "c5787 and premise-flipped c11786 must agree");
        assert_eq!(r_c5787.conventions.congruence_apart.apart_by_class, 2);
        assert_eq!(r_c5787.conventions.congruence_apart.apart_by_congruence, 1);

        // 2. c11819 (f(a) = c) vs c11820 (c = f(a)) under \top: no single side bound and distinct
        //    heads -> no t818 key in either orientation, identical verdict and reasons.
        let c11819_src = base_module(
            r"axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(Lblf{}(Lbla{}()), Lblc{}())) [anywhere{}()]",
        );
        let c11820_src = base_module(
            r"axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(Lblc{}(), Lblf{}(Lbla{}()))) [anywhere{}()]",
        );
        let r_c11819 = kompile_boundary(&parse_definition(&c11819_src).expect("c11819"), None);
        let r_c11820 = kompile_boundary(&parse_definition(&c11820_src).expect("c11820"), None);
        assert_eq!(r_c11819.verdict, BoundaryVerdict::Unjudged);
        assert_eq!(r_c11819, r_c11820, "c11819 and its mirror c11820 must agree");
        assert_eq!(
            r_c11819.conventions.congruence_apart,
            CongruenceApartCounts::default()
        );
        assert!(r_c11819.outside.is_empty());
        assert_eq!(r_c11819.unjudged.len(), 1);
        assert_eq!(
            r_c11819.unjudged[0].clause,
            BoundaryClause::EvaluatedFactUnstated(BoundaryFact::Apart)
        );
        assert_eq!(
            r_c11819.unjudged[0].symbols,
            vec!["Lblf", "Lbla", "Lblb", "Lblc"]
        );

        // 3. Unbound shared-head f(a) = f(b) under \top -> key is shared head f, Inside.
        let shared_src = base_module(
            r"axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(Lblf{}(Lbla{}()), Lblf{}(Lblb{}()))) [anywhere{}()]",
        );
        let r_shared = kompile_boundary(&parse_definition(&shared_src).expect("shared"), None);
        assert_eq!(r_shared.verdict, BoundaryVerdict::Inside);
        assert_eq!(r_shared.conventions.congruence_apart.apart_by_class, 3);
        assert_eq!(r_shared.repairs.len(), 1);
        assert_eq!(r_shared.repairs[0].entry, "same-head-anywhere-injective");
    }

    #[test]
    fn real_c5787_and_c11815_controls_match_inside() {
        let controls = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics/kore/controls");
        let c5787_path = controls
            .join("c5787-anywhere2-t818-root-class-apart/c5787-anywhere2-t818-root-class-apart.kore");
        let c11815_path = controls
            .join("c11815-anywhere-key-bound-side-second/c11815-anywhere-key-bound-side-second.kore");
        if c5787_path.exists() && c11815_path.exists() {
            let r_c5787 = kompile_boundary(
                &parse_definition(&std::fs::read_to_string(&c5787_path).expect("read c5787"))
                    .expect("parse c5787"),
                None,
            );
            let r_c11815 = kompile_boundary(
                &parse_definition(&std::fs::read_to_string(&c11815_path).expect("read c11815"))
                    .expect("parse c11815"),
                None,
            );
            assert_eq!(r_c5787.verdict, BoundaryVerdict::Inside);
            assert_eq!(r_c5787, r_c11815);
        }
    }

    #[test]
    fn normalize_idem_and_vacuous_pattern_rules() {
        let parse_pat = |pat: &str| {
            let src = format!("[]\nmodule M\n  axiom{{}} {pat} []\nendmodule []\n");
            let def = parse_definition(&src).expect("pattern definition parses");
            let Sentence::Axiom { pattern, .. } = &def.modules[0].sentences[0] else {
                panic!("expected axiom sentence");
            };
            pattern.as_ref().clone()
        };

        // 1. Idempotent \and and \or collapse to the single operand.
        assert_eq!(
            normalize_idem_and_vacuous(&parse_pat(r"\and{SortS{}}(a{}(), a{}())")),
            parse_pat(r"a{}()")
        );
        assert_eq!(
            normalize_idem_and_vacuous(&parse_pat(r"\or{SortS{}}(a{}(), a{}())")),
            parse_pat(r"a{}()")
        );

        // 2. Nested same-sort \and/\or flatten and deduplicate in first-occurrence order.
        assert_eq!(
            normalize_idem_and_vacuous(&parse_pat(
                r"\and{SortS{}}(a{}(), \and{SortS{}}(a{}(), b{}()))"
            )),
            parse_pat(r"\and{SortS{}}(a{}(), b{}())")
        );
        assert_eq!(
            normalize_idem_and_vacuous(&parse_pat(
                r"\and{SortS{}}(\and{SortS{}}(a{}(), b{}()), a{}())"
            )),
            parse_pat(r"\and{SortS{}}(a{}(), b{}())")
        );
        assert_eq!(
            normalize_idem_and_vacuous(&parse_pat(
                r"\or{SortS{}}(a{}(), \or{SortS{}}(a{}(), \bottom{SortS{}}()))"
            )),
            parse_pat(r"\or{SortS{}}(a{}(), \bottom{SortS{}}())")
        );

        // 3. Vacuous \exists drops; non-vacuous \exists is preserved.
        assert_eq!(
            normalize_idem_and_vacuous(&parse_pat(r"\exists{SortS{}}(X:SortT{}, c{}())")),
            parse_pat(r"c{}()")
        );
        let non_vacuous = parse_pat(r"\exists{SortS{}}(X:SortT{}, f{}(X:SortT{}))");
        assert_eq!(normalize_idem_and_vacuous(&non_vacuous), non_vacuous);

        // 4. Shadowed \exists drops only the outer vacuous binder and preserves the inner one.
        assert_eq!(
            normalize_idem_and_vacuous(&parse_pat(
                r"\exists{SortS{}}(X:SortT{}, \exists{SortS{}}(X:SortT{}, f{}(X:SortT{})))"
            )),
            parse_pat(r"\exists{SortS{}}(X:SortT{}, f{}(X:SortT{}))")
        );

        // 5. Same variable name with distinct sort does not shadow the outer binder.
        assert_eq!(
            normalize_idem_and_vacuous(&parse_pat(
                r"\exists{SortS{}}(X:SortT{}, \exists{SortS{}}(X:SortU{}, f{}(X:SortT{})))"
            )),
            parse_pat(r"\exists{SortS{}}(X:SortT{}, f{}(X:SortT{}))")
        );

        // 6. Large (> 16 operand) deduplication preserves first-occurrence order.
        let mut ops: Vec<String> = (0..20).map(|i| format!("c{i}{{}}()")).collect();
        ops.push("c3{}()".to_owned());
        ops.push("c0{}()".to_owned());
        ops.push("c19{}()".to_owned());
        let expected_ops: Vec<String> = (0..20).map(|i| format!("c{i}{{}}()")).collect();
        assert_eq!(
            normalize_idem_and_vacuous(&parse_pat(&format!(
                r"\or{{SortS{{}}}}({})",
                ops.join(", ")
            ))),
            parse_pat(&format!(r"\or{{SortS{{}}}}({})", expected_ops.join(", ")))
        );
    }

    #[test]
    fn boundary_normalizes_vacuous_exists_and_idempotent_or_no_junk() {
        // 1. Vacuous \exists inside no-junk matches its twin (THEORY fe7 vs fe5).
        let fe_case = |nojunk_d: &str| {
            format!(
                r"[]
module P
  sort SortD{{}} []
  sort SortT{{}} []
  symbol Lblc{{}}() : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lble{{}}() : SortD{{}} [function{{}}(), functional{{}}(), total{{}}()]
  symbol Lblt{{}}(SortD{{}}) : SortT{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblu{{}}() : SortT{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lblc{{}}())) [functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lble{{}}())) [functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortT{{}}, \equals{{SortT{{}}, R}} (Val:SortT{{}}, Lblt{{}}(K0:SortD{{}}))) [functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortT{{}}, \equals{{SortT{{}}, R}} (Val:SortT{{}}, Lblu{{}}())) [functional{{}}()]
  axiom{{}} \not{{SortT{{}}}} (\and{{SortT{{}}}} (Lblt{{}}(X0:SortD{{}}), Lblu{{}}())) [constructor{{}}()]
  axiom{{}} \implies{{SortT{{}}}} (\and{{SortT{{}}}} (Lblt{{}}(X0:SortD{{}}), Lblt{{}}(Y0:SortD{{}})), Lblt{{}}(\and{{SortD{{}}}} (X0:SortD{{}}, Y0:SortD{{}}))) [constructor{{}}()]
  {nojunk_d}
  axiom{{}} \or{{SortT{{}}}} (\exists{{SortT{{}}}} (X0:SortD{{}}, Lblt{{}}(X0:SortD{{}})), Lblu{{}}(), \bottom{{SortT{{}}}}()) [constructor{{}}()]
  axiom{{}} \rewrites{{SortT{{}}}} (Lblt{{}}(Lblc{{}}()), Lblu{{}}()) []
endmodule []
"
            )
        };
        let fe5_report = kompile_boundary(
            &parse_definition(&fe_case(
                r"axiom{} \or{SortD{}} (Lblc{}(), \bottom{SortD{}}()) [constructor{}()]",
            ))
            .expect("fe5 parses"),
            Some("P"),
        );
        assert_eq!(fe5_report.verdict, BoundaryVerdict::Inside);

        for (label, axiom) in [
            (
                "fe7 vacuous exists",
                r"axiom{} \or{SortD{}} (\exists{SortD{}} (X:SortT{}, Lblc{}()), \bottom{SortD{}}()) [constructor{}()]",
            ),
            (
                "fe6 repeated disjunct",
                r"axiom{} \or{SortD{}} (Lblc{}(), Lblc{}(), \bottom{SortD{}}()) [constructor{}()]",
            ),
            (
                "n1 nested or",
                r"axiom{} \or{SortD{}} (Lblc{}(), \or{SortD{}} (Lblc{}(), \bottom{SortD{}}())) [constructor{}()]",
            ),
            (
                "n2 two copies no bottom",
                r"axiom{} \or{SortD{}} (Lblc{}(), Lblc{}()) [constructor{}()]",
            ),
            (
                "vacuous exists beside copy",
                r"axiom{} \or{SortD{}} (\exists{SortD{}} (X:SortT{}, Lblc{}()), Lblc{}(), \bottom{SortD{}}()) [constructor{}()]",
            ),
        ] {
            let report = kompile_boundary(
                &parse_definition(&fe_case(axiom)).expect(label),
                Some("P"),
            );
            assert_eq!(
                report, fe5_report,
                "{label} must classify identically to fe5 twin"
            );
        }

        // Bare non-disjunctive application axiom without \or stays Unjudged.
        let bare_report = kompile_boundary(
            &parse_definition(&fe_case(r"axiom{} Lblc{}() [constructor{}()]"))
                .expect("bare parses"),
            Some("P"),
        );
        assert_eq!(bare_report.verdict, BoundaryVerdict::Unjudged);
        assert!(bare_report.unjudged.iter().any(|r| {
            r.clause
                == BoundaryClause::UnreadAxiom {
                    form: "application".to_owned(),
                }
        }));

        // 2. Shadowed binder in no-junk matches single-binder twin.
        let shadowed_nojunk = r"[]
module M
  sort SortS{} []
  sort SortT{} []
  symbol f{}(SortT{}) : SortS{} [functional{}(), injective{}()]
  symbol t{}() : SortT{} [constructor{}(), functional{}()]
  axiom{} \or{SortS{}}(\exists{SortS{}}(X:SortT{}, \exists{SortS{}}(X:SortT{}, f{}(X:SortT{}))), \bottom{SortS{}}()) []
endmodule []
";
        let plain_nojunk = r"[]
module M
  sort SortS{} []
  sort SortT{} []
  symbol f{}(SortT{}) : SortS{} [functional{}(), injective{}()]
  symbol t{}() : SortT{} [constructor{}(), functional{}()]
  axiom{} \or{SortS{}}(\exists{SortS{}}(X:SortT{}, f{}(X:SortT{})), \bottom{SortS{}}()) []
endmodule []
";
        let r_shadowed =
            kompile_boundary(&parse_definition(shadowed_nojunk).expect("shadowed"), Some("M"));
        let r_plain =
            kompile_boundary(&parse_definition(plain_nojunk).expect("plain"), Some("M"));
        assert_eq!(r_plain.verdict, BoundaryVerdict::Inside);
        assert_eq!(r_shadowed, r_plain);
    }

    #[test]
    fn boundary_normalizes_idempotent_and_apart_and_rewrites_guard() {
        // 1. Repeated \and operand in apart axiom matches deduplicated twin (THEORY g2 vs p00-smoke).
        let g2_case = |apart_axiom: &str| {
            format!(
                r#"[]
module P
  sort SortKItem{{}} []
  sort SortT{{}} []
  hooked-sort SortSet{{}} [concat{{}}(Lblcat{{}}()), element{{}}(Lblel{{}}()), hook{{}}("SET.Set"), unit{{}}(Lblunit{{}}())]
  symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
  symbol Lbla{{}}() : SortKItem{{}} []
  symbol Lbls1{{}}() : SortSet{{}} []
  symbol Lbls2{{}}() : SortSet{{}} []
  symbol Lblst{{}}(SortSet{{}}) : SortT{{}} [constructor{{}}()]
  symbol Lbldone{{}}() : SortT{{}} [constructor{{}}()]
  hooked-symbol Lblunit{{}}() : SortSet{{}} [function{{}}(), functional{{}}(), hook{{}}("SET.unit"), total{{}}()]
  hooked-symbol Lblel{{}}(SortKItem{{}}) : SortSet{{}} [function{{}}(), functional{{}}(), hook{{}}("SET.element"), total{{}}()]
  hooked-symbol Lblcat{{}}(SortSet{{}}, SortSet{{}}) : SortSet{{}} [function{{}}(), hook{{}}("SET.concat"), idem{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortKItem{{}}, \equals{{SortKItem{{}}, R}} (Val:SortKItem{{}}, Lbla{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortSet{{}}, \equals{{SortSet{{}}, R}} (Val:SortSet{{}}, Lbls1{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortSet{{}}, \equals{{SortSet{{}}, R}} (Val:SortSet{{}}, Lbls2{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortT{{}}, \equals{{SortT{{}}, R}} (Val:SortT{{}}, Lblst{{}}(K0:SortSet{{}}))) []
  axiom{{R}} \exists{{R}} (Val:SortT{{}}, \equals{{SortT{{}}, R}} (Val:SortT{{}}, Lbldone{{}}())) []
  {apart_axiom}
  axiom{{}} \implies{{SortT{{}}}} (\and{{SortT{{}}}} (Lblst{{}}(X0:SortSet{{}}), Lblst{{}}(Y0:SortSet{{}})), Lblst{{}}(\and{{SortSet{{}}}} (X0:SortSet{{}}, Y0:SortSet{{}}))) [constructor{{}}()]
  axiom{{}} \or{{SortT{{}}}} (\exists{{SortT{{}}}} (X0:SortSet{{}}, Lblst{{}}(X0:SortSet{{}})), Lbldone{{}}(), \bottom{{SortT{{}}}}()) [constructor{{}}()]
  axiom{{}} \or{{SortKItem{{}}}} (Lbla{{}}(), \bottom{{SortKItem{{}}}}()) [constructor{{}}()]
  axiom{{}} \rewrites{{SortT{{}}}} (Lblst{{}}(Lbls1{{}}()), Lbldone{{}}()) []
endmodule []
"#
            )
        };
        let p00_def = parse_definition(&g2_case(
            r"axiom{} \not{SortT{}} (\and{SortT{}} (Lblst{}(X0:SortSet{}), Lbldone{}())) [constructor{}()]",
        ))
        .expect("p00 parses");
        let p00_report = kompile_boundary(&p00_def, Some("P"));
        let p00_facts = stated_fact_axioms(&p00_def, Some("P"));
        assert_eq!(p00_report.verdict, BoundaryVerdict::Inside);

        for (label, axiom) in [
            (
                "g2 repeated operand",
                r"axiom{} \not{SortT{}} (\and{SortT{}} (Lblst{}(X0:SortSet{}), Lbldone{}(), Lbldone{}())) [constructor{}()]",
            ),
            (
                "nested repeated and",
                r"axiom{} \not{SortT{}} (\and{SortT{}} (Lblst{}(X0:SortSet{}), \and{SortT{}} (Lblst{}(X0:SortSet{}), Lbldone{}()))) [constructor{}()]",
            ),
            (
                "first operand repeated at end",
                r"axiom{} \not{SortT{}} (\and{SortT{}} (Lblst{}(X0:SortSet{}), Lbldone{}(), Lblst{}(X0:SortSet{}))) [constructor{}()]",
            ),
        ] {
            let def = parse_definition(&g2_case(axiom)).expect(label);
            let report = kompile_boundary(&def, Some("P"));
            let facts = stated_fact_axioms(&def, Some("P"));
            assert_eq!(report, p00_report, "{label} boundary must match p00 twin");
            assert_eq!(facts, p00_facts, "{label} stated_fact_axioms must match p00 twin");
        }

        // 4. \not(\and(done, done)) collapses to \not(done) — NOT an apart axiom!
        let self_and_def = parse_definition(&g2_case(
            r"axiom{} \not{SortT{}} (\and{SortT{}} (Lbldone{}(), Lbldone{}())) [constructor{}()]",
        ))
        .expect("self-and parses");
        let self_and_report = kompile_boundary(&self_and_def, Some("P"));
        assert_eq!(self_and_report.verdict, BoundaryVerdict::Unjudged);
        assert!(self_and_report.unjudged.iter().any(|r| {
            r.clause
                == BoundaryClause::UnreadAxiom {
                    form: "not".to_owned(),
                }
        }));
        assert!(
            !stated_fact_axioms(&self_and_def, Some("P"))
                .iter()
                .any(|a| matches!(a.fact, Some(StatedFact::Apart { .. })))
        );

        // 5. \and(\rewrites(..), \rewrites(..)) is not promoted to a rewrite axiom.
        let wrapped_rw = minimal_inside_with(
            r"  axiom{} \and{SortS{}}(\rewrites{SortS{}}(a{}(), b{}()), \rewrites{SortS{}}(a{}(), b{}())) []",
        );
        let wrapped_rw_report = kompile_boundary(
            &parse_definition(&wrapped_rw).expect("wrapped rw parses"),
            Some("M"),
        );
        assert_eq!(wrapped_rw_report.verdict, BoundaryVerdict::Unjudged);
        assert!(wrapped_rw_report.unjudged.iter().any(|r| {
            r.clause
                == BoundaryClause::UnreadAxiom {
                    form: "rewrites".to_owned(),
                }
        }));
    }

    #[test]
    fn unit_shape_reads_common_lower_sort_as_other_not_void() {
        // Common lower sort D < A and D < R: operand sort A shares lower bound D with result
        // sort R, so `op : A x A -> R [unit(e)]` with `e : A` is UnitShape::Other (not Void).
        let src = r"[]
module M
  sort SortD{} []
  sort SortA{} []
  sort SortR{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{S} \equals{SortA{}, S}(inj{SortD{}, SortA{}}(X:SortD{}), inj{SortD{}, SortA{}}(X:SortD{})) [subsort{SortD{}, SortA{}}()]
  axiom{S} \equals{SortR{}, S}(inj{SortD{}, SortR{}}(X:SortD{}), inj{SortD{}, SortR{}}(X:SortD{})) [subsort{SortD{}, SortR{}}()]
  symbol e{}() : SortA{} [functional{}(), constructor{}()]
  symbol op{}(SortA{}, SortA{}) : SortR{} [unit{}(e{}())]
endmodule []
";
        let def = parse_definition(src).expect("common-lower-sort def parses");
        let decls = Declarations::indexed(&def);
        assert_eq!(
            unit_shape(&decls, "op"),
            Some(UnitShape::Other),
            "common lower sort D < A, D < R must classify as UnitShape::Other, not Void"
        );
    }

    /// Attribute spellings and whether `claimForm` (`kore-theory.k:122-143`) reads them as claims.
    const CLAIM_FORM_TABLE: [(&str, bool); 12] = [
        ("simplification{}()", true),
        (r#"simplification{}("")"#, true),
        (r#"simplification{}("40")"#, true),
        (r#"simplification{}("\x34\x30")"#, true),
        (r#"simplification{}("note")"#, false),
        (r#"simplification{}("4 0")"#, false),
        (r#"simplification{}("-1")"#, false),
        (r#"simplification{}("\x61")"#, false),
        ("simplification{SortS{}}()", false),
        ("simplification{}(a{}())", false),
        (r#"simplification{}("40", "50")"#, false),
        ("simplification{SortS{}}(\"40\")", false),
    ];

    #[test]
    fn is_claim_matches_claim_form_table() {
        for (attr, expected) in CLAIM_FORM_TABLE {
            let src = minimal_inside_with(&format!("  axiom{{R}} \\bottom{{R}}() [{attr}]"));
            let def = parse_definition(&src).expect("claim-form case parses");
            let axiom = def.modules[0]
                .sentences
                .last()
                .expect("fixture ends with the claim axiom");
            assert_eq!(is_claim(axiom.attributes()), expected, "is_claim on {attr}");
            let report = kompile_boundary(&def, Some("M"));
            let want = if expected {
                BoundaryVerdict::Inside
            } else {
                BoundaryVerdict::Unjudged
            };
            assert_eq!(report.verdict, want, "verdict for {attr}: {report:?}");
        }
    }

    #[test]
    fn non_numeral_simplification_string_does_not_hide_equated_constructor() {
        let src = minimal_inside_with(
            r#"  axiom{R} \equals{SortS{}, R}(a{}(), b{}()) [simplification{}("note")]"#,
        );
        let report = kompile_boundary(&parse_definition(&src).expect("parses"), Some("M"));
        assert_eq!(report.verdict, BoundaryVerdict::Outside, "{report:?}");
        assert!(
            report
                .outside
                .iter()
                .any(|r| r.clause == BoundaryClause::EquatedConstructor),
            "{report:?}"
        );

        let claim = minimal_inside_with(
            r#"  axiom{R} \equals{SortS{}, R}(a{}(), b{}()) [simplification{}("40")]"#,
        );
        let claim_report = kompile_boundary(&parse_definition(&claim).expect("parses"), Some("M"));
        assert_eq!(claim_report.verdict, BoundaryVerdict::Inside, "{claim_report:?}");
    }

    fn anywhere_conjunct_module(axioms: &str) -> String {
        format!(
            r"[]
module M
  sort SortS{{}} []
  symbol Lbla{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblb{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblf{{}}(SortS{{}}) : SortS{{}} [anywhere{{}}()]
{axioms}
endmodule []
"
        )
    }

    #[test]
    fn anywhere_conjunct_does_not_exempt_sibling_equations() {
        let bundled = anywhere_conjunct_module(
            r"  axiom{R} \implies{R}(\top{R}(), \and{R}(\equals{SortS{}, R}(Lblf{}(Lbla{}()), Lblf{}(Lblb{}())), \equals{SortS{}, R}(Lbla{}(), Lblb{}()))) [anywhere{}()]",
        );
        let split = anywhere_conjunct_module(
            r"  axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(Lblf{}(Lbla{}()), Lblf{}(Lblb{}()))) [anywhere{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(Lbla{}(), Lblb{}())) []",
        );
        for (label, src) in [("bundled", bundled), ("split", split)] {
            let report = kompile_boundary(&parse_definition(&src).expect("parses"), Some("M"));
            assert_eq!(report.verdict, BoundaryVerdict::Outside, "{label}: {report:?}");
            assert!(
                report.outside.iter().any(|r| {
                    r.clause == BoundaryClause::EquatedConstructor
                        && r.symbols.iter().any(|s| s == "Lbla")
                }),
                "{label}: the constructor equation must be read: {report:?}"
            );
        }
    }

    #[test]
    fn set_aside_is_keyed_per_equation_ordinal() {
        let mut set_aside = SetAside::default();
        set_aside.insert_equation(("M", 3), 0);
        set_aside.insert(("M", 4));
        assert!(set_aside.equation("M", 3, 0));
        assert!(!set_aside.equation("M", 3, 1));
        assert!(!set_aside.sentence("M", 3));
        assert!(set_aside.sentence("M", 4));
        assert!(set_aside.equation("M", 4, 7));
        assert!(!set_aside.equation("N", 3, 0));
    }

    #[test]
    fn bare_top_axiom_is_set_aside_and_never_unread() {
        let report = kompile_boundary(
            &parse_definition(&minimal_inside_with("  axiom{R} \\top{R}() []")).expect("parses"),
            Some("M"),
        );
        assert!(
            !report.unjudged.iter().any(|r| r.clause
                == BoundaryClause::UnreadAxiom {
                    form: "top".to_owned()
                }),
            "{report:?}"
        );
        assert_eq!(report.verdict, BoundaryVerdict::Inside);
    }
}
