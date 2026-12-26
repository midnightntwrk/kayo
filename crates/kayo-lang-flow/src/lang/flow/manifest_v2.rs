#![forbid(unsafe_code)]
//! Manifest v2: disjoint case ownership (`[[corpus]]`, `[[case]]`), read-only domains
//! (`[domain.<name>]`), unified `[[subject]]` entries, and domain-scoped analyses.
//!
//! Resolution runs once per manifest load.
//! It expands every `[[corpus]]` into explicit entries, then records each entry's membership in
//! every declared domain as a [`CaseScope`], so later stages never re-evaluate a predicate.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use globset::GlobSet;
use regex_automata::Input;
use regex_automata::hybrid::dfa::{self, DFA};
use serde::{Deserialize, Serialize};
use serde::de::{MapAccess, Visitor, value::MapAccessDeserializer};

use super::{
    Domain, GapPin, KayoFlowCaseEntry, KayoFlowEntryBudget, KayoFlowManifest, SourceProjection,
};
use crate::lang::audit::review::{ensure_confined, resolve_confined_path, validate_case_id};
use crate::lang::compare::CompareLeg;
use crate::lang::corpus::{CorpusSource, compile_globs, slash_path};

/// Largest `call_depth` a manifest may request; it bounds evaluator stack memory.
pub const MAX_CALL_DEPTH: usize = 8192;

/// Normative limits (`call_fuel`, `call_depth`, `machine_steps`); host limits are rejected.
pub type NormativeBudgetSpec = KayoFlowEntryBudget;

const ALL_DOMAIN: &str = "all";

/// Reference oracles accepted by `[[subject]] role = "oracle"`.
const ORACLE_KINDS: &[&str] = &[
    "none",
    "expected",
    "command",
    "kayo-dsl",
    "kayo-dsl-eval",
    "kayo-dsl-check",
    "kayo-dsl-elab",
    "kayo-dsl-modules",
    "kayo-dsl-fmt",
    "wasmtime",
    "rustc",
];

/// `[[corpus]]`: the owner of every file its globs discover.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CorpusSpec {
    /// Corpus name, which is also a domain name.
    pub name: String,
    /// Manifest-relative glob; `*` does not cross `/`.
    #[serde(default)]
    pub glob: Option<String>,
    /// Further manifest-relative globs.
    #[serde(default)]
    pub globs: Vec<String>,
    /// Globs of files and directories that the corpus does not own.
    #[serde(default)]
    pub exclude: Vec<String>,
    /// Tags of every discovered case.
    #[serde(default)]
    pub tags: Vec<String>,
    /// TOML index from case ID or manifest-relative path to [`CaseExpectation`].
    #[serde(default)]
    pub expectations: Option<PathBuf>,
    /// Extension that replaces the case file's extension to name its expected-outcome sidecar.
    #[serde(default)]
    pub expect_ext: Option<String>,
    /// Normative limits of every discovered case.
    #[serde(default)]
    pub budget: Option<NormativeBudgetSpec>,
}

/// One case of an `expectations` index.
#[derive(Debug, Clone, Default, PartialEq, Eq, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct CaseExpectation {
    /// Expected canonical outcome.
    pub expect: Option<String>,
    /// Declared unimplemented behavior.
    pub gap: Option<GapPin>,
    /// Waiver reason.
    pub waive: Option<String>,
    /// Tags added to the corpus tags.
    pub tags: Vec<String>,
    /// Normative limits resolved over the corpus `budget`.
    pub budget: Option<NormativeBudgetSpec>,
}

/// A set of cases: `"all"`, a corpus or `[domain.<name>]` name, or an inline predicate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DomainExpr {
    /// `"all"`, a `[[corpus]]` name, or a `[domain.<name>]` name.
    Named(String),
    /// Inline predicate table.
    Predicate(Box<DomainPredicate>),
}

impl DomainExpr {
    fn is_all(&self) -> bool {
        matches!(self, Self::Named(name) if name == ALL_DOMAIN)
    }
}

impl Default for DomainExpr {
    fn default() -> Self {
        Self::Named(ALL_DOMAIN.to_owned())
    }
}

impl fmt::Display for DomainExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Named(name) => write!(f, "`{name}`"),
            Self::Predicate(_) => f.write_str("inline predicate"),
        }
    }
}

impl<'de> Deserialize<'de> for DomainExpr {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct ExprVisitor;
        impl<'de> Visitor<'de> for ExprVisitor {
            type Value = DomainExpr;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a domain name or a domain predicate table")
            }

            fn visit_str<E: serde::de::Error>(self, name: &str) -> Result<DomainExpr, E> {
                Ok(DomainExpr::Named(name.to_owned()))
            }

            fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<DomainExpr, A::Error> {
                DomainPredicate::deserialize(MapAccessDeserializer::new(map))
                    .map(|p| DomainExpr::Predicate(Box::new(p)))
            }
        }
        deserializer.deserialize_any(ExprVisitor)
    }
}

/// Read-only case predicate; a case matches when it satisfies every declared criterion.
#[derive(Debug, Clone, Default, PartialEq, Eq, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct DomainPredicate {
    /// Owning corpus.
    pub corpus: Option<String>,
    /// Alternative owning corpora.
    pub corpora: Vec<String>,
    /// Glob over the manifest-relative paths of the case.
    pub glob: Option<String>,
    /// Alternative globs.
    pub globs: Vec<String>,
    /// Globs that no path of the case may match.
    pub exclude_glob: Vec<String>,
    /// Unanchored regular expression over the case ID and its manifest-relative paths.
    pub regex: Option<String>,
    /// Tags the case must all have.
    pub tags: Vec<String>,
    /// Tags of which the case must have at least one.
    pub any_tags: Vec<String>,
    /// Tags the case must not have.
    pub exclude_tags: Vec<String>,
    /// Input shape.
    pub shape: Option<Domain>,
    /// Explicit case IDs.
    pub cases: Vec<String>,
    /// Domains of which at least one must match.
    pub any: Vec<DomainExpr>,
    /// Domains that must all match.
    pub all: Vec<DomainExpr>,
}

/// Role of a `[[subject]]`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum SubjectRole {
    /// Backend that evaluates the specification.
    #[default]
    Spec,
    /// Independent reference that supplies the expected outcome.
    Oracle,
    /// Backend that evaluates the corpus program itself.
    Object,
}

impl fmt::Display for SubjectRole {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Spec => "spec",
            Self::Oracle => "oracle",
            Self::Object => "object",
        })
    }
}

/// `[[subject]]`: one participant in the comparison and the cases it runs on.
#[derive(Debug, Clone, Default, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SubjectSpec {
    /// Subject name (defaults to `kind`).
    #[serde(default)]
    pub name: Option<String>,
    /// Backend or oracle kind.
    pub kind: String,
    /// Role in the comparison.
    #[serde(default)]
    pub role: SubjectRole,
    /// Cases on which the subject runs.
    #[serde(default)]
    pub domain: DomainExpr,
    /// Run Z3 proof obligations of the corpus programs in `domain` (`role = "object"`).
    #[serde(default)]
    pub prove: bool,
    /// Host deadline of one `kore-lean` batch or `command` query; other kinds do not enforce it.
    #[serde(default)]
    pub time_ms: Option<u64>,
    /// Host worker limit of object and mutation workers.
    #[serde(default)]
    pub jobs: Option<usize>,
    /// Host memory limit in MiB. Accepted but not enforced.
    #[serde(default)]
    pub memory_mb: Option<u64>,
    /// Argv of a `command` oracle.
    #[serde(default)]
    pub cmd: Vec<String>,
}

impl SubjectSpec {
    /// The declared name, or the kind.
    #[must_use]
    pub fn label(&self) -> &str {
        self.name.as_deref().unwrap_or(&self.kind)
    }

    fn leg(&self) -> Option<CompareLeg> {
        (self.role != SubjectRole::Oracle)
            .then(|| CompareLeg::parse_name(&self.kind).ok())
            .flatten()
    }

    fn validate(&self) -> Result<(), String> {
        let ctx = format!("[[subject]] `{}`", self.label());
        if self.label().trim().is_empty() {
            return Err("[[subject]] has an empty `name`".to_owned());
        }
        if self.role == SubjectRole::Oracle {
            if !ORACLE_KINDS.contains(&self.kind.as_str()) {
                return Err(format!(
                    "{ctx} has unknown oracle kind `{}` (expected one of: {})",
                    self.kind,
                    ORACLE_KINDS.join(", ")
                ));
            }
        } else {
            CompareLeg::parse_name(&self.kind)
                .map_err(|e| format!("{ctx} with role `{}`: {e}", self.role))?;
        }
        if (self.kind == "command") == self.cmd.is_empty() {
            return Err(format!("{ctx}: `cmd` is required by, and only valid for, kind `command`"));
        }
        if self.prove && self.role != SubjectRole::Object {
            return Err(format!("{ctx}: `prove` requires role `object`"));
        }
        if self.time_ms == Some(0) || self.jobs == Some(0) || self.memory_mb == Some(0) {
            return Err(format!("{ctx}: host limits must be positive"));
        }
        Ok(())
    }
}

/// Relation asserted across projections by a `[[check]]` entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CheckRelation {
    /// Every listed projection must produce the same projected outcome on each in-domain case.
    Equal,
}

impl CheckRelation {
    /// Canonical `snake_case` name of this relation.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Equal => "equal",
        }
    }
}

impl fmt::Display for CheckRelation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Domain-scoped cross-projection `[[check]]` entry in `hillclimb.toml`.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CheckSpec {
    /// Stable check name.
    pub name: String,
    /// Optional plain-English explanation of what this check asserts.
    #[serde(default)]
    pub description: String,
    /// Cases this check evaluates on (default: `"all"`).
    #[serde(default)]
    pub domain: DomainExpr,
    /// Relation asserted across the listed projections.
    pub relation: CheckRelation,
    /// Names of the `[[projection]]` entries compared by this check.
    pub projections: Vec<String>,
    /// Optional waiver reason for a known disagreement or inconclusive result.
    #[serde(default)]
    pub waive: Option<String>,
}

/// An analysis section whose only setting is the domain it runs on.
#[derive(Debug, Clone, Default, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScopeSection {
    /// Cases the analysis covers.
    #[serde(default)]
    pub domain: DomainExpr,
}

/// The `domain` key of `[coverage]`; its other keys are parsed as `CoverageConfig`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Deserialize)]
pub struct CoverageScope {
    /// Cases that are instrumented and may witness coverage.
    #[serde(default)]
    pub domain: DomainExpr,
}

/// Resolved domain memberships of one case.
///
/// The default scope belongs to every domain.
#[derive(Debug, Clone, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent memberships in the analysis domains"
)]
pub struct CaseScope {
    /// Membership in each `[[subject]]` domain, by manifest index.
    pub subjects: Vec<bool>,
    /// Membership in each `[[projection]]` domain, by manifest index.
    pub projections: Vec<bool>,
    /// Membership in each `[[check]]` domain, by manifest index.
    pub checks: Vec<bool>,
    /// Membership in `[coverage].domain`.
    pub coverage: bool,
    /// Membership in `[mutations].domain`.
    pub mutations: bool,
    /// Membership in `[proofs].domain`.
    pub proofs: bool,
    /// Membership in `[review].domain`.
    pub review: bool,
}

impl Default for CaseScope {
    fn default() -> Self {
        Self {
            subjects: Vec::new(),
            projections: Vec::new(),
            checks: Vec::new(),
            coverage: true,
            mutations: true,
            proofs: true,
            review: true,
        }
    }
}

impl CaseScope {
    fn subject(&self, index: usize) -> bool {
        self.subjects.get(index).copied().unwrap_or(true)
    }

    pub(crate) fn projection(&self, index: usize) -> bool {
        self.projections.get(index).copied().unwrap_or(true)
    }

    pub(crate) fn check(&self, index: usize) -> bool {
        self.checks.get(index).copied().unwrap_or(true)
    }
}

/// The attributes of a case that domain predicates may read.
#[derive(Debug, Clone)]
pub struct ExpandedCase<'a> {
    /// Case ID.
    pub id: &'a str,
    /// Owning corpus.
    pub corpus: Option<&'a str>,
    /// Case tags.
    pub tags: &'a [String],
    /// `Single` or `Modules`.
    pub shape: Domain,
    /// Manifest-relative `/`-separated paths.
    pub paths: Vec<String>,
}

impl<'a> From<&'a KayoFlowCaseEntry> for ExpandedCase<'a> {
    fn from(entry: &'a KayoFlowCaseEntry) -> Self {
        let modules = entry.modules();
        Self {
            id: &entry.id,
            corpus: entry.corpus.as_deref(),
            tags: &entry.tags,
            shape: if modules { Domain::Modules } else { Domain::Single },
            paths: std::iter::once(&entry.file)
                .filter(|file| !file.as_os_str().is_empty())
                .chain(&entry.files)
                .chain(&entry.project)
                .map(|path| slash_path(path))
                .collect(),
        }
    }
}

#[derive(Debug, Clone)]
enum CompiledDomain {
    All,
    Corpus(String),
    Predicate(Arc<CompiledPredicate>),
}

#[derive(Debug)]
struct CompiledPredicate {
    corpora: Vec<String>,
    globs: Option<GlobSet>,
    exclude: GlobSet,
    regex: Option<DFA>,
    tags: Vec<String>,
    any_tags: Vec<String>,
    exclude_tags: Vec<String>,
    shape: Option<Domain>,
    cases: Vec<String>,
    any: Vec<CompiledDomain>,
    all: Vec<CompiledDomain>,
}

impl CompiledDomain {
    fn matches(&self, case: &ExpandedCase<'_>) -> Result<bool, String> {
        match self {
            Self::All => Ok(true),
            Self::Corpus(name) => Ok(case.corpus == Some(name)),
            Self::Predicate(predicate) => predicate.matches(case),
        }
    }
}

impl CompiledPredicate {
    fn matches(&self, case: &ExpandedCase<'_>) -> Result<bool, String> {
        let tagged = |tag: &String| case.tags.contains(tag);
        let listed = |names: &[String], value: Option<&str>| {
            names.is_empty() || value.is_some_and(|v| names.iter().any(|n| n == v))
        };
        let direct = listed(&self.corpora, case.corpus)
            && listed(&self.cases, Some(case.id))
            && self
                .globs
                .as_ref()
                .is_none_or(|globs| case.paths.iter().any(|p| globs.is_match(p)))
            && !case.paths.iter().any(|p| self.exclude.is_match(p))
            && self.tags.iter().all(tagged)
            && (self.any_tags.is_empty() || self.any_tags.iter().any(tagged))
            && !self.exclude_tags.iter().any(tagged)
            && self
                .shape
                .is_none_or(|shape| shape == Domain::All || shape == case.shape);
        if !direct {
            return Ok(false);
        }
        if let Some(regex) = &self.regex {
            let mut found = false;
            for text in std::iter::once(case.id).chain(case.paths.iter().map(String::as_str)) {
                found |= regex_matches(regex, text)?;
            }
            if !found {
                return Ok(false);
            }
        }
        for domain in &self.all {
            if !domain.matches(case)? {
                return Ok(false);
            }
        }
        let mut any = self.any.is_empty();
        for domain in &self.any {
            any |= domain.matches(case)?;
        }
        Ok(any)
    }
}

fn regex_matches(regex: &DFA, text: &str) -> Result<bool, String> {
    regex
        .try_search_fwd(&mut regex.create_cache(), &Input::new(text))
        .map(|hit| hit.is_some())
        .map_err(|e| format!("domain regex failed on {text:?}: {e}"))
}

fn compile_regex(pattern: &str) -> Result<DFA, String> {
    DFA::builder()
        .configure(dfa::Config::new().skip_cache_capacity_check(true))
        .build(pattern)
        .map_err(|e| {
            let cause = std::error::Error::source(&e).map_or_else(String::new, |s| format!(": {s}"));
            format!("invalid domain regex `{pattern}`: {e}{cause}")
        })
}

/// Resolves [`DomainExpr`]s against the declared corpora and `[domain.<name>]` tables.
#[derive(Debug, Default)]
pub struct DomainResolver {
    corpora: BTreeSet<String>,
    case_ids: BTreeSet<String>,
    named: BTreeMap<String, CompiledDomain>,
}

impl DomainResolver {
    /// Validates and compiles every named domain.
    ///
    /// # Errors
    /// Fails on a reserved or duplicate name, an unknown corpus, domain or case reference, an
    /// invalid glob or regex, an empty predicate, or a reference cycle.
    pub fn new(
        corpora: BTreeSet<String>,
        domains: &BTreeMap<String, DomainPredicate>,
        case_ids: BTreeSet<String>,
    ) -> Result<Self, String> {
        for name in corpora.iter().chain(domains.keys()) {
            if name == ALL_DOMAIN || name.trim().is_empty() {
                return Err(format!("domain name `{name}` is reserved"));
            }
        }
        if let Some(name) = domains.keys().find(|name| corpora.contains(*name)) {
            return Err(format!(
                "`{name}` names both a [[corpus]] and a [domain.{name}]"
            ));
        }
        let mut resolver = Self {
            corpora,
            case_ids,
            named: BTreeMap::new(),
        };
        for name in domains.keys() {
            resolver.compile_named(name, domains, &mut Vec::new())?;
        }
        Ok(resolver)
    }

    fn compile_named(
        &mut self,
        name: &str,
        domains: &BTreeMap<String, DomainPredicate>,
        path: &mut Vec<String>,
    ) -> Result<(), String> {
        if self.named.contains_key(name) {
            return Ok(());
        }
        if let Some(start) = path.iter().position(|seen| seen == name) {
            path.push(name.to_owned());
            return Err(format!("domain cycle: {}", path[start..].join(" -> ")));
        }
        let Some(predicate) = domains.get(name) else {
            return Ok(());
        };
        path.push(name.to_owned());
        let mut references = Vec::new();
        collect_references(predicate, &mut references);
        for reference in references {
            self.compile_named(reference, domains, path)?;
        }
        path.pop();
        let compiled = self
            .compile_predicate(predicate)
            .map_err(|e| format!("[domain.{name}]: {e}"))?;
        self.named.insert(name.to_owned(), compiled);
        Ok(())
    }

    fn compile(&self, expr: &DomainExpr) -> Result<CompiledDomain, String> {
        match expr {
            DomainExpr::Named(name) if name == ALL_DOMAIN => Ok(CompiledDomain::All),
            DomainExpr::Named(name) if self.corpora.contains(name) => {
                Ok(CompiledDomain::Corpus(name.clone()))
            }
            DomainExpr::Named(name) => self.named.get(name).cloned().ok_or_else(|| {
                let known: Vec<_> = std::iter::once(ALL_DOMAIN)
                    .chain(self.corpora.iter().map(String::as_str))
                    .chain(self.named.keys().map(String::as_str))
                    .collect();
                format!("unknown domain `{name}` (expected one of: {})", known.join(", "))
            }),
            DomainExpr::Predicate(predicate) => self.compile_predicate(predicate),
        }
    }

    fn compile_predicate(&self, p: &DomainPredicate) -> Result<CompiledDomain, String> {
        if *p == DomainPredicate::default() {
            return Err("domain predicate declares no criterion (use \"all\")".to_owned());
        }
        let corpora: Vec<String> = p.corpus.iter().chain(&p.corpora).cloned().collect();
        if let Some(name) = corpora.iter().find(|name| !self.corpora.contains(*name)) {
            return Err(format!("unknown corpus `{name}`"));
        }
        if let Some(id) = p.cases.iter().find(|id| !self.case_ids.contains(*id)) {
            return Err(format!("unknown case `{id}`"));
        }
        let compile_all = |exprs: &[DomainExpr]| {
            exprs
                .iter()
                .map(|expr| self.compile(expr))
                .collect::<Result<Vec<_>, _>>()
        };
        let mut globs = p.glob.iter().chain(&p.globs).peekable();
        Ok(CompiledDomain::Predicate(Arc::new(CompiledPredicate {
            corpora,
            globs: if globs.peek().is_some() {
                Some(compile_globs(globs)?)
            } else {
                None
            },
            exclude: compile_globs(&p.exclude_glob)?,
            regex: p.regex.as_deref().map(compile_regex).transpose()?,
            tags: p.tags.clone(),
            any_tags: p.any_tags.clone(),
            exclude_tags: p.exclude_tags.clone(),
            shape: p.shape,
            cases: p.cases.clone(),
            any: compile_all(&p.any)?,
            all: compile_all(&p.all)?,
        })))
    }

    /// Whether `case` belongs to `expr`.
    ///
    /// # Errors
    /// Fails when `expr` is invalid or its regex cannot be evaluated.
    pub fn matches(&self, expr: &DomainExpr, case: &ExpandedCase<'_>) -> Result<bool, String> {
        self.compile(expr)?.matches(case)
    }

    /// Membership of every case in `expr`, in order.
    ///
    /// # Errors
    /// Fails when `expr` is invalid or its regex cannot be evaluated.
    pub fn select(
        &self,
        expr: &DomainExpr,
        cases: &[ExpandedCase<'_>],
    ) -> Result<Vec<bool>, String> {
        let domain = self.compile(expr)?;
        cases.iter().map(|case| domain.matches(case)).collect()
    }
}

fn collect_references<'a>(predicate: &'a DomainPredicate, out: &mut Vec<&'a str>) {
    for expr in predicate.any.iter().chain(&predicate.all) {
        match expr {
            DomainExpr::Named(name) => out.push(name),
            DomainExpr::Predicate(inner) => collect_references(inner, out),
        }
    }
}

impl CorpusSpec {
    fn source(&self) -> CorpusSource {
        CorpusSource {
            glob: self.glob.clone(),
            globs: self.globs.clone(),
            exclude: self.exclude.clone(),
            expectations: self.expectations.clone(),
            expect_ext: self.expect_ext.clone(),
        }
    }

    /// `(path, case ID)` of every owned file.
    fn discover(&self, base: &Path) -> Result<BTreeMap<String, String>, String> {
        let source = self.source();
        for root in source.roots()?.iter().filter(|root| !root.is_empty()) {
            resolve_confined_path(base, Path::new(root)).map_err(|e| e.to_string())?;
        }
        let found = source.discover(base)?;
        for (path, id) in &found {
            resolve_confined_path(base, Path::new(path)).map_err(|e| e.to_string())?;
            validate_case_id(id).map_err(|e| e.to_string())?;
        }
        Ok(found)
    }

    fn load_index(&self, base: &Path) -> Result<BTreeMap<String, CaseExpectation>, String> {
        let Some(rel) = &self.expectations else {
            return Ok(BTreeMap::new());
        };
        let path = resolve_confined_path(base, rel).map_err(|e| e.to_string())?;
        let raw = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let index: BTreeMap<String, CaseExpectation> =
            toml::from_str(&raw).map_err(|e| format!("{}: {e}", path.display()))?;
        for (key, row) in &index {
            check_call_depth(row.budget.and_then(|b| b.call_depth))
                .map_err(|e| format!("{}: `{key}`: {e}", path.display()))?;
        }
        Ok(index)
    }

    fn expand(&self, base: &Path) -> Result<Vec<KayoFlowCaseEntry>, String> {
        let mut index = self.load_index(base)?;
        let source = self.source();
        let mut out = Vec::new();
        for (path, id) in self.discover(base)? {
            let row = match (index.remove(&id), index.remove(&path)) {
                (Some(_), Some(_)) if id != path => {
                    return Err(format!(
                        "`expectations` lists case `{id}` by both its ID and its path"
                    ));
                }
                (by_id, by_path) => by_id.or(by_path).unwrap_or_default(),
            };
            let expect = match (row.expect, read_sidecar(&source, base, &path)?) {
                (Some(_), Some(_)) => {
                    return Err(format!(
                        "case `{id}` has both an `expectations` outcome and a sidecar"
                    ));
                }
                (index, sidecar) => index.or(sidecar),
            };
            if self.expect_ext.is_some()
                && expect.is_none()
                && row.gap.is_none()
                && row.waive.is_none()
            {
                return Err(format!("case `{id}` has no expected-outcome sidecar"));
            }
            let mut tags = self.tags.clone();
            tags.extend(row.tags);
            out.push(KayoFlowCaseEntry {
                id,
                file: PathBuf::from(path),
                corpus: Some(self.name.clone()),
                tags,
                expect,
                gap: row.gap,
                waive: row.waive,
                budget: merge_budgets(row.budget, self.budget),
                ..KayoFlowCaseEntry::default()
            });
        }
        if !index.is_empty() {
            let stale: Vec<_> = index.into_keys().collect();
            return Err(format!(
                "`expectations` names cases that the corpus does not own: {}",
                stale.join(", ")
            ));
        }
        Ok(out)
    }
}

fn read_sidecar(
    source: &CorpusSource,
    base: &Path,
    path: &str,
) -> Result<Option<String>, String> {
    let Some(rel) = source.sidecar(path) else {
        return Ok(None);
    };
    let sidecar = base.join(&rel);
    if !sidecar.exists() {
        return Ok(None);
    }
    ensure_confined(base, &sidecar).map_err(|e| e.to_string())?;
    let raw = std::fs::read_to_string(&sidecar)
        .map_err(|e| format!("{}: {e}", sidecar.display()))?;
    let expect = raw.trim();
    if expect.is_empty() {
        return Err(format!("sidecar `{}` is empty", rel.display()));
    }
    Ok(Some(expect.to_owned()))
}

fn merge_budgets(
    entry: Option<NormativeBudgetSpec>,
    corpus: Option<NormativeBudgetSpec>,
) -> Option<NormativeBudgetSpec> {
    let (Some(entry), Some(corpus)) = (entry, corpus) else {
        return entry.or(corpus);
    };
    Some(NormativeBudgetSpec {
        call_fuel: entry.call_fuel.or(corpus.call_fuel),
        call_depth: entry.call_depth.or(corpus.call_depth),
        machine_steps: entry.machine_steps.or(corpus.machine_steps),
    })
}

fn check_call_depth(depth: Option<usize>) -> Result<(), String> {
    match depth {
        Some(depth) if depth == 0 || depth > MAX_CALL_DEPTH => Err(format!(
            "call_depth = {depth} is outside 1..={MAX_CALL_DEPTH}, the depth the evaluator stack supports"
        )),
        _ => Ok(()),
    }
}

impl KayoFlowManifest {
    /// Expands `[[corpus]]` entries below `base`, then resolves subjects and domains.
    ///
    /// Without `base` no file is read, and a manifest that declares a `[[corpus]]` keeps only its
    /// explicit cases.
    pub(super) fn resolve_v2(&mut self, base: Option<&Path>) -> Result<(), String> {
        self.check_budgets()?;
        let mut corpora = BTreeSet::new();
        for corpus in &self.corpus {
            if !corpora.insert(corpus.name.clone()) {
                return Err(format!("duplicate [[corpus]] name `{}`", corpus.name));
            }
        }
        if !corpora.is_empty() && self.spec.driver == "kayo-tests" {
            return Err("driver `kayo-tests` names `test` blocks, not files; [[corpus]] needs a file driver".to_owned());
        }
        for entry in &self.cases {
            if let Some(name) = entry.corpus.as_ref().filter(|name| !corpora.contains(*name)) {
                return Err(format!("[[case]] `{}` names unknown corpus `{name}`", entry.id));
            }
        }
        if let Some(base) = base.filter(|_| !self.corpus.is_empty()) {
            self.expand_corpora(base)?;
        }
        let mut case_ids = BTreeSet::new();
        for entry in &self.cases {
            if !case_ids.insert(entry.id.clone()) {
                return Err(format!("duplicate case ID `{}` (duplicate vector)", entry.id));
            }
        }
        self.resolve_subjects()?;
        self.check_projections()?;
        self.check_checks()?;
        if self.corpus.is_empty() || base.is_some() {
            let resolver = DomainResolver::new(corpora, &self.domain, case_ids)?;
            self.resolve_scopes(&resolver)?;
        }
        Ok(())
    }

    /// IDs of the cases in the domain `name`: `"all"`, a corpus, or a `[domain.<name>]`.
    ///
    /// # Errors
    /// Fails when no such domain is declared or its regex cannot be evaluated.
    pub(crate) fn domain_cases(&self, name: &str) -> Result<BTreeSet<String>, String> {
        let resolver = DomainResolver::new(
            self.corpus.iter().map(|c| c.name.clone()).collect(),
            &self.domain,
            self.cases.iter().map(|c| c.id.clone()).collect(),
        )?;
        let cases: Vec<ExpandedCase<'_>> = self.cases.iter().map(ExpandedCase::from).collect();
        let hits = resolver.select(&DomainExpr::Named(name.to_owned()), &cases)?;
        Ok(self
            .cases
            .iter()
            .zip(hits)
            .filter(|(_, hit)| *hit)
            .map(|(entry, _)| entry.id.clone())
            .collect())
    }

    fn check_budgets(&self) -> Result<(), String> {
        check_call_depth(self.budget.as_ref().and_then(|b| b.call_depth))
            .map_err(|e| format!("[budget]: {e}"))?;
        for entry in &self.cases {
            check_call_depth(entry.budget.and_then(|b| b.call_depth))
                .map_err(|e| format!("[[case]] `{}`: {e}", entry.id))?;
        }
        for corpus in &self.corpus {
            check_call_depth(corpus.budget.and_then(|b| b.call_depth))
                .map_err(|e| format!("[[corpus]] `{}`: {e}", corpus.name))?;
        }
        for p in &self.projection {
            check_call_depth(p.budget.and_then(|b| b.call_depth))
                .map_err(|e| format!("[[projection]] `{}`: {e}", p.name))?;
        }
        Ok(())
    }

    fn expand_corpora(&mut self, base: &Path) -> Result<(), String> {
        let mut owners: BTreeMap<PathBuf, String> = BTreeMap::new();
        for entry in &self.cases {
            let (_, paths) = entry.paths(base).map_err(|e| e.to_string())?;
            for path in paths {
                owners.insert(canonical(&path)?, format!("[[case]] `{}`", entry.id));
            }
        }
        let mut discovered = Vec::new();
        for corpus in &self.corpus {
            let owner = format!("[[corpus]] `{}`", corpus.name);
            let entries = corpus.expand(base).map_err(|e| format!("{owner}: {e}"))?;
            for entry in &entries {
                if let Some(other) =
                    owners.insert(canonical(&base.join(&entry.file))?, owner.clone())
                {
                    return Err(format!(
                        "file `{}` is owned by both {other} and {owner}",
                        entry.file.display()
                    ));
                }
            }
            discovered.extend(entries);
        }
        discovered.sort_by(|a, b| a.file.as_os_str().cmp(b.file.as_os_str()));
        self.cases.extend(discovered);
        Ok(())
    }

    /// Validates the declared subjects; a manifest without any evaluates every case on `core-eval`.
    fn resolve_subjects(&mut self) -> Result<(), String> {
        if self.subject.is_empty() {
            self.subject.push(SubjectSpec {
                kind: CompareLeg::CoreEval.as_str().to_owned(),
                ..SubjectSpec::default()
            });
        }
        let mut names = BTreeSet::new();
        for s in &self.subject {
            s.validate()?;
            // A projection binds spec and oracle subjects by name, so those roles share names.
            if !names.insert((s.role == SubjectRole::Object, s.label())) {
                return Err(format!("duplicate [[subject]] name `{}`", s.label()));
            }
        }
        if self.spec_legs().is_empty() {
            return Err("[[subject]] entries declare no `role = \"spec\"` subject".to_owned());
        }
        Ok(())
    }

    fn legs_of(&self, role: SubjectRole) -> Vec<CompareLeg> {
        let mut legs = Vec::new();
        for leg in self.with_role(role).filter_map(SubjectSpec::leg) {
            if !legs.contains(&leg) {
                legs.push(leg);
            }
        }
        legs
    }

    fn with_role(&self, role: SubjectRole) -> impl Iterator<Item = &SubjectSpec> {
        self.subject.iter().filter(move |s| s.role == role)
    }

    /// Backends of the `spec` subjects, in manifest order.
    #[must_use]
    pub fn spec_legs(&self) -> Vec<CompareLeg> {
        self.legs_of(SubjectRole::Spec)
    }

    /// Backends of the `object` subjects, in manifest order.
    #[must_use]
    pub fn object_legs(&self) -> Vec<CompareLeg> {
        self.legs_of(SubjectRole::Object)
    }

    /// The oracle kinds joined with `+`, or `"none"`.
    #[must_use]
    pub fn oracle_label(&self) -> String {
        let mut kinds: Vec<&str> = Vec::new();
        for s in self.with_role(SubjectRole::Oracle) {
            if !kinds.contains(&s.kind.as_str()) {
                kinds.push(&s.kind);
            }
        }
        if kinds.is_empty() {
            NO_ORACLE.to_owned()
        } else {
            kinds.join("+")
        }
    }

    /// Whether the in-process `kayo-dsl` evaluator is a reference for the specification.
    #[must_use]
    pub fn compares_with_kayo_dsl(&self) -> bool {
        self.with_role(SubjectRole::Oracle)
            .any(|s| matches!(s.kind.as_str(), "kayo-dsl" | "kayo-dsl-eval"))
    }

    /// Whether an object subject requests the Z3 obligations of its cases.
    #[must_use]
    pub fn proves_objects(&self) -> bool {
        self.subject.iter().any(|s| s.prove)
    }

    /// The largest declared worker limit.
    #[must_use]
    pub fn worker_jobs(&self) -> Option<usize> {
        self.subject.iter().filter_map(|s| s.jobs).max()
    }

    fn timeout_secs(&self, role: SubjectRole, leg: CompareLeg) -> Option<u64> {
        self.with_role(role)
            .filter(|s| s.leg() == Some(leg))
            .filter_map(|s| s.time_ms)
            .max()
            .map(|ms| ms.div_ceil(1000))
    }

    /// Host deadline in seconds of one `kore-lean` object batch or specification self-test batch.
    #[must_use]
    pub fn object_kore_lean_timeout_secs(&self) -> Option<u64> {
        self.timeout_secs(SubjectRole::Object, CompareLeg::KoreLean)
    }

    /// Host deadline in seconds that a spec subject sets for `leg`.
    pub(super) fn spec_timeout_secs(&self, leg: CompareLeg) -> Option<u64> {
        self.timeout_secs(SubjectRole::Spec, leg)
    }

    /// Whether `expr` selects module graphs only, whatever cases the manifest has.
    pub(super) fn selects_modules_only(&self, expr: &DomainExpr) -> bool {
        let predicate = match expr {
            DomainExpr::Named(name) => self.domain.get(name),
            DomainExpr::Predicate(predicate) => Some(&**predicate),
        };
        predicate.is_some_and(|p| p.shape == Some(Domain::Modules))
    }

    fn check_projections(&self) -> Result<(), String> {
        let mut names = BTreeSet::new();
        for p in &self.projection {
            if p.name.trim().is_empty() {
                return Err("[[projection]] has an empty `name`".to_owned());
            }
            if !names.insert(p.name.as_str()) {
                return Err(format!("duplicate [[projection]] name `{}`", p.name));
            }
            let ctx = format!("[[projection]] `{}`", p.name);
            if p.kind == "fmt" && p.budget.is_some() {
                return Err(format!("{ctx}: `kind = \"fmt\"` cannot declare `budget`"));
            }
            if p.subjects.is_empty() {
                continue;
            }
            if !p.legs.is_empty() || p.oracle.is_some() {
                return Err(format!(
                    "{ctx}: `subjects` cannot be combined with `legs` or `oracle`"
                ));
            }
            for name in &p.subjects {
                let bound = self
                    .subject
                    .iter()
                    .any(|s| s.role != SubjectRole::Object && s.label() == name);
                if !bound {
                    return Err(format!("{ctx} binds unknown spec or oracle subject `{name}`"));
                }
            }
        }
        Ok(())
    }

    fn check_checks(&self) -> Result<(), String> {
        if self.check.is_empty() {
            return Ok(());
        }
        if self.spec.driver != "source" {
            return Err(format!(
                "[[check]] requires `spec.driver = \"source\"`, got `{}`",
                self.spec.driver
            ));
        }
        let mut names = BTreeSet::new();
        for check in &self.check {
            if check.name.trim().is_empty() {
                return Err("[[check]] has an empty `name`".to_owned());
            }
            if !names.insert(check.name.as_str()) {
                return Err(format!("duplicate [[check]] name `{}`", check.name));
            }
            let ctx = format!("[[check]] `{}`", check.name);
            if check.projections.len() < 2 {
                return Err(format!("{ctx}: requires at least 2 projections"));
            }
            if let Some(waive) = &check.waive
                && waive.trim().is_empty()
            {
                return Err(format!("{ctx}: `waive` reason must be non-empty"));
            }
            let mut seen_projections = BTreeSet::new();
            for proj_name in &check.projections {
                if !seen_projections.insert(proj_name.as_str()) {
                    return Err(format!(
                        "{ctx}: duplicate projection `{proj_name}` in `projections`"
                    ));
                }
                let Some(proj) = self.projection.iter().find(|p| p.name == *proj_name) else {
                    return Err(format!("{ctx}: unknown projection `{proj_name}`"));
                };
                if proj.kind == "fmt" {
                    return Err(format!(
                        "{ctx}: projection `{proj_name}` has `kind = \"fmt\"` and cannot participate in `[[check]]`"
                    ));
                }
            }
        }
        Ok(())
    }

    fn resolve_scopes(&mut self, resolver: &DomainResolver) -> Result<(), String> {
        let cases: Vec<ExpandedCase<'_>> = self.cases.iter().map(ExpandedCase::from).collect();
        let select = |what: &str, expr: &DomainExpr, required: bool| {
            let hits = resolver
                .select(expr, &cases)
                .map_err(|e| format!("{what}: {e}"))?;
            if required && !expr.is_all() && !hits.contains(&true) {
                return Err(format!("{what}: domain {expr} matches no case"));
            }
            Ok(hits)
        };
        let subjects = self
            .subject
            .iter()
            .map(|s| select(&format!("[[subject]] `{}`", s.label()), &s.domain, true))
            .collect::<Result<Vec<_>, String>>()?;
        let projections = self
            .projection
            .iter()
            .map(|p| {
                let default = if p.kind == "fmt" {
                    &self.fmt.domain
                } else {
                    &*ALL
                };
                let expr = p.domain.as_ref().unwrap_or(default);
                select(&format!("[[projection]] `{}`", p.name), expr, false)
            })
            .collect::<Result<Vec<Vec<bool>>, String>>()?;
        let checks = self
            .check
            .iter()
            .map(|c| select(&format!("[[check]] `{}`", c.name), &c.domain, true))
            .collect::<Result<Vec<Vec<bool>>, String>>()?;
        select("[fmt]", &self.fmt.domain, false)?;
        let coverage = select("[coverage]", &self.coverage.domain, true)?;
        let mutations = select("[mutations]", &self.mutations.domain, true)?;
        let proofs = select("[proofs]", &self.proofs.domain, false)?;
        let review = select("[review]", &self.review.domain, false)?;
        let scopes: Vec<CaseScope> = (0..cases.len())
            .map(|i| CaseScope {
                subjects: subjects.iter().map(|hits| hits[i]).collect(),
                projections: projections.iter().map(|hits| hits[i]).collect(),
                checks: checks.iter().map(|hits| hits[i]).collect(),
                coverage: coverage[i],
                mutations: mutations[i],
                proofs: proofs[i],
                review: review[i],
            })
            .collect();
        for (entry, scope) in self.cases.iter_mut().zip(scopes) {
            entry.scope = scope;
        }
        for (ci, check) in self.check.iter().enumerate() {
            let proj_indices: Vec<(usize, &str)> = check
                .projections
                .iter()
                .map(|name| {
                    let idx = self
                        .projection
                        .iter()
                        .position(|p| p.name == *name)
                        .expect("validated projection");
                    (idx, name.as_str())
                })
                .collect();
            for entry in &self.cases {
                if !entry.scope.check(ci) {
                    continue;
                }
                for &(pi, proj_name) in &proj_indices {
                    if !entry.scope.projection(pi) {
                        return Err(format!(
                            "[[check]] `{}` includes case `{}` which is outside the domain of [[projection]] `{proj_name}`",
                            check.name, entry.id
                        ));
                    }
                }
            }
        }
        for entry in &self.cases {
            let evaluated = self
                .subject
                .iter()
                .enumerate()
                .any(|(i, s)| s.role == SubjectRole::Spec && entry.scope.subject(i));
            if !evaluated {
                return Err(format!(
                    "case `{}` is outside the domain of every spec [[subject]]",
                    entry.id
                ));
            }
            if entry.pins_proofs() && !entry.scope.proofs {
                return Err(format!(
                    "case `{}` pins proof results but is outside [proofs].domain",
                    entry.id
                ));
            }
        }
        Ok(())
    }

    /// Whether the spec subject behind `leg` runs on `entry` under `projection`.
    ///
    /// A leg that no `[[subject]]` declares runs only on explicit request, on every case.
    #[must_use]
    pub fn leg_in_domain(
        &self,
        entry: &KayoFlowCaseEntry,
        projection: Option<&SourceProjection>,
        leg: CompareLeg,
    ) -> bool {
        let declared = |bound: &[String]| {
            let mut hits = self
                .subject
                .iter()
                .enumerate()
                .filter(|(_, s)| s.role == SubjectRole::Spec && s.leg() == Some(leg))
                .filter(|(_, s)| bound.is_empty() || bound.iter().any(|n| n == s.label()))
                .map(|(i, _)| entry.scope.subject(i))
                .peekable();
            hits.peek().is_none() || hits.any(|hit| hit)
        };
        declared(self.bound_spec_subjects(projection))
    }

    /// `projection.subjects` when it binds at least one spec subject.
    fn bound_spec_subjects<'a>(&self, projection: Option<&'a SourceProjection>) -> &'a [String] {
        projection
            .map(|p| p.subjects.as_slice())
            .filter(|names| {
                self.subject
                    .iter()
                    .any(|s| s.role == SubjectRole::Spec && names.iter().any(|n| n == s.label()))
            })
            .unwrap_or_default()
    }

    /// Legs that evaluate `projection`: its explicit `legs`, or `plan` restricted to its bound
    /// `subjects`.
    ///
    /// # Errors
    /// Fails on an unknown leg name.
    pub(crate) fn legs_for_projection(
        &self,
        projection: Option<&SourceProjection>,
        plan: &[CompareLeg],
    ) -> Result<Vec<CompareLeg>, crate::lang::LangError> {
        if let Some(p) = projection.filter(|p| !p.legs.is_empty()) {
            return super::resolve_legs(&p.legs);
        }
        let bound = self.bound_spec_subjects(projection);
        Ok(plan
            .iter()
            .copied()
            .filter(|leg| {
                bound.is_empty()
                    || self.subject.iter().any(|s| {
                        s.role == SubjectRole::Spec
                            && s.leg() == Some(*leg)
                            && bound.iter().any(|n| n == s.label())
                    })
            })
            .collect())
    }

    /// The reference oracle of `entry` under `projection`, or `None` when no oracle covers it.
    ///
    /// # Errors
    /// Fails when the domains of two unbound oracle subjects contain `entry`.
    pub(super) fn oracle_for(
        &self,
        entry: &KayoFlowCaseEntry,
        projection: Option<&SourceProjection>,
    ) -> Result<Option<&SubjectSpec>, String> {
        let oracles = |bound: &dyn Fn(&SubjectSpec) -> bool| -> Vec<&SubjectSpec> {
            self.subject
                .iter()
                .enumerate()
                .filter(|(i, s)| {
                    s.role == SubjectRole::Oracle
                        && s.kind != "kayo-dsl-fmt"
                        && entry.scope.subject(*i)
                        && bound(s)
                })
                .map(|(_, s)| s)
                .collect()
        };
        let named = |names: &[String], s: &SubjectSpec| names.iter().any(|n| n == s.label());
        let binds_oracle = projection.is_some_and(|p| {
            self.subject
                .iter()
                .any(|s| s.role == SubjectRole::Oracle && named(&p.subjects, s))
        });
        let candidates = if let Some(p) = projection.filter(|_| binds_oracle) {
            oracles(&|s| named(&p.subjects, s))
        } else {
            oracles(&|s| !self.projection.iter().any(|p| named(&p.subjects, s)))
        };
        match candidates.as_slice() {
            [] => Ok(None),
            [one] => Ok(Some(*one)),
            [a, b, ..] => Err(format!(
                "case `{}` is in the domain of two oracle subjects, `{}` and `{}`",
                entry.id,
                a.label(),
                b.label()
            )),
        }
    }

    /// Whether the object subject behind `leg` runs on `entry`; an undeclared leg runs on every case.
    pub(crate) fn object_leg_in_domain(
        &self,
        entry: &KayoFlowCaseEntry,
        leg: CompareLeg,
    ) -> bool {
        let mut hits = self
            .subject
            .iter()
            .enumerate()
            .filter(|(_, s)| s.role == SubjectRole::Object && s.leg() == Some(leg))
            .map(|(i, _)| entry.scope.subject(i))
            .peekable();
        hits.peek().is_none() || hits.any(|hit| hit)
    }

    /// Whether Z3 obligations of the corpus program `entry` are checked.
    pub(crate) fn proves_object(&self, entry: &KayoFlowCaseEntry) -> bool {
        let requested = entry.pins_proofs()
            || self
                .subject
                .iter()
                .enumerate()
                .any(|(i, s)| s.prove && entry.scope.subject(i));
        requested && entry.scope.proofs
    }
}

const NO_ORACLE: &str = "none";

static ALL: std::sync::LazyLock<DomainExpr> = std::sync::LazyLock::new(DomainExpr::default);

fn canonical(path: &Path) -> Result<PathBuf, String> {
    std::fs::canonicalize(path).map_err(|e| format!("{}: {e}", path.display()))
}
