//! `kayo2lean v2`: Lean 4.37 `module` packages over `KayoPrelude.V2`.
//!
//! A package `Pkg` has five modules:
//! - `Pkg.Spec`: every contract, type, `pub transparent fn`, `abi` interface, `disclosed`
//!   projection, law and premise statement, in one `@[expose] public section`.
//! - `Pkg.Impl`: Reviewed definitions in an `@[expose] public section` and Subject definitions
//!   in a plain `public section`, so their bodies stay hidden from every importer.
//! - `Pkg.Proofs`: tactic-mode proofs; the only module with `import all Pkg.Impl`.
//!   It is a scaffold written once and then owned by the prover.
//! - `Pkg.Challenge`: generated and never edited; it states each frozen goal with `sorry`.
//!   A refinement goal is `KayoPrelude.Refines impl spec`, which bundles `impl.Total` with
//!   `Nonempty (SimUp impl spec)`, so a `#[proof_only] relation` is always an existential
//!   witness and never named in the statement.
//! - `Pkg.Gen`: `KayoPlausible` instances and the guard-literal dictionary extracted from
//!   `CoreProgram`.
//!
//! Exposure is decided per section, never per declaration: `public structure` and
//! `public inductive` are exposed by Lean 4.37 itself and never carry `@[expose]`.
//! Simp and grind attributes of a `law_group` are `scoped` to `Pkg.Laws.<group>`; a global
//! `@[simp]` is rejected.

use super::functions::{TypeCtx, emit_function};
use super::project::{Project, TOOLCHAIN, backend_error};
use super::{
    emit_data_decls_topo, emit_lean_consts, emit_lean_hooks, emit_lean_law, lean_const_nat,
    lean_ident, lean_type,
};
use crate::lang::ast::ConstNatExpr;
use crate::lang::backend::{BackendOutput, EmittedFile};
use crate::lang::core_ir::{
    CoreGenericParam, CoreProgram, CoreRefinement, IfaceKind, LawDecl, TypeExpr,
};
use crate::lang::span::LangError;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

/// First interned code of a dynamic `undef` label (codes below are well known).
pub const FIRST_DYNAMIC_UNDEF: u16 = 64;

/// Axioms a v2 proof may rest on.
pub const PERMITTED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// Tokens rejected in every generated or submitted v2 Lean module.
pub const BANNED_TOKENS: [&str; 7] = [
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
    "native_decide",
    "bv_decide",
    "sorryAx",
    "implemented_by",
    "extern",
];

fn error(detail: impl Into<String>) -> LangError {
    LangError::Backend {
        backend: "lean",
        detail: detail.into(),
    }
}

/// One Lean declaration (or a group of declarations) without visibility attributes.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct V2Decl {
    /// Lean name the source defines, relative to the package namespace.
    pub name: String,
    /// Lean source.
    pub source: String,
}

/// A law or premise statement.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct V2Law {
    /// Law name.
    pub name: String,
    /// Lean source defining `law_<name> : Prop` (with any helper definitions).
    pub source: String,
    /// Whether the statement is an assumption (`premise`) rather than an obligation.
    pub is_premise: bool,
}

/// `law_group name@"version"`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct V2LawGroup {
    /// Group name.
    pub name: String,
    /// Pinned version.
    pub version: String,
    /// Member laws and premises.
    pub laws: Vec<V2Law>,
}

/// `using G@"ver" except { L }` activation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct V2Using {
    /// Group name.
    pub group: String,
    /// Pinned version.
    pub version: String,
    /// Excluded member laws.
    pub except: Vec<String>,
}

/// One frozen refinement goal.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct V2Refinement {
    /// Refinement name (the challenge theorem name).
    pub name: String,
    /// Implementation machine.
    pub impl_machine: String,
    /// Specification machine.
    pub spec_machine: String,
    /// Permitted undefined-behavior labels.
    pub allow_undef: Vec<String>,
    /// Activated law groups.
    pub using: Vec<V2Using>,
    /// Optional `map = …` proof hint; it never enters the statement.
    pub map_hint: Option<String>,
}

/// Which module a machine's `Sem` value lives in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SemSide {
    /// Exposed in `Pkg.Spec`.
    Spec,
    /// Hidden Subject in `Pkg.Impl`.
    Subject,
}

/// Lean `Sem` value of one machine, named `<machine>.sem`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct V2Sem {
    /// Machine name.
    pub machine: String,
    /// Module side.
    pub side: SemSide,
    /// Lean source defining `<machine>.sem` (and any helpers).
    pub source: String,
}

/// A sidecar Lean module that discharges a declared premise.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SidecarDischarge {
    /// Premise name (top-level or `group.premise`).
    pub premise: String,
    /// Sidecar module, under `Pkg.Sidecar.Proofs`.
    pub module: String,
}

/// Guard literals of `if` conditions, comparisons and `match` patterns, by Lean type.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct GuardDict {
    /// `UInt8` literals.
    pub u8: BTreeSet<u8>,
    /// `UInt16` literals.
    pub u16: BTreeSet<u16>,
    /// `UInt32` literals.
    pub u32: BTreeSet<u32>,
    /// `UInt64` literals.
    pub u64: BTreeSet<u64>,
    /// Signed and unbounded integer literals.
    pub int: BTreeSet<i128>,
    /// Non-negative literals of every width.
    pub nat: BTreeSet<u128>,
    /// String literals.
    pub string: BTreeSet<String>,
}

/// Generator of one Spec type for `Pkg.Gen`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum V2Plausible {
    /// Enumeration of payload-free constructors.
    Enum {
        /// Type name.
        name: String,
        /// Constructor names.
        ctors: Vec<String>,
    },
    /// Structure with fields of generated or base types.
    Struct {
        /// Type name.
        name: String,
        /// Field names.
        fields: Vec<String>,
    },
}

/// A `kayo2lean v2` package.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct V2Package {
    /// Lean root module and namespace (`Pkg`).
    pub name: String,
    /// Whether the bodies need the v1 `KayoPrelude` helpers (`open KayoSpec`).
    pub v1_helpers: bool,
    /// Exposed declarations of `Pkg.Spec`, in dependency order.
    pub spec: Vec<V2Decl>,
    /// Exposed Reviewed declarations of `Pkg.Impl`.
    pub impl_reviewed: Vec<V2Decl>,
    /// Hidden Subject declarations of `Pkg.Impl`.
    pub impl_subject: Vec<V2Decl>,
    /// Machine semantics.
    pub sems: Vec<V2Sem>,
    /// Top-level laws and premises.
    pub laws: Vec<V2Law>,
    /// Law groups.
    pub law_groups: Vec<V2LawGroup>,
    /// Refinement goals.
    pub refinements: Vec<V2Refinement>,
    /// `#[proof_only] relation` names.
    pub proof_only_relations: Vec<String>,
    /// Sidecar premise discharges.
    pub sidecars: Vec<SidecarDischarge>,
    /// Guard-literal dictionary.
    pub guard_dict: GuardDict,
    /// Generators of `Pkg.Gen`.
    pub plausible: Vec<V2Plausible>,
}

/// Paths of the Lean packages a v2 package requires.
#[derive(Clone, Debug)]
pub struct V2Options {
    /// `lean/kayo-prelude`.
    pub prelude_dir: PathBuf,
    /// `lean/kayo-plausible`; `Pkg.Gen` is emitted only when present.
    pub plausible_dir: Option<PathBuf>,
}

/// Machine-readable description of the frozen package (`kayo-v2.toml`).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct V2Manifest {
    /// Lean root.
    pub package: String,
    /// `Pkg.Challenge`.
    pub challenge_module: String,
    /// `Pkg.Proofs`.
    pub solution_module: String,
    /// Frozen theorem names.
    pub theorems: Vec<String>,
    /// Refinement theorem names.
    pub refinement_theorems: Vec<String>,
    /// Hidden Subject roots (Lean names).
    pub subject_roots: Vec<String>,
    /// Implementation-side `Sem` roots.
    pub impl_roots: Vec<String>,
    /// Specification-side `Sem` roots.
    pub spec_roots: Vec<String>,
    /// `#[proof_only] relation` Lean names.
    pub proof_only: Vec<String>,
    /// Sidecar discharge theorem → premise.
    pub sidecar_theorems: BTreeMap<String, String>,
    /// Interned `undef` labels.
    pub undef_labels: BTreeMap<String, u16>,
}

impl V2Package {
    /// Lean name of law `law` of group `group`.
    fn law_ref(&self, group: Option<&str>, law: &str) -> String {
        match group {
            Some(g) => format!(
                "{}.Laws.{}.law_{}",
                self.name,
                lean_ident(g),
                lean_ident(law)
            ),
            None => format!("{}.Premises.law_{}", self.name, lean_ident(law)),
        }
    }

    fn sem_ref(&self, machine: &str) -> String {
        format!("{}.{}.sem", self.name, lean_ident(machine))
    }

    /// Codes of every `allow_undef` label: well-known `undef` is `0`, the rest follow
    /// [`FIRST_DYNAMIC_UNDEF`] in sorted order.
    #[must_use]
    pub fn undef_labels(&self) -> BTreeMap<String, u16> {
        let labels: BTreeSet<&str> = self
            .refinements
            .iter()
            .flat_map(|r| r.allow_undef.iter().map(String::as_str))
            .collect();
        let mut out = BTreeMap::new();
        let mut next = FIRST_DYNAMIC_UNDEF;
        for label in labels {
            if label == "undef" {
                out.insert(label.to_owned(), 0);
            } else {
                out.insert(label.to_owned(), next);
                next = next.saturating_add(1);
            }
        }
        out
    }

    fn premise_binders(&self, r: &V2Refinement) -> Result<Vec<String>, LangError> {
        let mut out = Vec::new();
        for u in &r.using {
            let group = self
                .law_groups
                .iter()
                .find(|g| g.name == u.group)
                .ok_or_else(|| {
                    error(format!(
                        "refinement `{}` uses unknown law_group `{}`",
                        r.name, u.group
                    ))
                })?;
            if group.version != u.version {
                return Err(error(format!(
                    "refinement `{}` pins {}@\"{}\" but the group is @\"{}\"",
                    r.name, u.group, u.version, group.version
                )));
            }
            for law in group
                .laws
                .iter()
                .filter(|l| l.is_premise && !u.except.contains(&l.name))
            {
                out.push(format!(
                    "(h_{} : {})",
                    lean_ident(&law.name),
                    self.law_ref(Some(&group.name), &law.name)
                ));
            }
        }
        Ok(out)
    }

    /// Lean statement of refinement `r`.
    ///
    /// # Errors
    /// Returns an error for unknown law groups or version mismatches.
    pub fn refinement_statement(&self, r: &V2Refinement) -> Result<String, LangError> {
        let labels = self.undef_labels();
        let mut spec = self.sem_ref(&r.spec_machine);
        if !r.allow_undef.is_empty() {
            let mut codes: Vec<u16> = r
                .allow_undef
                .iter()
                .filter_map(|l| labels.get(l).copied())
                .collect();
            codes.sort_unstable();
            codes.dedup();
            let list = codes
                .iter()
                .map(u16::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            spec = format!(
                "(KayoPrelude.Sem.absorbUB (fun l : UInt16 => l ∈ ([{list}] : List UInt16)) {spec})"
            );
        }
        let binders = self.premise_binders(r)?;
        let prefix = if binders.is_empty() {
            String::new()
        } else {
            format!("{} ", binders.join(" "))
        };
        Ok(format!(
            "{prefix}: KayoPrelude.Refines {} {spec}",
            self.sem_ref(&r.impl_machine)
        ))
    }

    fn premise_ref(&self, premise: &str) -> Result<String, LangError> {
        if let Some((group, law)) = premise.split_once('.') {
            let g = self
                .law_groups
                .iter()
                .find(|g| g.name == group)
                .ok_or_else(|| error(format!("sidecar names unknown law_group `{group}`")))?;
            if !g.laws.iter().any(|l| l.name == law && l.is_premise) {
                return Err(error(format!("sidecar names unknown premise `{premise}`")));
            }
            return Ok(self.law_ref(Some(group), law));
        }
        if !self.laws.iter().any(|l| l.name == premise && l.is_premise) {
            return Err(error(format!("sidecar names unknown premise `{premise}`")));
        }
        Ok(self.law_ref(None, premise))
    }

    /// Frozen challenge theorems: `(name, statement)` with names relative to `Pkg.Challenge`.
    ///
    /// # Errors
    /// Returns an error for unknown law groups, premises or sems.
    pub fn challenge_theorems(&self) -> Result<Vec<(String, String)>, LangError> {
        let mut out = Vec::new();
        for r in &self.refinements {
            out.push((lean_ident(&r.name), self.refinement_statement(r)?));
        }
        for g in &self.law_groups {
            for law in g.laws.iter().filter(|l| !l.is_premise) {
                out.push((
                    format!("law_{}_{}", lean_ident(&g.name), lean_ident(&law.name)),
                    format!(": {}", self.law_ref(Some(&g.name), &law.name)),
                ));
            }
        }
        for law in self.laws.iter().filter(|l| !l.is_premise) {
            out.push((
                format!("law_{}", lean_ident(&law.name)),
                format!(": {}.Laws.law_{}", self.name, lean_ident(&law.name)),
            ));
        }
        for s in &self.sidecars {
            out.push((
                sidecar_theorem(&s.premise),
                format!(": {}", self.premise_ref(&s.premise)?),
            ));
        }
        Ok(out)
    }

    /// The manifest of the frozen package.
    ///
    /// # Errors
    /// Returns the errors of [`Self::challenge_theorems`].
    pub fn manifest(&self) -> Result<V2Manifest, LangError> {
        let challenge = format!("{}.Challenge", self.name);
        let theorems = self.challenge_theorems()?;
        let full = |t: &str| format!("{challenge}.{t}");
        let mut subject_roots: Vec<String> = self
            .impl_subject
            .iter()
            .map(|d| format!("{}.{}", self.name, d.name))
            .collect();
        subject_roots.extend(
            self.sems
                .iter()
                .filter(|s| s.side == SemSide::Subject)
                .map(|s| self.sem_ref(&s.machine)),
        );
        Ok(V2Manifest {
            package: self.name.clone(),
            challenge_module: challenge.clone(),
            solution_module: format!("{}.Proofs", self.name),
            theorems: theorems.iter().map(|(t, _)| full(t)).collect(),
            refinement_theorems: self
                .refinements
                .iter()
                .map(|r| full(&lean_ident(&r.name)))
                .collect(),
            subject_roots,
            impl_roots: self
                .refinements
                .iter()
                .map(|r| self.sem_ref(&r.impl_machine))
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect(),
            spec_roots: self
                .refinements
                .iter()
                .map(|r| self.sem_ref(&r.spec_machine))
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect(),
            proof_only: self
                .proof_only_relations
                .iter()
                .map(|r| format!("{}.{}", self.name, lean_ident(r)))
                .collect(),
            sidecar_theorems: self
                .sidecars
                .iter()
                .map(|s| (full(&sidecar_theorem(&s.premise)), s.premise.clone()))
                .collect(),
            undef_labels: self.undef_labels(),
        })
    }

    /// Bind the Lean `Sem` of `machine`.
    pub fn bind_sem(&mut self, machine: &str, side: SemSide, source: String) {
        self.sems.retain(|s| s.machine != machine);
        self.sems.push(V2Sem {
            machine: machine.to_owned(),
            side,
            source,
        });
    }
}

/// Name of the sidecar discharge theorem of `premise`, relative to `Pkg.Challenge`.
#[must_use]
pub fn sidecar_theorem(premise: &str) -> String {
    format!(
        "thm_e2e_discharged_{}",
        lean_ident(&premise.replace('.', "_"))
    )
}

/// Namespace whose scoped simp and grind attributes a `law_group` activates.
#[must_use]
pub fn law_group_namespace(pkg: &str, group: &str) -> String {
    format!("{pkg}.Laws.{}", lean_ident(group))
}

/// `term : BitVec from` viewed at width `to`.
///
/// Equal canonical widths that render identically need no cast; Presburger-equal widths whose
/// Lean renderings differ (and so may not be definitionally equal) get `BitVec.cast (by omega)`.
///
/// # Errors
/// Returns an error when the widths are not Presburger-equal.
pub fn bitvec_width_cast(
    term: &str,
    from_lean: &str,
    from: &ConstNatExpr,
    to: &ConstNatExpr,
) -> Result<String, LangError> {
    if from != to {
        return Err(error(format!(
            "BitVec width {} is not Presburger-equal to {}",
            lean_const_nat(from),
            lean_const_nat(to)
        )));
    }
    let to_lean = lean_const_nat(to);
    if from_lean.trim() == to_lean {
        return Ok(term.to_owned());
    }
    Ok(format!(
        "(BitVec.cast (by omega) ({term}) : BitVec {to_lean})"
    ))
}

fn tokens(src: &str) -> impl Iterator<Item = &str> {
    src.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.' || c == '\''))
        .filter(|t| !t.is_empty())
}

fn strip_comments(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let mut depth = 0usize;
    let bytes = src.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i..].starts_with(b"/-") {
            depth += 1;
            i += 2;
        } else if depth > 0 && bytes[i..].starts_with(b"-/") {
            depth -= 1;
            i += 2;
        } else if depth == 0 && bytes[i..].starts_with(b"--") {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else {
            if depth == 0 {
                let ch = src[i..].chars().next().unwrap_or(' ');
                out.push(ch);
                i += ch.len_utf8();
                continue;
            }
            i += 1;
        }
    }
    out
}

/// Whether `attr` (the text inside `@[…]` or `attribute […]`) registers a global `simp` or
/// `grind` attribute.
fn global_simp(attr: &str) -> bool {
    attr.split(',').any(|item| {
        let words: Vec<&str> = item.split_whitespace().collect();
        let pos = words
            .iter()
            .position(|w| w.starts_with("simp") || w.starts_with("grind"));
        match pos {
            Some(p) => {
                !words[..p]
                    .iter()
                    .any(|w| matches!(*w, "scoped" | "local" | "-"))
                    && !words[p].starts_with('-')
            }
            None => false,
        }
    })
}

/// Policy violations of one v2 Lean source: global `@[simp]`/`@[grind]`, banned tokens, and
/// `@[expose]` on a `structure`, `inductive` or `class`.
#[must_use]
pub fn lint_v2_source(path: &str, src: &str) -> Vec<String> {
    let code = strip_comments(src);
    let mut out = Vec::new();
    for tok in tokens(&code) {
        let leaf = tok.rsplit('.').next().unwrap_or(tok);
        if let Some(b) = BANNED_TOKENS
            .iter()
            .find(|b| tok == **b || (!b.contains('.') && leaf == **b))
        {
            out.push(format!("{path}: banned `{b}`"));
        }
    }
    let mut rest = code.as_str();
    while let Some(at) = rest.find("@[") {
        let after = &rest[at + 2..];
        let end = after.find(']').unwrap_or(after.len());
        let attr = &after[..end];
        if global_simp(attr) {
            out.push(format!(
                "{path}: global `@[{attr}]` (law_group attributes must be scoped)"
            ));
        }
        if attr.split(',').any(|a| a.trim() == "expose") {
            let next = after[end..]
                .trim_start_matches(']')
                .split_whitespace()
                .find(|w| !matches!(*w, "public" | "private" | "protected" | "noncomputable"));
            if matches!(next, Some("structure" | "inductive" | "class")) {
                out.push(format!(
                    "{path}: `@[expose]` on a {} (auto-exposed in Lean 4.37)",
                    next.unwrap_or_default()
                ));
            }
        }
        rest = &after[end..];
    }
    let mut rest = code.as_str();
    while let Some(at) = rest.find("attribute [") {
        let after = &rest[at + "attribute [".len()..];
        let end = after.find(']').unwrap_or(after.len());
        if global_simp(&after[..end]) {
            out.push(format!("{path}: global `attribute [{}]`", &after[..end]));
        }
        rest = &after[end..];
    }
    out.sort();
    out.dedup();
    out
}

/// Names of `proof_only` relations that occur in `src` (outside comments).
#[must_use]
pub fn proof_only_mentions(src: &str, pkg: &str, proof_only: &[String]) -> Vec<String> {
    let code = strip_comments(src);
    let mut found = BTreeSet::new();
    for tok in tokens(&code) {
        let tok = tok.strip_prefix(&format!("{pkg}.")).unwrap_or(tok);
        for r in proof_only {
            let ident = lean_ident(r.rsplit('.').next().unwrap_or(r));
            if tok.split('.').any(|part| part == ident) {
                found.insert(r.clone());
            }
        }
    }
    found.into_iter().collect()
}

fn section(out: &mut String, exposed: bool, ns: &str, body: &str, opens: &str) {
    if body.trim().is_empty() {
        return;
    }
    let attr = if exposed { "@[expose] " } else { "" };
    let _ = write!(
        out,
        "\n{attr}public section\nnamespace {ns}\n{opens}\n{body}\nend {ns}\nend\n"
    );
}

fn opens(pkg: &V2Package) -> String {
    if pkg.v1_helpers {
        "open KayoSpec\n".to_owned()
    } else {
        String::new()
    }
}

fn header(imports: &[String]) -> String {
    let mut out = "module\n\n".to_owned();
    for i in imports {
        let _ = writeln!(out, "{i}");
    }
    out.push_str("\nset_option autoImplicit false\n");
    out
}

fn spec_source(pkg: &V2Package) -> String {
    let mut imports = vec!["public import KayoPrelude.V2".to_owned()];
    if pkg.v1_helpers {
        imports.push("public import KayoPrelude".to_owned());
    }
    let mut out = header(&imports);
    let mut body = String::new();
    for d in &pkg.spec {
        let _ = writeln!(body, "{}", d.source.trim_end());
    }
    for s in pkg.sems.iter().filter(|s| s.side == SemSide::Spec) {
        let _ = writeln!(body, "{}", s.source.trim_end());
    }
    let labels = pkg.undef_labels();
    if !labels.is_empty() {
        let rows = labels
            .iter()
            .map(|(l, c)| format!("({}, {c})", super::expr::lean_str_lit(l)))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(body, "def undefLabels : List (String × UInt16) := [{rows}]");
    }
    section(&mut out, true, &pkg.name, &body, &opens(pkg));
    let premises = source_lines(
        pkg.laws
            .iter()
            .filter(|l| l.is_premise)
            .map(|l| l.source.as_str()),
    );
    section(
        &mut out,
        true,
        &format!("{}.Premises", pkg.name),
        &premises,
        &opens(pkg),
    );
    let laws = source_lines(
        pkg.laws
            .iter()
            .filter(|l| !l.is_premise)
            .map(|l| l.source.as_str()),
    );
    section(
        &mut out,
        true,
        &format!("{}.Laws", pkg.name),
        &laws,
        &opens(pkg),
    );
    for g in &pkg.law_groups {
        let body = source_lines(g.laws.iter().map(|l| l.source.as_str()));
        section(
            &mut out,
            true,
            &law_group_namespace(&pkg.name, &g.name),
            &body,
            &opens(pkg),
        );
    }
    out
}

fn source_lines<'a>(sources: impl IntoIterator<Item = &'a str>) -> String {
    sources.into_iter().fold(String::new(), |mut out, src| {
        let _ = writeln!(out, "{}", src.trim_end());
        out
    })
}

fn impl_source(pkg: &V2Package) -> String {
    let mut out = header(&[format!("public import {}.Spec", pkg.name)]);
    let reviewed = source_lines(pkg.impl_reviewed.iter().map(|d| d.source.as_str()));
    section(&mut out, true, &pkg.name, &reviewed, &opens(pkg));
    let subject = source_lines(
        pkg.impl_subject.iter().map(|d| d.source.as_str()).chain(
            pkg.sems
                .iter()
                .filter(|s| s.side == SemSide::Subject)
                .map(|s| s.source.as_str()),
        ),
    );
    section(&mut out, false, &pkg.name, &subject, &opens(pkg));
    out
}

fn challenge_source(pkg: &V2Package) -> Result<String, LangError> {
    let mut out = header(&[
        format!("public import {}.Spec", pkg.name),
        format!("public import {}.Impl", pkg.name),
    ]);
    let _ = writeln!(out, "\nnamespace {}.Challenge\n", pkg.name);
    for (name, stmt) in pkg.challenge_theorems()? {
        let _ = writeln!(out, "public theorem {name} {stmt} := sorry\n");
    }
    let _ = writeln!(out, "end {}.Challenge", pkg.name);
    Ok(out)
}

/// Header block of `Pkg.Proofs` that `kayo2lean` owns and rewrites.
pub const IMPORTS_BEGIN: &str = "-- kayo:imports begin";
/// End of the owned header block.
pub const IMPORTS_END: &str = "-- kayo:imports end";

fn proofs_imports(pkg: &V2Package) -> String {
    let mut out = format!(
        "{IMPORTS_BEGIN}\npublic import {0}.Spec\npublic import {0}.Impl\nimport all {0}.Impl\n",
        pkg.name
    );
    for s in &pkg.sidecars {
        let _ = writeln!(out, "public import {}", s.module);
    }
    out.push_str(IMPORTS_END);
    out.push('\n');
    out
}

/// Scaffold of `Pkg.Proofs`: each frozen goal in tactic mode, and scoped simp registration of
/// proved laws inside their group namespace.
///
/// # Errors
/// Returns the errors of [`V2Package::challenge_theorems`].
pub fn proofs_scaffold(pkg: &V2Package) -> Result<String, LangError> {
    let mut out = format!(
        "module\n\n{}\nset_option autoImplicit false\n",
        proofs_imports(pkg)
    );
    let _ = writeln!(out, "\nnamespace {}.Challenge\n", pkg.name);
    let sidecar: BTreeSet<String> = pkg
        .sidecars
        .iter()
        .map(|s| sidecar_theorem(&s.premise))
        .collect();
    for (name, stmt) in pkg.challenge_theorems()? {
        if sidecar.contains(&name) {
            continue;
        }
        if let Some(r) = pkg.refinements.iter().find(|r| lean_ident(&r.name) == name) {
            for u in &r.using {
                let _ = writeln!(
                    out,
                    "open scoped {} in",
                    law_group_namespace(&pkg.name, &u.group)
                );
            }
        }
        let _ = writeln!(out, "public theorem {name} {stmt} := by\n  sorry\n");
    }
    let _ = writeln!(out, "end {}.Challenge", pkg.name);
    for g in &pkg.law_groups {
        let proved: Vec<&V2Law> = g.laws.iter().filter(|l| !l.is_premise).collect();
        if proved.is_empty() {
            continue;
        }
        let ns = law_group_namespace(&pkg.name, &g.name);
        let _ = writeln!(out, "\nnamespace {ns}");
        for law in proved {
            let _ = writeln!(
                out,
                "attribute [scoped simp] {}.Challenge.law_{}_{}",
                pkg.name,
                lean_ident(&g.name),
                lean_ident(&law.name)
            );
        }
        let _ = writeln!(out, "end {ns}");
    }
    Ok(out)
}

/// Replace the owned import block of an existing `Pkg.Proofs` source.
#[must_use]
pub fn refresh_proofs_imports(existing: &str, pkg: &V2Package) -> String {
    match (existing.find(IMPORTS_BEGIN), existing.find(IMPORTS_END)) {
        (Some(b), Some(e)) if b < e => {
            let end = e + IMPORTS_END.len();
            let tail = existing[end..]
                .strip_prefix('\n')
                .unwrap_or(&existing[end..]);
            format!("{}{}{tail}", &existing[..b], proofs_imports(pkg))
        }
        _ => existing.to_owned(),
    }
}

fn lean_nat_list<T: ToString>(items: impl Iterator<Item = T>) -> String {
    format!(
        "[{}]",
        items.map(|i| i.to_string()).collect::<Vec<_>>().join(", ")
    )
}

fn gen_source(pkg: &V2Package) -> String {
    let mut out = header(&[
        format!("public import {}.Spec", pkg.name),
        format!("public import {}.Impl", pkg.name),
        format!("import all {}.Impl", pkg.name),
        "public import KayoPlausible".to_owned(),
    ]);
    let d = &pkg.guard_dict;
    let ints = lean_nat_list(d.int.iter().map(|i| {
        if *i < 0 {
            format!("({i})")
        } else {
            i.to_string()
        }
    }));
    let strings = format!(
        "[{}]",
        d.string
            .iter()
            .map(|s| super::expr::lean_str_lit(s))
            .collect::<Vec<_>>()
            .join(", ")
    );
    let mut body = format!(
        "def guardDict : KayoPlausible.GuardDict where\n  u8 := {}\n  u16 := {}\n  u32 := {}\n  u64 := {}\n  int := {ints}\n  nat := {}\n  string := {strings}\n\ndef genConfig (size : Nat) : KayoPlausible.GenConfig := {{ size := size, guards := guardDict }}\n",
        lean_nat_list(d.u8.iter()),
        lean_nat_list(d.u16.iter()),
        lean_nat_list(d.u32.iter()),
        lean_nat_list(d.u64.iter()),
        lean_nat_list(d.nat.iter()),
    );
    for p in &pkg.plausible {
        match p {
            V2Plausible::Enum { name, ctors } => {
                let gens: Vec<String> = ctors
                    .iter()
                    .map(|c| format!("pure {}.{}.{}", pkg.name, name, lean_ident(c)))
                    .collect();
                if let Some((first, rest)) = gens.split_first() {
                    let _ = writeln!(
                        body,
                        "instance : KayoPlausible.Arbitrary {}.{name} := ⟨KayoPlausible.Gen.oneOf ({first}) [{}]⟩",
                        pkg.name,
                        rest.join(", ")
                    );
                }
            }
            V2Plausible::Struct { name, fields } => {
                let binds = fields.iter().fold(String::new(), |mut out, f| {
                    let _ = writeln!(out, "    let {} ← KayoPlausible.arbitrary", lean_ident(f));
                    out
                });
                let init = fields
                    .iter()
                    .map(|f| lean_ident(f))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(
                    body,
                    "instance : KayoPlausible.Arbitrary {0}.{name} where\n  arbitrary := do\n{binds}    pure {{ {init} }}",
                    pkg.name
                );
            }
        }
    }
    section(
        &mut out,
        true,
        &format!("{}.Gen", pkg.name),
        &body,
        &opens(pkg),
    );
    out
}

fn lakefile(pkg: &V2Package, opts: &V2Options) -> Result<String, LangError> {
    let path = |p: &Path| -> Result<String, LangError> {
        let abs = p.canonicalize().map_err(|e| backend_error(&e))?;
        abs.to_str()
            .map(super::expr::lean_str_lit)
            .ok_or_else(|| error("non-UTF8 package path"))
    };
    let mut out = format!(
        "import Lake\nopen Lake DSL\n\npackage «kayo-v2-{}» where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n\nrequire «kayo-prelude» from {}\n",
        pkg.name.to_ascii_lowercase(),
        path(&opts.prelude_dir)?
    );
    let mut roots = vec!["Spec", "Impl", "Challenge", "Proofs"];
    if let Some(dir) = &opts.plausible_dir {
        let _ = writeln!(out, "require «kayo-plausible» from {}", path(dir)?);
        roots.push("Gen");
    }
    let roots: Vec<String> = roots.iter().map(|r| format!("`{}.{r}", pkg.name)).collect();
    let globs = roots
        .iter()
        .map(|r| format!(".one {r}"))
        .chain(std::iter::once(format!(
            ".andSubmodules `{}.Sidecar",
            pkg.name
        )))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = write!(
        out,
        "\n@[default_target] lean_lib {} where\n  roots := #[{}]\n  globs := #[{globs}]\n",
        pkg.name,
        roots.join(", ")
    );
    Ok(out)
}

/// Comparator configuration of the frozen package.
///
/// # Errors
/// Returns the errors of [`V2Package::manifest`].
pub fn comparator_config(pkg: &V2Package) -> Result<serde_json::Value, LangError> {
    let m = pkg.manifest()?;
    Ok(serde_json::json!({
        "challenge_module": m.challenge_module,
        "solution_module": m.solution_module,
        "theorem_names": m.theorems,
        "permitted_axioms": PERMITTED_AXIOMS,
    }))
}

fn check_package(pkg: &V2Package) -> Result<(), LangError> {
    if pkg.name.is_empty()
        || !pkg.name.starts_with(|c: char| c.is_ascii_uppercase())
        || !pkg.name.chars().all(|c| c.is_ascii_alphanumeric())
    {
        return Err(error(format!("invalid v2 package name `{}`", pkg.name)));
    }
    for r in &pkg.refinements {
        for m in [&r.impl_machine, &r.spec_machine] {
            if !pkg.sems.iter().any(|s| &s.machine == m) {
                return Err(error(format!(
                    "refinement `{}` needs the Sem of machine `{m}`; bind it with V2Package::bind_sem",
                    r.name
                )));
            }
        }
        if let Some(s) = pkg.sems.iter().find(|s| s.machine == r.spec_machine)
            && s.side == SemSide::Subject
        {
            return Err(error(format!(
                "specification machine `{}` of refinement `{}` must be exposed in Spec",
                r.spec_machine, r.name
            )));
        }
    }
    for s in &pkg.sidecars {
        let prefix = format!("{}.Sidecar.Proofs.", pkg.name);
        if !s.module.starts_with(&prefix) {
            return Err(error(format!(
                "sidecar module `{}` must live under `{prefix}`",
                s.module
            )));
        }
    }
    Ok(())
}

/// Emit the package files.
///
/// `Pkg/Proofs.lean` is a scaffold; [`write_v2_package`] keeps an existing one.
///
/// # Errors
/// Returns an error for missing `Sem` bindings, invalid names, lint violations, or a
/// `#[proof_only]` relation named in the challenge.
pub fn emit_v2_package(pkg: &V2Package, opts: &V2Options) -> Result<BackendOutput, LangError> {
    check_package(pkg)?;
    let name = &pkg.name;
    let challenge = challenge_source(pkg)?;
    let mut files = vec![
        ("lean-toolchain".to_owned(), format!("{TOOLCHAIN}\n")),
        ("lakefile.lean".to_owned(), lakefile(pkg, opts)?),
        (format!("{name}/Spec.lean"), spec_source(pkg)),
        (format!("{name}/Impl.lean"), impl_source(pkg)),
        (format!("{name}/Challenge.lean"), challenge.clone()),
        (format!("{name}/Proofs.lean"), proofs_scaffold(pkg)?),
    ];
    if opts.plausible_dir.is_some() {
        files.push((format!("{name}/Gen.lean"), gen_source(pkg)));
    }
    let mut violations = Vec::new();
    for (path, src) in &files {
        let is_lean = Path::new(path)
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("lean"));
        if is_lean && path != "lakefile.lean" {
            violations.extend(lint_v2_source(path, src));
        }
    }
    let leaked = proof_only_mentions(&challenge, name, &pkg.proof_only_relations);
    if !leaked.is_empty() {
        violations.push(format!(
            "{name}/Challenge.lean names #[proof_only] relation(s) {leaked:?}"
        ));
    }
    if !violations.is_empty() {
        return Err(error(format!(
            "kayo2lean v2 policy rejected the package:\n  - {}",
            violations.join("\n  - ")
        )));
    }
    let manifest = toml::to_string(&pkg.manifest()?).map_err(|e| backend_error(&e))?;
    files.push(("kayo-v2.toml".to_owned(), manifest));
    let cfg =
        serde_json::to_string_pretty(&comparator_config(pkg)?).map_err(|e| backend_error(&e))?;
    files.push(("comparator.json".to_owned(), cfg));
    Ok(BackendOutput {
        files: files
            .into_iter()
            .map(|(path, contents)| EmittedFile { path, contents })
            .collect(),
    })
}

/// Write the package into `out_dir`, keeping prover-owned `Pkg/Proofs.lean` (refreshing only its
/// owned import block) and every sidecar module. Returns the number of written files.
///
/// # Errors
/// Returns the errors of [`emit_v2_package`] and filesystem errors.
pub fn write_v2_package(
    pkg: &V2Package,
    opts: &V2Options,
    out_dir: &Path,
) -> Result<usize, LangError> {
    let output = emit_v2_package(pkg, opts)?;
    let proofs = format!("{}/Proofs.lean", pkg.name);
    let mut written = 0;
    for file in output.files {
        let path = out_dir.join(&file.path);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).map_err(|e| backend_error(&e))?;
        }
        let contents = if file.path == proofs {
            match std::fs::read_to_string(&path) {
                Ok(existing) => refresh_proofs_imports(&existing, pkg),
                Err(_) => file.contents,
            }
        } else {
            file.contents
        };
        if std::fs::read(&path).is_ok_and(|b| b == contents.as_bytes()) {
            continue;
        }
        std::fs::write(&path, contents).map_err(|e| backend_error(&e))?;
        written += 1;
    }
    Ok(written)
}

fn int_width(ty: &serde_json::Value) -> Option<&str> {
    ty.get("Int").and_then(serde_json::Value::as_str)
}

fn add_literal(dict: &mut GuardDict, value: i128, width: Option<&str>) {
    for v in [value.saturating_sub(1), value, value.saturating_add(1)] {
        match width {
            Some("U8") => {
                if let Ok(x) = u8::try_from(v) {
                    dict.u8.insert(x);
                }
            }
            Some("U16") => {
                if let Ok(x) = u16::try_from(v) {
                    dict.u16.insert(x);
                }
            }
            Some("U32") => {
                if let Ok(x) = u32::try_from(v) {
                    dict.u32.insert(x);
                }
            }
            Some("U64") => {
                if let Ok(x) = u64::try_from(v) {
                    dict.u64.insert(x);
                }
            }
            _ => {
                dict.int.insert(v);
            }
        }
        if let Ok(n) = u128::try_from(v) {
            dict.nat.insert(n);
        }
    }
}

/// Collect literal leaves of a serialized expression or pattern.
fn literals(v: &serde_json::Value, dict: &mut GuardDict) {
    match v {
        serde_json::Value::Object(map) => {
            if let Some(serde_json::Value::Array(parts)) = map.get("Int")
                && let [n, ty] = parts.as_slice()
                && let Some(n) = n.as_i64()
            {
                add_literal(dict, i128::from(n), int_width(ty));
                return;
            }
            if let Some(n) = map.get("Int").and_then(serde_json::Value::as_i64) {
                add_literal(dict, i128::from(n), None);
                return;
            }
            if let Some(serde_json::Value::Array(parts)) = map.get("Str")
                && let Some(s) = parts.first().and_then(serde_json::Value::as_str)
            {
                dict.string.insert(s.to_owned());
                return;
            }
            if let Some(s) = map.get("Str").and_then(serde_json::Value::as_str) {
                dict.string.insert(s.to_owned());
                return;
            }
            for child in map.values() {
                literals(child, dict);
            }
        }
        serde_json::Value::Array(items) => {
            for child in items {
                literals(child, dict);
            }
        }
        _ => {}
    }
}

const COMPARISONS: [&str; 6] = ["Eq", "Ne", "Lt", "Le", "Gt", "Ge"];

/// Walk a serialized expression, collecting literals of guards.
fn guards(v: &serde_json::Value, dict: &mut GuardDict) {
    match v {
        serde_json::Value::Object(map) => {
            for (key, child) in map {
                match key.as_str() {
                    "If" => {
                        if let Some(cond) = child.get("cond") {
                            literals(cond, dict);
                        }
                    }
                    "Match" => {
                        for arm in child
                            .get("arms")
                            .and_then(serde_json::Value::as_array)
                            .into_iter()
                            .flatten()
                        {
                            if let Some(pat) = arm.get(0) {
                                literals(pat, dict);
                            }
                        }
                    }
                    "Assert" | "IsPat" => literals(child, dict),
                    "Binary"
                        if child
                            .get("op")
                            .and_then(serde_json::Value::as_str)
                            .is_some_and(|op| COMPARISONS.contains(&op)) =>
                    {
                        for side in ["lhs", "rhs"] {
                            if let Some(e) = child.get(side) {
                                literals(e, dict);
                            }
                        }
                    }
                    _ => {}
                }
                guards(child, dict);
            }
        }
        serde_json::Value::Array(items) => {
            for child in items {
                guards(child, dict);
            }
        }
        _ => {}
    }
}

/// Guard-literal dictionary of every expression of `core` (literals and their neighbors).
#[must_use]
pub fn extract_guard_dict(core: &CoreProgram) -> GuardDict {
    let mut dict = GuardDict::default();
    core.for_each_expr(|e| {
        if let Ok(v) = serde_json::to_value(e) {
            guards(&v, &mut dict);
        }
    });
    dict
}

type IfaceRow = (String, Vec<(String, String)>, String);

fn iface_decl(name: &str, generics: &[CoreGenericParam], rows: &[IfaceRow]) -> String {
    let mut params = String::new();
    let mut args = String::new();
    for g in generics {
        let _ = match g {
            CoreGenericParam::ConstNat { name } => write!(params, " ({} : Nat)", lean_ident(name)),
            other => write!(params, " ({} : Type)", lean_ident(other.name())),
        };
        let _ = write!(args, " {}", lean_ident(g.name()));
    }
    let n = lean_ident(name);
    let mut out = format!("inductive {n}.Q{params} where\n");
    if rows.is_empty() {
        let _ = writeln!(out, "  | none");
    }
    for (op, ps, _) in rows {
        let _ = write!(out, "  | {op}");
        for (p, t) in ps {
            let _ = write!(out, " ({p} : {t})");
        }
        out.push('\n');
    }
    let _ = writeln!(out, "\ndef {n}.R{params} : {n}.Q{args} → Type");
    if rows.is_empty() {
        let _ = writeln!(out, "  | .none => Empty");
    }
    for (op, ps, ret) in rows {
        let wild = " _".repeat(ps.len());
        let _ = writeln!(out, "  | .{op}{wild} => {ret}");
    }
    let _ = writeln!(
        out,
        "\ndef {n}{params} : KayoPrelude.Iface := ⟨{n}.Q{args}, {n}.R{args}⟩\n"
    );
    out
}

fn law_source(core: &CoreProgram, types: &TypeCtx, law: &LawDecl) -> Result<String, LangError> {
    if types.world_fuel.contains(&law.name) {
        return Err(error(format!(
            "law `{}` needs fuel, which kayo2lean v2 statements do not support",
            law.name
        )));
    }
    let mut out = String::new();
    emit_lean_law(&mut out, core, types, law);
    Ok(out)
}

fn machine_name(ty: &TypeExpr) -> Result<String, LangError> {
    match ty {
        TypeExpr::Named(n, _) => Ok(n.clone()),
        other => Err(error(format!("refinement side {other:?} is not a machine"))),
    }
}

fn refinement(r: &CoreRefinement) -> Result<V2Refinement, LangError> {
    Ok(V2Refinement {
        name: r.name.clone(),
        impl_machine: machine_name(&r.impl_ty)?,
        spec_machine: machine_name(&r.spec_ty)?,
        allow_undef: r.allow_undef.clone(),
        using: r
            .using_groups
            .iter()
            .map(|u| V2Using {
                group: u.group.clone(),
                version: u.version.clone(),
                except: u.except.clone(),
            })
            .collect(),
        map_hint: r.map_expr.as_ref().map(|e| format!("{e:?}")),
    })
}

impl V2Package {
    /// Lower `core` into package `name`.
    ///
    /// Types, constants, effect hooks, `pub transparent fn`s and law statements go to `Spec`;
    /// every other function is a hidden Subject in `Impl`. Bodies reuse the v1 Lean expression
    /// lowering (`open KayoSpec`). Machine `Sem` values are bound with [`Self::bind_sem`].
    ///
    /// # Errors
    /// Returns an error for constructs the v2 layout does not lower yet: fuel-bounded or
    /// mutually recursive function groups, data types that refer to machines, and laws that
    /// need fuel.
    pub fn from_core(core: &CoreProgram, name: &str) -> Result<Self, LangError> {
        let types = TypeCtx::from_core(core);
        let order = crate::lang::analyze::world2_order(core)?;
        let mut planned = types.clone();
        planned.plan_entry_fuel(core, &order);
        if !planned.timeout.is_empty() {
            return Err(error(
                "kayo2lean v2 does not lower fuel-bounded functions yet",
            ));
        }
        let mut project = Project::default();
        if !emit_data_decls_topo(&mut project, core).is_empty() {
            return Err(error(
                "kayo2lean v2 does not lower data types that refer to machines yet",
            ));
        }
        project.flush_shared_types();
        emit_lean_hooks(&mut project.shared, core);
        emit_lean_consts(&mut project.shared, core, &planned);
        let mut pkg = Self {
            name: name.to_owned(),
            v1_helpers: true,
            ..Self::default()
        };
        pkg.spec.push(V2Decl {
            name: "__types".to_owned(),
            source: std::mem::take(&mut project.shared),
        });
        pkg.spec.extend(abi_decls(core));
        let by_name: BTreeMap<&str, _> = core.fns.iter().map(|f| (f.name.as_str(), f)).collect();
        for group in &planned.groups {
            if planned.fuel.contains_key(&group[0]) || group.len() > 1 {
                return Err(error(format!(
                    "kayo2lean v2 does not lower recursive group `{}` yet",
                    group.join(", ")
                )));
            }
            let Some(f) = by_name.get(group[0].as_str()) else {
                continue;
            };
            let mut src = String::new();
            emit_function(&mut src, core, &planned, f, false);
            let src = src.replace("@[expose] ", "");
            let decl = V2Decl {
                name: planned.fn_ident(&f.name),
                source: src,
            };
            if f.is_transparent {
                pkg.spec.push(decl);
            } else {
                pkg.impl_subject.push(decl);
            }
        }
        check_transparent_refs(core)?;
        for law in &core.laws {
            pkg.laws.push(V2Law {
                name: law.name.clone(),
                source: law_source(core, &planned, law)?,
                is_premise: law.is_premise,
            });
        }
        for g in &core.law_groups {
            let mut laws = Vec::new();
            for law in &g.laws {
                laws.push(V2Law {
                    name: law.name.clone(),
                    source: law_source(core, &planned, law)?,
                    is_premise: law.is_premise,
                });
            }
            pkg.law_groups.push(V2LawGroup {
                name: g.name.clone(),
                version: g.version.clone(),
                laws,
            });
        }
        pkg.proof_only_relations = core
            .relations
            .iter()
            .filter(|r| r.proof_only)
            .map(|r| r.name.clone())
            .collect();
        for r in &core.refinements {
            pkg.refinements.push(refinement(r)?);
        }
        pkg.guard_dict = extract_guard_dict(core);
        pkg.plausible = plausible_types(core);
        Ok(pkg)
    }
}

fn abi_decls(core: &CoreProgram) -> Vec<V2Decl> {
    let mut decls = Vec::new();
    for abi in core.abis.iter().filter(|a| a.kind == IfaceKind::Abi) {
        let mut rows: Vec<IfaceRow> = abi
            .fns
            .iter()
            .map(|f| {
                (
                    lean_ident(&f.name),
                    f.params
                        .iter()
                        .map(|p| (lean_ident(&p.name), lean_type(&p.ty)))
                        .collect(),
                    lean_type(&f.ret_ty),
                )
            })
            .collect();
        rows.extend(abi.rules.iter().map(|r| {
            (
                lean_ident(&r.name),
                r.params
                    .iter()
                    .map(|p| (lean_ident(&p.name), lean_type(&p.ty)))
                    .collect(),
                r.ret_ty
                    .as_ref()
                    .map_or_else(|| "Unit".to_owned(), lean_type),
            )
        }));
        decls.push(V2Decl {
            name: abi.name.clone(),
            source: iface_decl(&abi.name, &abi.generic_params, &rows),
        });
    }
    decls
}

fn check_transparent_refs(core: &CoreProgram) -> Result<(), LangError> {
    let spec_names: BTreeSet<&str> = core
        .fns
        .iter()
        .filter(|f| f.is_transparent)
        .map(|f| f.name.as_str())
        .collect();
    for f in core.fns.iter().filter(|f| f.is_transparent) {
        let mut called = Vec::new();
        if let Ok(v) = serde_json::to_value(&f.body) {
            collect_calls(&v, &mut called);
        }
        for c in called {
            if core.fns.iter().any(|g| g.name == c) && !spec_names.contains(c.as_str()) {
                return Err(error(format!(
                    "transparent fn `{}` refers to hidden Subject `{c}` (E-transparent-private-ref)",
                    f.name
                )));
            }
        }
    }
    Ok(())
}

fn plausible_types(core: &CoreProgram) -> Vec<V2Plausible> {
    let mut out = Vec::new();
    for e in &core.enums {
        if e.variants
            .iter()
            .all(|v| matches!(v.kind, crate::lang::core_ir::VariantKind::Unit))
            && e.type_params.is_empty()
        {
            out.push(V2Plausible::Enum {
                name: e.name.clone(),
                ctors: e.variants.iter().map(|v| v.name.clone()).collect(),
            });
        }
    }
    for s in core.structs.iter().filter(|s| s.type_params.is_empty()) {
        out.push(V2Plausible::Struct {
            name: s.name.clone(),
            fields: s.fields.iter().map(|f| f.name.clone()).collect(),
        });
    }
    out
}

fn collect_calls(v: &serde_json::Value, out: &mut Vec<String>) {
    match v {
        serde_json::Value::Object(map) => {
            if let Some(call) = map.get("Call")
                && let Some(callee) = call
                    .get("callee")
                    .or_else(|| call.get("name"))
                    .and_then(serde_json::Value::as_str)
            {
                out.push(callee.to_owned());
            }
            for child in map.values() {
                collect_calls(child, out);
            }
        }
        serde_json::Value::Array(items) => {
            for child in items {
                collect_calls(child, out);
            }
        }
        _ => {}
    }
}

/// Lean source and manifest of the refinement challenge `name` of `core` plus its tactic-mode
/// proof scaffold, for `MetaKind::Refinement`.
///
/// # Errors
/// Returns an error for unknown refinements or unsupported constructs.
pub fn refinement_challenge(
    core: &CoreProgram,
    pkg_name: &str,
    name: &str,
) -> Result<(String, String), LangError> {
    let r = core
        .refinements
        .iter()
        .find(|r| r.name == name)
        .ok_or_else(|| error(format!("unknown refinement {name}")))?;
    let mut pkg = V2Package {
        name: pkg_name.to_owned(),
        refinements: vec![refinement(r)?],
        proof_only_relations: core
            .relations
            .iter()
            .filter(|r| r.proof_only)
            .map(|r| r.name.clone())
            .collect(),
        ..V2Package::default()
    };
    for g in &core.law_groups {
        pkg.law_groups.push(V2LawGroup {
            name: g.name.clone(),
            version: g.version.clone(),
            laws: g
                .laws
                .iter()
                .map(|l| V2Law {
                    name: l.name.clone(),
                    source: String::new(),
                    is_premise: l.is_premise,
                })
                .collect(),
        });
    }
    let challenge = challenge_source(&pkg)?;
    let leaked = proof_only_mentions(&challenge, pkg_name, &pkg.proof_only_relations);
    if !leaked.is_empty() {
        return Err(error(format!(
            "refinement challenge names #[proof_only] relation(s) {leaked:?}"
        )));
    }
    Ok((challenge, proofs_scaffold(&pkg)?))
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    fn root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
    }

    fn opts(gen_module: bool) -> V2Options {
        V2Options {
            prelude_dir: root().join("lean/kayo-prelude"),
            plausible_dir: gen_module.then(|| root().join("lean/kayo-plausible")),
        }
    }

    fn law(name: &str, body: &str, is_premise: bool) -> V2Law {
        V2Law {
            name: name.to_owned(),
            source: format!("def law_{name} : Prop := {body}"),
            is_premise,
        }
    }

    pub(crate) fn toy() -> V2Package {
        let mut pkg = V2Package {
            name: "Toy".to_owned(),
            spec: vec![V2Decl {
                name: "spec_step".to_owned(),
                source: "inductive Ev where\n  | tick\n  deriving DecidableEq\n\ndef F : KayoPrelude.Iface := ⟨Unit, fun _ => Nat⟩\n\ndef specStep (n : Nat) : Nat := n + 1\n".to_owned(),
            }],
            impl_reviewed: vec![V2Decl {
                name: "impl_init".to_owned(),
                source: "def implInit : Nat := 0".to_owned(),
            }],
            impl_subject: vec![V2Decl {
                name: "implStep".to_owned(),
                source: "def implStep (n : Nat) : Nat := n + 1".to_owned(),
            }],
            law_groups: vec![V2LawGroup {
                name: "arith".to_owned(),
                version: "1.0.0".to_owned(),
                laws: vec![
                    law("succ_pos", "∀ n : Nat, 0 < specStep n", false),
                    law("fast", "True", true),
                ],
            }],
            refinements: vec![V2Refinement {
                name: "refines".to_owned(),
                impl_machine: "A".to_owned(),
                spec_machine: "B".to_owned(),
                allow_undef: vec!["div_zero".to_owned()],
                using: vec![V2Using {
                    group: "arith".to_owned(),
                    version: "1.0.0".to_owned(),
                    except: vec![],
                }],
                map_hint: Some("simR".to_owned()),
            }],
            proof_only_relations: vec!["simR".to_owned()],
            sidecars: vec![SidecarDischarge {
                premise: "arith.fast".to_owned(),
                module: "Toy.Sidecar.Proofs.Fast".to_owned(),
            }],
            plausible: vec![V2Plausible::Enum {
                name: "Ev".to_owned(),
                ctors: vec!["tick".to_owned()],
            }],
            ..V2Package::default()
        };
        pkg.guard_dict.u8.extend([6, 7, 8]);
        pkg.guard_dict.int.extend([-1, 0, 1]);
        pkg.guard_dict.nat.extend([0, 1, 6, 7, 8]);
        pkg.guard_dict.string.insert("halt".to_owned());
        let sem = |name: &str, init: &str, step: &str| {
            format!(
                "def {name}.sem : KayoPrelude.Sem KayoPrelude.Iface.empty F Ev where\n  St := Nat\n  init _ s := s = {init}\n  step s es s' := s' = {step} s ∧ es = [Ev.tick]\n  ret _ s es o := es = [] ∧ o = .ok s\n  abort _ _ _ := False\n  call _ _ q _ := nomatch q\n  afterCall q _ _ _ := nomatch q\n"
            )
        };
        pkg.bind_sem("A", SemSide::Subject, sem("A", "implInit", "implStep"));
        pkg.bind_sem("B", SemSide::Spec, sem("B", "0", "specStep"));
        pkg
    }

    fn files(pkg: &V2Package, gen_module: bool) -> BTreeMap<String, String> {
        emit_v2_package(pkg, &opts(gen_module))
            .expect("emit")
            .files
            .into_iter()
            .map(|f| (f.path, f.contents))
            .collect()
    }

    #[test]
    fn emits_spec_impl_proofs_challenge_and_gen_modules() {
        let files = files(&toy(), true);
        let spec = &files["Toy/Spec.lean"];
        assert!(spec.starts_with("module\n\npublic import KayoPrelude.V2\n"));
        assert!(spec.contains("@[expose] public section\nnamespace Toy\n"));
        assert!(spec.contains("def B.sem"));
        assert!(spec.contains("namespace Toy.Laws.arith\n"));
        assert!(spec.contains("def undefLabels : List (String × UInt16) := [(\"div_zero\", 64)]"));
        assert!(!spec.contains("@[expose] inductive") && !spec.contains("@[expose] structure"));

        let imp = &files["Toy/Impl.lean"];
        let (exposed, hidden) = imp
            .split_once("\npublic section\n")
            .expect("hidden section");
        assert!(exposed.contains("@[expose] public section") && exposed.contains("def implInit"));
        assert!(!exposed.contains("implStep") && !exposed.contains("A.sem"));
        assert!(hidden.contains("def implStep") && hidden.contains("def A.sem"));
        assert!(!hidden.contains("@[expose]"));
        assert!(imp.contains("public import Toy.Spec") && !imp.contains("import all"));

        let challenge = &files["Toy/Challenge.lean"];
        assert!(challenge.contains(
            "public theorem refines (h_fast : Toy.Laws.arith.law_fast) : KayoPrelude.Refines Toy.A.sem (KayoPrelude.Sem.absorbUB (fun l : UInt16 => l ∈ ([64] : List UInt16)) Toy.B.sem) := sorry"
        ));
        assert!(
            challenge.contains(
                "public theorem law_arith_succ_pos : Toy.Laws.arith.law_succ_pos := sorry"
            )
        );
        assert!(challenge.contains(
            "public theorem thm_e2e_discharged_arith_fast : Toy.Laws.arith.law_fast := sorry"
        ));
        assert!(
            !challenge.contains("simR")
                && !challenge.contains("SimUp")
                && !challenge.contains("import all")
        );

        let proofs = &files["Toy/Proofs.lean"];
        assert!(proofs.contains("-- kayo:imports begin\npublic import Toy.Spec\npublic import Toy.Impl\nimport all Toy.Impl\npublic import Toy.Sidecar.Proofs.Fast\n-- kayo:imports end"));
        assert!(proofs.contains("open scoped Toy.Laws.arith in\npublic theorem refines"));
        assert!(proofs.contains(":= by\n"));
        assert!(proofs.contains(
            "namespace Toy.Laws.arith\nattribute [scoped simp] Toy.Challenge.law_arith_succ_pos"
        ));
        assert!(!proofs.contains("thm_e2e_discharged_arith_fast"));

        let gen_src = &files["Toy/Gen.lean"];
        assert!(
            gen_src.contains("public import KayoPlausible")
                && gen_src.contains("import all Toy.Impl")
        );
        assert!(
            gen_src.contains("  u8 := [6, 7, 8]\n") && gen_src.contains("  int := [(-1), 0, 1]\n")
        );
        assert!(gen_src.contains("instance : KayoPlausible.Arbitrary Toy.Ev"));

        let manifest: V2Manifest = toml::from_str(&files["kayo-v2.toml"]).expect("manifest");
        assert_eq!(
            manifest.theorems,
            [
                "Toy.Challenge.refines",
                "Toy.Challenge.law_arith_succ_pos",
                "Toy.Challenge.thm_e2e_discharged_arith_fast"
            ]
        );
        assert_eq!(manifest.subject_roots, ["Toy.implStep", "Toy.A.sem"]);
        assert_eq!(manifest.impl_roots, ["Toy.A.sem"]);
        assert_eq!(manifest.spec_roots, ["Toy.B.sem"]);
        assert_eq!(manifest.proof_only, ["Toy.simR"]);
        assert_eq!(
            manifest.sidecar_theorems["Toy.Challenge.thm_e2e_discharged_arith_fast"],
            "arith.fast"
        );
        let cfg: serde_json::Value = serde_json::from_str(&files["comparator.json"]).expect("cfg");
        assert_eq!(cfg["solution_module"], "Toy.Proofs");
        assert!(
            !files.contains_key("Toy/Gen.lean")
                || files["lakefile.lean"].contains("kayo-plausible")
        );
        assert!(!self::files(&toy(), false).contains_key("Toy/Gen.lean"));
    }

    #[test]
    fn lint_bans_global_simp_and_untrusted_constructs() {
        let bad = [
            "@[simp] theorem t : True := trivial",
            "@[simp, grind] theorem t : True := trivial",
            "attribute [simp] foo",
            "@[grind =] theorem t : 1 = 1 := rfl",
            "theorem t : 2 = 2 := by native_decide",
            "theorem t : 2 = 2 := by bv_decide",
            "def f := Lean.ofReduceBool",
            "axiom a : Lean.trustCompiler",
            "theorem t : False := sorryAx False",
            "@[implemented_by g] def f := 1",
            "@[extern \"c\"] def f := 1",
            "@[expose] structure S where\n  x : Nat",
            "@[expose] public inductive I where\n  | a",
        ];
        for src in bad {
            assert!(!lint_v2_source("X.lean", src).is_empty(), "{src}");
        }
        let good = [
            "@[scoped simp] theorem t : True := trivial",
            "attribute [scoped simp] foo\nattribute [local simp] bar\nattribute [-simp] baz",
            "@[expose] public section\nstructure S where\n  x : Nat",
            "-- native_decide is banned\n/- @[simp] -/ theorem t : True := trivial",
            "def external := 1",
            "@[scoped grind =] theorem t : 1 = 1 := rfl",
        ];
        for src in good {
            assert!(
                lint_v2_source("X.lean", src).is_empty(),
                "{src}: {:?}",
                lint_v2_source("X.lean", src)
            );
        }
        let mut pkg = toy();
        pkg.spec[0]
            .source
            .push_str("\n@[simp] theorem leak : True := trivial\n");
        let err = emit_v2_package(&pkg, &opts(false)).expect_err("global simp");
        assert!(err.to_string().contains("global `@[simp]`"), "{err}");
    }

    #[test]
    fn proof_only_relations_stay_existential_witnesses() {
        let pkg = toy();
        let stmt = pkg
            .refinement_statement(&pkg.refinements[0])
            .expect("statement");
        assert!(stmt.contains("KayoPrelude.Refines") && !stmt.contains("simR"));
        assert_eq!(
            proof_only_mentions("theorem x : Toy.simR 1 1", "Toy", &pkg.proof_only_relations),
            ["simR"]
        );
        assert_eq!(
            proof_only_mentions(
                "theorem x : Toy.simR.mk = 1",
                "Toy",
                &pkg.proof_only_relations
            ),
            ["simR"]
        );
        assert!(
            proof_only_mentions(
                "-- simR\ntheorem x : True",
                "Toy",
                &pkg.proof_only_relations
            )
            .is_empty()
        );
        let mut leaky = toy();
        leaky.refinements[0].impl_machine = "simR".to_owned();
        leaky.bind_sem("simR", SemSide::Subject, "def simR.sem := 0".to_owned());
        let err = emit_v2_package(&leaky, &opts(false)).expect_err("proof_only in challenge");
        assert!(err.to_string().contains("#[proof_only]"), "{err}");
    }

    #[test]
    fn missing_sem_and_bad_sidecar_fail_closed() {
        let mut pkg = toy();
        pkg.sems.retain(|s| s.machine != "A");
        assert!(emit_v2_package(&pkg, &opts(false)).is_err());
        let mut pkg = toy();
        pkg.sidecars[0].module = "Other.Fast".to_owned();
        assert!(emit_v2_package(&pkg, &opts(false)).is_err());
        let mut pkg = toy();
        pkg.sidecars[0].premise = "arith.succ_pos".to_owned();
        assert!(
            emit_v2_package(&pkg, &opts(false)).is_err(),
            "a law is not a premise"
        );
        let mut pkg = toy();
        pkg.refinements[0].using[0].version = "2.0.0".to_owned();
        assert!(emit_v2_package(&pkg, &opts(false)).is_err());
    }

    #[test]
    fn proofs_import_block_is_refreshed_in_place() {
        let pkg = toy();
        let edited = format!(
            "module\n\n{IMPORTS_BEGIN}\npublic import Toy.Spec\n{IMPORTS_END}\n\ntheorem mine : True := trivial\n"
        );
        let refreshed = refresh_proofs_imports(&edited, &pkg);
        assert!(refreshed.contains("import all Toy.Impl\npublic import Toy.Sidecar.Proofs.Fast\n-- kayo:imports end\n\ntheorem mine"));
    }

    #[test]
    fn bitvec_casts_only_presburger_equal_widths() {
        let n = ConstNatExpr::var("N".to_owned());
        let one = ConstNatExpr::lit(1).expect("lit");
        let n1 = n.add(&one).expect("sum");
        let one_n = one.add(&n).expect("sum");
        assert_eq!(n1, one_n);
        assert_eq!(
            bitvec_width_cast("x", "(N + 1)", &n1, &one_n).expect("same"),
            "x"
        );
        assert_eq!(
            bitvec_width_cast("x", "(1 + N)", &one_n, &n1).expect("cast"),
            "(BitVec.cast (by omega) (x) : BitVec (N + 1))"
        );
        assert!(bitvec_width_cast("x", "N", &n, &n1).is_err());
    }

    const SOURCE: &str = r#"
law_group arith@"1.0.0" {
    premise fast: forall x: U8. x == x;
    law refl: forall x: U8. x == x;
}
#[proof_only] relation sim_r(a: U8, b: U8);
pub transparent fn disclosed(x: U8) -> U8 { x }
pub fn step(x: U8) -> U8 { if (x == 7) { 0 } else { x } }
machine Lo { tapes { x: U8, } rule stay { x: v => v, } }
machine Hi { tapes { x: U8, } rule stay { x: v => v, } }
refinement LoRefinesHi : Lo => Hi { allow_undef = { div_zero }; } using arith@"1.0.0";
"#;

    #[test]
    fn from_core_partitions_reviewed_and_subject_and_extracts_guards() {
        let core = crate::lang::elaborate_spec(SOURCE).expect("elaborate");
        let mut pkg = V2Package::from_core(&core, "Pkg").expect("lower");
        assert!(pkg.spec.iter().any(
            |d| d.name == "__kayo_fn_disclosed" && d.source.contains("def __kayo_fn_disclosed")
        ));
        assert!(
            pkg.impl_subject
                .iter()
                .any(|d| d.name == "__kayo_fn_step" && !d.source.contains("@[expose]"))
        );
        assert!(!pkg.spec.iter().any(|d| d.source.contains("__kayo_fn_step")));
        assert!(pkg.guard_dict.u8.contains(&7) && pkg.guard_dict.u8.contains(&8));
        assert_eq!(pkg.proof_only_relations, ["sim_r"]);
        assert_eq!(pkg.refinements[0].impl_machine, "Lo");
        assert_eq!(pkg.law_groups[0].laws.len(), 2);
        assert!(pkg.law_groups[0].laws[0].is_premise);
        assert!(
            emit_v2_package(&pkg, &opts(false)).is_err(),
            "machine Sems must be bound"
        );
        pkg.bind_sem("Lo", SemSide::Subject, "def Lo.sem : Nat := 0".to_owned());
        pkg.bind_sem("Hi", SemSide::Spec, "def Hi.sem : Nat := 0".to_owned());
        let out = emit_v2_package(&pkg, &opts(false)).expect("emit");
        let challenge = out
            .files
            .iter()
            .find(|f| f.path == "Pkg/Challenge.lean")
            .expect("challenge");
        assert!(
            challenge
                .contents
                .contains("(h_fast : Pkg.Laws.arith.law_fast) : KayoPrelude.Refines Pkg.Lo.sem")
        );
    }

    #[test]
    fn meta_refinement_emits_challenge_and_scaffold() {
        use crate::lang::backend::lean::{MetaConfig, MetaKind, MetaVerdict, emit_meta_module};
        let core = crate::lang::elaborate_spec(SOURCE).expect("elaborate");
        let module = emit_meta_module(
            &core,
            "LoRefinesHi",
            MetaKind::Refinement,
            &MetaConfig::default(),
        )
        .expect("refinement meta");
        assert_eq!(module.verdict, MetaVerdict::Proof);
        assert!(module.source.contains("-- kayo:file Pkg/Challenge.lean"));
        assert!(module.source.contains("public theorem LoRefinesHi (h_fast : Pkg.Laws.arith.law_fast) : KayoPrelude.Refines Pkg.Lo.sem (KayoPrelude.Sem.absorbUB (fun l : UInt16 => l ∈ ([64] : List UInt16)) Pkg.Hi.sem) := sorry"));
        assert!(module.source.contains("-- kayo:file Pkg/Proofs.lean"));
        assert!(
            module
                .source
                .contains("open scoped Pkg.Laws.arith in\npublic theorem LoRefinesHi")
        );
        assert!(!module.source.contains("sim_r"));
        assert!(
            emit_meta_module(
                &core,
                "Missing",
                MetaKind::Refinement,
                &MetaConfig::default()
            )
            .is_err()
        );
        assert!(
            emit_meta_module(&core, "Lo", MetaKind::Determinism, &MetaConfig::default()).is_ok()
        );
    }
}
