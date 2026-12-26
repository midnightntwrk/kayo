//! `kayo2lean v2`: Lean 4.37 `module` packages over `KayoPrelude.V2`.
//!
//! A package `Pkg` has five modules:
//! - `Pkg.Spec`: every contract, type, `pub transparent fn`, `abi` interface, `disclosed`
//!   projection, and law and premise statement over them, in `@[expose] public section`s.
//! - `Pkg.Impl`: Reviewed definitions in an `@[expose] public section`, Subject definitions
//!   in a plain `public section`, so their bodies stay hidden from every importer, and in
//!   `@[expose] public section`s the law and premise statements that name a Subject definition.
//! - `Pkg.Proofs`: tactic-mode proofs; the only module with `import all Pkg.Impl`.
//!   It is a scaffold written once and then owned by the prover.
//! - `Pkg.Challenge`: generated and never edited; it states each frozen goal with `sorry`.
//!   A refinement goal is `KayoPrelude.Refines impl spec`, which bundles `impl.Total`,
//!   `accepts_mono` (every query the spec accepts, the implementation accepts) and
//!   `Nonempty (SimUp impl spec)`, so a `#[proof_only] relation` is always an existential
//!   witness and never named in the statement. Machine `Sem`s are derived per refinement
//!   (see [`sem`]).
//! - `Pkg.Gen`: `KayoPlausible` instances and the guard-literal dictionary extracted from
//!   `CoreProgram`.
//!
//! Exposure is decided per section, never per declaration: `public structure` and
//! `public inductive` are exposed by Lean 4.37 itself and never carry `@[expose]`.
//! Simp and grind attributes of a `law_group` are `scoped` to `Pkg.Laws.<group>`; a global
//! `@[simp]` is rejected.

use super::functions::{TypeCtx, emit_function, emit_structural_group};
use super::project::{Project, TOOLCHAIN, backend_error};
use super::support::{LeanSupport, check_lean_support};
use super::{
    LeanClosingPolicy, LeanProfile, LeanUnsupported, TopoValueItem, collect_expr_callees,
    collect_expr_consts, deferred_lean_consts, emit_data_decls_topo, emit_lean_const, emit_lean_consts_filtered, emit_lean_hooks,
    emit_lean_law, lean_const_nat, lean_ident, lean_type, order_fns_and_deferred_consts,
};
use crate::lang::ast::ConstNatExpr;
use crate::lang::backend::{BackendOutput, EmittedFile};
use crate::lang::core_eval::GuardDict;
use crate::lang::core_ir::{
    CoreGenericParam, CoreProgram, Expr, FnDecl, IfaceKind, IntWidth, LawBody, LawDecl,
};
use crate::lang::span::LangError;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

mod sem;

/// First interned code of a dynamic `undef` label (codes below are well known).
pub const FIRST_DYNAMIC_UNDEF: u16 = 64;

/// Axioms a v2 proof may rest on.
pub const PERMITTED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// Tokens rejected in every generated or submitted v2 Lean module, matched against the whole
/// token and against its last `.` component.
pub const BANNED_TOKENS: [&str; 9] = [
    "native_decide",
    "bv_decide",
    "sorryAx",
    "implemented_by",
    "extern",
    "ofReduceBool",
    "ofReduceNat",
    "trustCompiler",
    "skipKernelTC",
];

/// Command keywords of the pinned toolchain rejected anywhere in a prover-owned module
/// (`Pkg.Proofs`, `Pkg.Sidecar.*`), in addition to every `#`-command: everything that runs
/// metaprograms or IO while a module builds, declares syntax, notations, elaborators,
/// simprocs, options, attributes or other environment extensions, adds axioms or unchecked
/// declarations, or changes checking limits. Matched against the whole token and against its
/// last `.` component.
pub const PROVER_BANNED_TOKENS: [&str; 70] = [
    "reduceBool",
    "reduceNat",
    "unsafe",
    "partial",
    "meta",
    "axiom",
    "opaque",
    "implemented_by",
    "extern",
    "attr",
    "run_cmd",
    "run_tac",
    "run_elab",
    "run_meta",
    "by_elab",
    "initialize",
    "builtin_initialize",
    "elab",
    "elab_rules",
    "elab_stx_quot",
    "macro",
    "macro_rules",
    "syntax",
    "declare_syntax_cat",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "binder_predicate",
    "simproc",
    "simproc_decl",
    "simproc_pattern",
    "dsimproc",
    "dsimproc_decl",
    "builtin_simproc",
    "builtin_simproc_decl",
    "builtin_simproc_pattern",
    "builtin_dsimproc",
    "builtin_dsimproc_decl",
    "cbv_simproc",
    "cbv_simproc_decl",
    "cbv_simproc_pattern",
    "builtin_cbv_simproc",
    "builtin_cbv_simproc_decl",
    "builtin_cbv_simproc_pattern",
    "sevalproc",
    "builtin_sevalproc",
    "grind_propagator",
    "builtin_grind_propagator",
    "register_simp_attr",
    "register_label_attr",
    "register_option",
    "register_builtin_option",
    "register_error_explanation",
    "register_linter_set",
    "register_tactic_tag",
    "register_sym_simp",
    "register_sym_dsimp",
    "declare_config_elab",
    "declare_command_config_elab",
    "declare_config_elab_legacy",
    "declare_command_config_elab_legacy",
    "init_quot",
    "unlock_limits",
    "seal",
    "unseal",
    "test_extern",
    "add_decl_doc",
];

/// Commands a line of a prover-owned module may start with (after attributes and the
/// modifiers of [`PROVER_MODIFIERS`]); a continuation line must be indented.
pub const PROVER_COMMANDS: [&str; 22] = [
    "module",
    "import",
    "namespace",
    "end",
    "open",
    "section",
    "variable",
    "universe",
    "set_option",
    "theorem",
    "lemma",
    "def",
    "abbrev",
    "structure",
    "inductive",
    "example",
    "instance",
    "attribute",
    "deriving",
    "termination_by",
    "decreasing_by",
    "where",
];

/// Declaration modifiers allowed before a command of a prover-owned module.
pub const PROVER_MODIFIERS: [&str; 7] = [
    "public",
    "private",
    "protected",
    "noncomputable",
    "nonrec",
    "scoped",
    "local",
];

/// Attributes allowed in a prover-owned module; `simp`, `grind` and `ext` (and erasing any
/// attribute with `-`) only `scoped` or `local`.
pub const PROVER_ATTRIBUTES: [&str; 10] = [
    "expose",
    "reducible",
    "semireducible",
    "irreducible",
    "inline",
    "noinline",
    "instance",
    "simp",
    "grind",
    "ext",
];

/// Options a prover-owned module may set (an entry ending in `.` allows every option below it).
pub const PROVER_OPTIONS: [&str; 12] = [
    "autoImplicit",
    "relaxedAutoImplicit",
    "maxHeartbeats",
    "maxRecDepth",
    "synthInstance.maxHeartbeats",
    "synthInstance.maxSize",
    "diagnostics",
    "diagnostics.threshold",
    "simprocs",
    "pp.",
    "linter.",
    "trace.",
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
    /// Lean source; empty when the `mutual` block of another declaration defines the name.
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
    /// Module whose definitions the statement needs: `Pkg.Impl` when it names a Subject.
    #[serde(default)]
    pub side: SemSide,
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
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct V2Refinement {
    /// Refinement name (the challenge theorem name).
    pub name: String,
    /// `Sem` key of the implementation: `Pkg.<key>.sem`, or a parameter in `sem_params`.
    pub impl_machine: String,
    /// `Sem` key of the specification.
    pub spec_machine: String,
    /// Explicit selection, including an empty selection. Absence observes the whole interface.
    #[serde(default)]
    pub observations: Option<Vec<String>>,
    /// Permitted undefined-behavior labels.
    pub allow_undef: Vec<String>,
    /// Activated law groups.
    pub using: Vec<V2Using>,
    /// Optional `map = …` proof hint; it never enters the statement.
    pub map_hint: Option<String>,
    /// Lean binders of the generic parameters: abi-bounded `Sem`s, then refinement hypotheses.
    #[serde(default)]
    pub binders: Vec<String>,
    /// Keys bound by `binders` rather than by a package `Sem`.
    #[serde(default)]
    pub sem_params: Vec<String>,
    /// Interned `undef` codes of this refinement; empty means interning `allow_undef` alone.
    #[serde(default)]
    pub undef_codes: BTreeMap<String, u16>,
}

/// Which module a machine's `Sem` value or a law statement lives in.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum SemSide {
    /// Exposed in `Pkg.Spec`.
    #[default]
    Spec,
    /// `Pkg.Impl`: a hidden Subject `Sem`, or an exposed statement over hidden Subjects.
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
#[derive(Clone, Debug, Default, PartialEq, Eq)]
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
    /// Guard constants of the program.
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
    /// Explicit selections by theorem. Absent entries use the default projection.
    #[serde(default)]
    pub observations: BTreeMap<String, Vec<String>>,
    /// Interned `undef` labels of each refinement theorem.
    pub undef_labels: BTreeMap<String, BTreeMap<String, u16>>,
}

impl V2Package {
    /// Adds one sidecar discharge per premise key (`name` or `group.name`) in module
    /// `Pkg.Sidecar.Proofs.<lean_package_name(key)>`, sorted by sidecar theorem so the emission
    /// is canonical.
    ///
    /// # Errors
    /// Returns an error for a key that is not a premise of the package.
    pub fn add_sidecars(
        &mut self,
        premises: impl IntoIterator<Item = String>,
    ) -> Result<(), LangError> {
        let mut keys: Vec<String> = premises
            .into_iter()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        keys.sort_by_key(|k| sidecar_theorem(k));
        for premise in keys {
            let known = match premise.split_once('.') {
                Some((group, law)) => self.law_groups.iter().any(|g| {
                    g.name == group && g.laws.iter().any(|l| l.name == law && l.is_premise)
                }),
                None => self.laws.iter().any(|l| l.name == premise && l.is_premise),
            };
            if !known {
                return Err(error(format!(
                    "sidecar premise `{premise}` is not a premise of package `{}`",
                    self.name
                )));
            }
            let module = format!(
                "{}.Sidecar.Proofs.{}",
                self.name,
                lean_package_name(&premise)
            );
            self.sidecars.push(SidecarDischarge { premise, module });
        }
        Ok(())
    }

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

    fn sem_ref(&self, key: &str) -> String {
        format!("{}.{key}.sem", self.name)
    }

    fn sem_term(&self, r: &V2Refinement, key: &str) -> String {
        if r.sem_params.iter().any(|p| p == key) {
            key.to_owned()
        } else {
            self.sem_ref(key)
        }
    }

    /// Codes of the `undef` labels of refinement `r`: its own interning, or else well-known
    /// `undef` as `0` and every other `allow_undef` label from [`FIRST_DYNAMIC_UNDEF`] in sorted
    /// order.
    ///
    /// # Errors
    /// Returns an error when an `allow_undef` label has no code or the codes run out.
    pub fn undef_codes(r: &V2Refinement) -> Result<BTreeMap<String, u16>, LangError> {
        if r.undef_codes.is_empty() {
            return sem::intern_undef(r.allow_undef.iter().map(String::as_str));
        }
        if let Some(l) = r.allow_undef.iter().find(|l| !r.undef_codes.contains_key(*l)) {
            return Err(error(format!(
                "refinement `{}` allows undef label `{l}` without a code",
                r.name
            )));
        }
        if let Some((l, _)) = r
            .undef_codes
            .iter()
            .find(|(_, c)| **c == sem::UNINTERNED_CODE)
        {
            return Err(error(format!(
                "refinement `{}` gives undef label `{l}` the reserved uninterned code",
                r.name
            )));
        }
        Ok(r.undef_codes.clone())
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
        let labels = Self::undef_codes(r)?;
        let mut spec = self.sem_term(r, &r.spec_machine);
        if !r.allow_undef.is_empty() {
            let mut codes: Vec<u16> = r.allow_undef.iter().map(|l| labels[l]).collect();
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
        let mut binders = r.binders.clone();
        binders.extend(self.premise_binders(r)?);
        let prefix = if binders.is_empty() {
            String::new()
        } else {
            format!("{} ", binders.join(" "))
        };
        Ok(format!(
            "{prefix}: KayoPrelude.Refines {} {spec}",
            self.sem_term(r, &r.impl_machine)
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
                .filter(|r| !r.sem_params.contains(&r.impl_machine))
                .map(|r| self.sem_ref(&r.impl_machine))
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect(),
            spec_roots: self
                .refinements
                .iter()
                .filter(|r| !r.sem_params.contains(&r.spec_machine))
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
            observations: self
                .refinements
                .iter()
                .filter_map(|r| Some((full(&lean_ident(&r.name)), r.observations.clone()?)))
                .collect(),
            undef_labels: self
                .refinements
                .iter()
                .map(|r| Ok((full(&lean_ident(&r.name)), Self::undef_codes(r)?)))
                .collect::<Result<_, LangError>>()?,
        })
    }

    /// Bind (or override a derived) Lean `Sem` with key `machine`; `source` defines
    /// `<machine>.sem` inside the package namespace.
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

/// Lean roots that a package may not use: they collide with Lean, Lake, the standard library,
/// the Kayo prelude, the `Main` module of the search path, or a root namespace (with or without
/// a bare root constant, such as `Break` or `Pi`) of a constant of the pinned Lean core library,
/// `KayoPrelude` or `KayoPlausible`. A package root is normalized to
/// [`super::stmt_digest::PACKAGE_ROOT_PLACEHOLDER`] in claim digests, so a root that names a
/// core namespace would rewrite core constants such as `Nat.succ` and mint a fresh claim digest
/// for an unchanged claim. The live test `v2_reserved_lean_roots_cover_every_trusted_root` keeps
/// this list in sync with the pinned toolchain.
pub const RESERVED_LEAN_ROOTS: &[&str] = &[
    "Main", "Init", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible", "Kayo",
    "KayoPrelude", "KayoLRAT", "Result", "Xor",
    "Acc", "Add", "Alternative", "And", "AndOp", "AndThen", "Append", "Applicative", "Array", "BEq",
    "BaseIO", "Bind", "BitVec", "Bool", "Break", "BreakT", "ByteArray", "ByteSlice", "Char", "Classical", "Coe",
    "CoeDep", "CoeFun", "CoeHTC", "CoeHTCT", "CoeHead", "CoeOTC", "CoeOut", "CoeSort", "CoeT",
    "CoeTC", "CoeTail", "Complement", "Continue", "ContinueT", "Decidable", "DecidableEq",
    "DecidableLE", "DecidableLT", "DecidablePred", "DecidableRel", "DerivingHelpers", "Div",
    "DoResultBC", "DoResultPR", "DoResultPRBC", "DoResultSBC", "Dvd", "Dyadic", "Dynamic",
    "DynamicPointed", "EIO", "EST", "EStateM", "EarlyReturn", "EarlyReturnT", "Empty",
    "EmptyCollection", "Eq", "EquivBEq", "Equivalence", "Erased", "Except", "ExceptCpsT", "ExceptT",
    "Exists", "False", "Fin", "Float", "Float32", "FloatArray", "ForIn", "ForInStep", "ForM",
    "Function", "Functor", "GE", "GT", "GetElem", "HAdd", "HAnd", "HAndThen", "HAppend", "HDiv",
    "HEq", "HMod", "HMul", "HOr", "HOrElse", "HPow", "HSMul", "HShiftLeft", "HShiftRight", "HSub",
    "HXor", "HasEquiv", "HasModel", "HasSSubset", "HasSubset", "Hashable", "HomogeneousPow", "IO",
    "ISize", "Id", "Iff", "Inhabited", "Insert", "Int", "Int16", "Int32", "Int64", "Int8",
    "IntCast", "Inter", "Inv", "InvImage", "KayoPlausible", "KayoSpec", "LE", "LT",
    "LawfulApplicative", "LawfulBEq", "LawfulFunctor", "LawfulGetElem", "LawfulHashable",
    "LawfulMonad", "LawfulMonadAttach", "LawfulMonadLift", "LawfulMonadLiftT", "LawfulSingleton",
    "Lean", "List", "ListSlice", "MProd", "Max", "Membership", "Min", "Mod", "Monad", "MonadAttach",
    "MonadControl", "MonadControlT", "MonadEval", "MonadEvalT", "MonadExcept", "MonadExceptOf",
    "MonadFinally", "MonadFunctor", "MonadFunctorT", "MonadLift", "MonadLiftT", "MonadReader",
    "MonadReaderOf", "MonadShareCommon", "MonadState", "MonadStateOf", "MonadWithReader",
    "MonadWithReaderOf", "Mul", "Nat", "NatCast", "NatPow", "Ne", "NeZero", "Neg", "NoRepetition", "NonScalar",
    "Nonempty", "NonemptyType", "Not", "OfNat", "OfScientific", "One", "Option", "OptionT", "Or",
    "OrElse", "OrOp", "Ord", "Ordering", "PEmpty", "PLift", "PNonScalar", "PProd", "PSigma", "PSum",
    "PULift", "PUnit", "PartialEquivBEq", "Pi", "Pow", "Prod", "Pure", "Quot", "Quotient",
    "RandomGen", "Rat", "ReaderM", "ReaderT", "ReflBEq", "Relation", "Repr", "ReprAtom",
    "ReprTuple", "Runtime", "SDiff", "SMul", "SSuperset", "ST", "STWorld", "Sep", "Seq", "SeqLeft",
    "SeqRight", "Setoid", "ShareCommon", "ShareCommonM", "ShareCommonT", "ShiftLeft", "ShiftRight",
    "Sigma", "Singleton", "SizeOf", "Squash", "StateCpsT", "StateM", "StateT", "Std", "StdGen",
    "Stream", "String", "Sub", "Subarray", "SubarrayIterator", "Subrelation", "Subsingleton",
    "Substring", "Subtype", "Sum", "Superset", "System", "Task", "Thunk", "ToBool", "ToStream",
    "ToString", "Trans", "True", "TypeName", "TypeNameData", "UInt16", "UInt32", "UInt64", "UInt8",
    "ULift", "USize", "Union", "Unit", "Vector", "WeaklyLawfulMonadAttach", "WellFounded",
    "WellFoundedRelation", "XorOp", "Zero",
];

/// Checks that `name` is a valid, unreserved Lean package root: an ASCII CamelCase identifier
/// that is not one of [`RESERVED_LEAN_ROOTS`].
///
/// # Errors
/// Returns a description of the violation.
pub fn check_lean_root(name: &str) -> Result<(), String> {
    if name.is_empty()
        || !name.starts_with(|c: char| c.is_ascii_uppercase())
        || !name.chars().all(|c| c.is_ascii_alphanumeric())
    {
        return Err(format!(
            "Lean package name `{name}` must be an ASCII CamelCase identifier"
        ));
    }
    if RESERVED_LEAN_ROOTS.contains(&name) {
        return Err(format!(
            "Lean package name `{name}` is reserved: it collides with a Lean, standard library or Kayo root namespace"
        ));
    }
    Ok(())
}

/// CamelCase Lean package (or module component) name of `name`: its ASCII alphanumeric parts
/// with their first letter upper-cased, prefixed with `Kayo` while empty, digit-led, or one of
/// [`RESERVED_LEAN_ROOTS`].
#[must_use]
pub fn lean_package_name(name: &str) -> String {
    let mut out = String::new();
    for part in name
        .split(|c: char| !c.is_ascii_alphanumeric())
        .filter(|p| !p.is_empty())
    {
        let mut chars = part.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            out.extend(chars);
        }
    }
    while out.chars().next().is_none_or(|c| c.is_ascii_digit())
        || RESERVED_LEAN_ROOTS.contains(&out.as_str())
    {
        out.insert_str(0, "Kayo");
    }
    out
}

/// Namespace whose scoped simp and grind attributes a `law_group` activates.
#[must_use]
pub fn law_group_namespace(pkg: &str, group: &str) -> String {
    format!("{pkg}.Laws.{}", lean_ident(group))
}

/// Tactic proof of one index equation of a `T.cast`, `T.castList` or type-level `cast`.
pub const INDEX_CAST_PROOF: &str = "(by first | (simp +arith; done) | omega)";

/// `term` viewed at type `target` through `caster`, which takes one equation per pair of
/// `indices` (the rendered index of `term` and the rendered index of `target`).
///
/// Indices that render identically need no cast. Otherwise the cast is ascribed with `target`,
/// because an index left as a metavariable cannot be solved from the equation proof. A `caster`
/// that starts with `.` is applied to `term` as a method (`x.cast`).
#[must_use]
pub fn index_cast(
    caster: &str,
    term: &str,
    indices: &[(String, String)],
    target: &str,
    proof: &str,
) -> String {
    if indices.iter().all(|(from, to)| from.trim() == to.trim()) {
        return term.to_owned();
    }
    let proofs = format!(" {proof}").repeat(indices.len());
    if caster.starts_with('.') {
        let atom = term
            .chars()
            .all(|c| c.is_alphanumeric() || matches!(c, '_' | '\'' | '«' | '»'));
        let receiver = if atom || wrapped_in_parens(term) {
            term.to_owned()
        } else {
            format!("({term})")
        };
        format!("({receiver}{caster}{proofs} : {target})")
    } else {
        format!("({caster}{proofs} ({term}) : {target})")
    }
}

/// Whether `text` is one parenthesized group.
fn wrapped_in_parens(text: &str) -> bool {
    if !text.starts_with('(') || !text.ends_with(')') {
        return false;
    }
    let mut depth = 0_usize;
    for (i, c) in text.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 && i + 1 != text.len() {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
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
    Ok(index_cast(
        "BitVec.cast",
        term,
        &[(from_lean.to_owned(), to_lean.clone())],
        &format!("BitVec {to_lean}"),
        "(by omega)",
    ))
}

fn tokens(src: &str) -> impl Iterator<Item = &str> {
    src.split(|c: char| {
        !(c.is_alphanumeric() || matches!(c, '_' | '.' | '\'' | '#' | '!' | '?'))
    })
    .filter(|t| !t.is_empty())
}

/// Whether `attr` (the text inside `@[…]` or `attribute […]`) registers a global `simp`,
/// `grind` or `ext` attribute.
fn global_simp(attr: &str) -> bool {
    split_top_level(attr).into_iter().any(|item| {
        let words: Vec<&str> = item.split_whitespace().collect();
        let pos = words
            .iter()
            .position(|w| {
                w.starts_with("simp") || w.starts_with("grind") || *w == "ext" || w.starts_with("ext(")
            });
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

/// Items of `text` separated by commas outside brackets and parentheses.
fn split_top_level(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0_usize;
    let mut start = 0;
    for (i, c) in text.char_indices() {
        match c {
            '[' | '(' | '{' | '⟨' => depth += 1,
            ']' | ')' | '}' | '⟩' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(&text[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(&text[start..]);
    out
}

/// Text inside the bracket opened just before `text`, and the remainder after its `]`.
fn bracket_body(text: &str) -> (&str, &str) {
    let mut depth = 1_usize;
    for (i, c) in text.char_indices() {
        match c {
            '[' => depth += 1,
            ']' => {
                depth -= 1;
                if depth == 0 {
                    return (&text[..i], &text[i + 1..]);
                }
            }
            _ => {}
        }
    }
    (text, "")
}

/// Bodies of every `@[…]` attribute block and every `attribute […]` command of `code`, with
/// the code that follows each.
fn attribute_blocks(code: &str) -> Vec<(bool, &str, &str)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < code.len() {
        let rest = &code[i..];
        let Some(c) = rest.chars().next() else {
            break;
        };
        if let Some(after) = rest.strip_prefix("@[") {
            let (body, tail) = bracket_body(after);
            out.push((true, body, tail));
            i += 2;
            continue;
        }
        let starts_word = i == 0
            || !code[..i]
                .chars()
                .next_back()
                .is_some_and(|p| p.is_alphanumeric() || matches!(p, '_' | '.' | '\''));
        if starts_word && let Some(after) = rest.strip_prefix("attribute") {
            let spaced = after.trim_start();
            if !after.starts_with(|c: char| c.is_alphanumeric() || matches!(c, '_' | '\''))
                && let Some(inner) = spaced.strip_prefix('[')
            {
                let (body, tail) = bracket_body(inner);
                out.push((false, body, tail));
            }
        }
        i += c.len_utf8();
    }
    out
}

/// One `import` of a Lean module header.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeaderImport {
    /// Imported module.
    pub module: String,
    /// Whether the import is `import all`.
    pub all: bool,
}

/// Imports of the module header of `src`, with any `public`/`private`/`meta` modifiers and
/// any number of `import`s per line. Lean's `import` takes exactly one module, so the header
/// ends at the first token that is neither a modifier nor the module of an `import`.
#[must_use]
pub fn header_imports(src: &str) -> Vec<HeaderImport> {
    let code = super::audit::lean_code(src, false);
    let mut out = Vec::new();
    let mut in_import = false;
    let mut all = false;
    for tok in code.split_whitespace() {
        match tok {
            "module" | "prelude" if !in_import && out.is_empty() => {}
            "public" | "private" | "meta" => in_import = false,
            "import" => {
                in_import = true;
                all = false;
            }
            "all" if in_import => all = true,
            module
                if in_import
                    && module.chars().all(|c| {
                        c.is_alphanumeric() || matches!(c, '_' | '.' | '\'' | '!' | '?')
                    }) =>
            {
                out.push(HeaderImport {
                    module: module.to_owned(),
                    all,
                });
                in_import = false;
            }
            _ => break,
        }
    }
    out
}

/// Policy violations of one v2 Lean source: global `@[simp]`/`@[grind]`/`@[ext]` (also through
/// `attribute [simp]` in any spacing), banned tokens (also inside possible string
/// interpolations), declarations into reserved `Init`/`Std`/`Lean` namespaces, and `@[expose]`
/// on a `structure`, `inductive` or `class`.
#[must_use]
pub fn lint_v2_source(path: &str, src: &str) -> Vec<String> {
    lint_with(path, src, &[])
}

/// [`lint_v2_source`] plus the allow-list policy of prover-owned modules: every line that is not
/// indented starts with a command of [`PROVER_COMMANDS`] (after attributes and
/// [`PROVER_MODIFIERS`]); no `#`-command and no token of [`PROVER_BANNED_TOKENS`] occurs anywhere;
/// every attribute is one of [`PROVER_ATTRIBUTES`] (`simp`, `grind`, `ext` and erasures only
/// `scoped` or `local`); and every `set_option` sets one of [`PROVER_OPTIONS`].
#[must_use]
pub fn lint_v2_prover_source(path: &str, src: &str) -> Vec<String> {
    let mut out = lint_with(path, src, &PROVER_BANNED_TOKENS);
    let code = super::audit::lean_code(src, false);
    let scanned = super::audit::lean_code(src, true);
    for tok in tokens(&scanned) {
        if tok.starts_with('#') && tok[1..].starts_with(|c: char| c.is_alphabetic() || c == '_') {
            out.push(format!("{path}: banned `{tok}`"));
        }
    }
    out.extend(prover_command_violations(path, src, &code));
    for (_, attr, _) in attribute_blocks(&code) {
        for item in split_top_level(attr) {
            if let Some(why) = prover_attribute_violation(item) {
                let shown = item.split_whitespace().collect::<Vec<_>>().join(" ");
                out.push(format!("{path}: attribute `{shown}` {why}"));
            }
        }
    }
    let toks: Vec<&str> = tokens(&code).collect();
    for pair in toks.windows(2) {
        if pair[0] == "set_option" && !prover_option_allowed(pair[1]) {
            out.push(format!("{path}: `set_option {}` is not allowed", pair[1]));
        }
    }
    if toks.last() == Some(&"set_option") {
        out.push(format!("{path}: dangling `set_option`"));
    }
    out.sort();
    out.dedup();
    out
}

fn ident_prefix(text: &str) -> &str {
    let end = text
        .find(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '.' | '\'' | '!' | '?')))
        .unwrap_or(text.len());
    &text[..end]
}

/// Lines of `src` that are not indented and whose code (`code`, the same lines with comments and
/// literals blanked) does not start with an allowed command. A line that starts with a comment
/// is not indented.
fn prover_command_violations(path: &str, src: &str, code: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut offset = 0;
    for (line, src_line) in code.split_inclusive('\n').zip(src.split_inclusive('\n')) {
        let start = offset;
        offset += line.len();
        if line.trim().is_empty() || src_line.starts_with(char::is_whitespace) {
            continue;
        }
        let mut rest = &code[start..];
        loop {
            rest = rest.trim_start();
            if let Some(after) = rest.strip_prefix("@[") {
                rest = bracket_body(after).1;
                continue;
            }
            let word = ident_prefix(rest);
            if PROVER_MODIFIERS.contains(&word) {
                rest = &rest[word.len()..];
                continue;
            }
            break;
        }
        let word = ident_prefix(rest);
        if !PROVER_COMMANDS.contains(&word) {
            let shown: String = line.trim_end().chars().take(60).collect();
            out.push(format!(
                "{path}: top-level `{shown}` does not start with an allowed command (indent continuation lines)"
            ));
        }
    }
    out
}

/// Why the attribute `item` (one comma-separated entry of `@[…]` or `attribute […]`) is not
/// allowed in a prover-owned module.
fn prover_attribute_violation(item: &str) -> Option<&'static str> {
    let mut words = item.split_whitespace().peekable();
    let mut restricted = false;
    while let Some(w) = words.peek() {
        if matches!(*w, "scoped" | "local") {
            restricted = true;
            words.next();
        } else {
            break;
        }
    }
    let Some(first) = words.next() else {
        return Some("is empty");
    };
    let (erase, name) = match first.strip_prefix('-') {
        Some(name) => (true, ident_prefix(name)),
        None => (false, ident_prefix(first)),
    };
    if !PROVER_ATTRIBUTES.contains(&name) {
        return Some("is not allowed in prover files");
    }
    if (erase || matches!(name, "simp" | "grind" | "ext")) && !restricted {
        return Some("must be `scoped` or `local` in prover files");
    }
    None
}

fn prover_option_allowed(option: &str) -> bool {
    PROVER_OPTIONS.iter().any(|allowed| {
        allowed
            .strip_suffix('.')
            .map_or(option == *allowed, |ns| {
                option
                    .strip_prefix(ns)
                    .is_some_and(|rest| rest.starts_with('.') && rest.len() > 1)
            })
    })
}

fn lint_with(path: &str, src: &str, extra: &[&str]) -> Vec<String> {
    let code = super::audit::lean_code(src, false);
    let scanned = super::audit::lean_code(src, true);
    let mut out = Vec::new();
    for tok in tokens(&scanned) {
        let leaf = tok.rsplit('.').next().unwrap_or(tok);
        if let Some(b) = BANNED_TOKENS
            .iter()
            .chain(extra)
            .find(|b| tok == **b || leaf == **b)
        {
            out.push(format!("{path}: banned `{b}`"));
        }
    }
    for (inline, attr, tail) in attribute_blocks(&code) {
        let shown = attr.split_whitespace().collect::<Vec<_>>().join(" ");
        if global_simp(attr) {
            out.push(if inline {
                format!("{path}: global `@[{shown}]` (law_group attributes must be scoped)")
            } else {
                format!("{path}: global `attribute [{shown}]`")
            });
        }
        if inline && split_top_level(attr).iter().any(|a| a.trim() == "expose") {
            let next = tail
                .split_whitespace()
                .find(|w| !matches!(*w, "public" | "private" | "protected" | "noncomputable"));
            if matches!(next, Some("structure" | "inductive" | "class")) {
                out.push(format!(
                    "{path}: `@[expose]` on a {} (auto-exposed in Lean 4.37)",
                    next.unwrap_or_default()
                ));
            }
        }
    }
    if super::audit::declares_reserved_namespace(src) {
        out.push(format!(
            "{path}: declares into a reserved stdlib namespace (`Init`, `Std`, or `Lean`)"
        ));
    }
    out.sort();
    out.dedup();
    out
}

/// Names of `proof_only` relations that occur in `src` (outside comments).
#[must_use]
pub fn proof_only_mentions(src: &str, pkg: &str, proof_only: &[String]) -> Vec<String> {
    let code = super::audit::lean_code(src, true);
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

// Generated Sem values use only these qualified names. A custom declaration or
// bind_sem override can refer to the rest of the proof library.
fn needs_v2_extensions(pkg: &V2Package, side: SemSide) -> bool {
    let decls = match side {
        SemSide::Spec => pkg.spec.iter().chain(&[]),
        SemSide::Subject => pkg.impl_reviewed.iter().chain(&pkg.impl_subject),
    };
    let laws = pkg
        .laws
        .iter()
        .chain(pkg.law_groups.iter().flat_map(|g| &g.laws));
    decls
        .map(|d| d.source.as_str())
        .chain(
            pkg.sems
                .iter()
                .filter(|s| s.side == side)
                .map(|s| s.source.as_str()),
        )
        .chain(laws.filter(|l| l.side == side).map(|l| l.source.as_str()))
        .any(|src| {
            src.contains("KayoPrelude")
                && tokens(src).any(|word| {
                    let word = word.strip_prefix("_root_.").unwrap_or(word);
                    word == "KayoPrelude"
                        || word.strip_prefix("KayoPrelude.").is_some_and(|name| {
                            !matches!(name, "Iface" | "Iface.empty" | "Sem" | "Out" | "Refines")
                        })
                })
                || src.contains("KayoLRAT")
        })
}

fn spec_source(pkg: &V2Package) -> String {
    let prelude = if needs_v2_extensions(pkg, SemSide::Spec) {
        "V2"
    } else {
        "V2Core"
    };
    let mut imports = vec![format!("public import KayoPrelude.{prelude}")];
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
    for r in &pkg.refinements {
        let labels = V2Package::undef_codes(r).unwrap_or_default();
        if labels.is_empty() {
            continue;
        }
        let rows = labels
            .iter()
            .map(|(l, c)| format!("({}, {c})", super::expr::lean_str_lit(l)))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(
            body,
            "def {}.undefLabels : List (String × UInt16) := [{rows}]",
            lean_ident(&r.name)
        );
    }
    section(&mut out, true, &pkg.name, &body, &opens(pkg));
    law_sections(&mut out, pkg, SemSide::Spec);
    out
}

/// The premise, law and `law_group` statements of `side`, each in its exposed namespace.
fn law_sections(out: &mut String, pkg: &V2Package, side: SemSide) {
    let opens = opens(pkg);
    let mut emit = |ns: &str, laws: &[V2Law], keep: fn(&V2Law) -> bool| {
        let kept = laws.iter().filter(|l| l.side == side && keep(l));
        section(out, true, ns, &source_lines(kept.map(|l| l.source.as_str())), &opens);
    };
    emit(&format!("{}.Premises", pkg.name), &pkg.laws, |l| l.is_premise);
    emit(&format!("{}.Laws", pkg.name), &pkg.laws, |l| !l.is_premise);
    for g in &pkg.law_groups {
        emit(&law_group_namespace(&pkg.name, &g.name), &g.laws, |_| true);
    }
}

fn source_lines<'a>(sources: impl IntoIterator<Item = &'a str>) -> String {
    sources.into_iter().fold(String::new(), |mut out, src| {
        let _ = writeln!(out, "{}", src.trim_end());
        out
    })
}

fn impl_source(pkg: &V2Package) -> String {
    let mut imports = vec![format!("public import {}.Spec", pkg.name)];
    if needs_v2_extensions(pkg, SemSide::Subject) {
        imports.push("public import KayoPrelude.V2".to_owned());
    }
    let mut out = header(&imports);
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
    law_sections(&mut out, pkg, SemSide::Subject);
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
        "{IMPORTS_BEGIN}\npublic import KayoPrelude.V2\npublic import {0}.Spec\npublic import {0}.Impl\nimport all {0}.Impl\n",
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

fn lean_list<T>(items: impl IntoIterator<Item = T>, term: impl Fn(T) -> String) -> String {
    let items: Vec<_> = items.into_iter().map(term).collect();
    format!("[{}]", items.join(", "))
}

/// `KayoPlausible.GuardDict` value of `d`.
///
/// `int` holds every signed constant and `nat` every non-negative one,
/// because `KayoPlausible` draws integer types without their own field from these two.
fn guard_dict_term(d: &GuardDict) -> String {
    const UNSIGNED: [(&str, IntWidth); 4] = [
        ("u8", IntWidth::U8),
        ("u16", IntWidth::U16),
        ("u32", IntWidth::U32),
        ("u64", IntWidth::U64),
    ];
    let signed: BTreeSet<_> = [IntWidth::I64, IntWidth::Int]
        .into_iter()
        .flat_map(|w| d.ints(w))
        .collect();
    let nat: BTreeSet<_> = UNSIGNED
        .into_iter()
        .map(|(_, w)| w)
        .chain([IntWidth::U256])
        .flat_map(|w| d.ints(w))
        .chain(signed.iter().filter(|n| !n.negative()).cloned())
        .collect();
    let int = |n: &kayo_native_rt::KayoInt| {
        if n.negative() {
            format!("({n})")
        } else {
            n.to_string()
        }
    };
    let mut fields: Vec<_> = UNSIGNED
        .into_iter()
        .map(|(field, w)| (field, lean_list(&d.ints(w), int)))
        .collect();
    fields.extend([
        ("int", lean_list(&signed, int)),
        ("nat", lean_list(&nat, int)),
        ("string", lean_list(&d.string, |s| super::expr::lean_str_lit(s))),
        ("char", lean_list(&d.char, |c| format!("Char.ofNat {}", u32::from(*c)))),
    ]);
    fields.iter().fold(String::new(), |mut out, (field, items)| {
        let _ = writeln!(out, "  {field} := {items}");
        out
    })
}

impl V2Plausible {
    fn instance(&self, ns: &str) -> Option<String> {
        let (name, arbitrary) = match self {
            Self::Enum { name, ctors } => {
                let (first, rest) = ctors.split_first()?;
                let ctor = |c: &String| format!("pure {ns}.{name}.{}", lean_ident(c));
                let rest = lean_list(rest, ctor);
                (name, format!("KayoPlausible.Gen.oneOf ({}) {rest}", ctor(first)))
            }
            Self::Struct { name, fields } => {
                let fields: Vec<_> = fields.iter().map(|f| lean_ident(f)).collect();
                let binds = fields.iter().fold(String::new(), |mut out, f| {
                    let _ = writeln!(out, "    let {f} ← KayoPlausible.arbitrary");
                    out
                });
                (name, format!("do\n{binds}    pure {{ {} }}", fields.join(", ")))
            }
        };
        Some(format!(
            "instance : KayoPlausible.Arbitrary {ns}.{name} where\n  arbitrary := {arbitrary}\n"
        ))
    }
}

fn gen_source(pkg: &V2Package) -> String {
    let name = &pkg.name;
    let mut out = header(&[
        format!("public import {name}.Spec"),
        format!("public import {name}.Impl"),
        format!("import all {name}.Impl"),
        "public import KayoPlausible".to_owned(),
    ]);
    let mut body = format!(
        "def guardDict : KayoPlausible.GuardDict where\n{}\ndef genConfig (size : Nat) : KayoPlausible.GenConfig := {{ size := size, guards := guardDict }}\n",
        guard_dict_term(&pkg.guard_dict)
    );
    body.extend(pkg.plausible.iter().filter_map(|p| p.instance(name)));
    section(&mut out, true, &format!("{name}.Gen"), &body, &opens(pkg));
    out
}

fn lakefile(pkg: &V2Package, opts: &V2Options) -> Result<String, LangError> {
    v2_lakefile(&pkg.name, &opts.prelude_dir, opts.plausible_dir.as_deref(), true)
}

/// Lake package name of the v2 package `pkg`.
pub(crate) fn v2_lake_package(pkg: &str) -> String {
    format!("kayo-v2-{}", pkg.to_ascii_lowercase())
}

fn canonical_utf8(p: &Path) -> Result<String, LangError> {
    let abs = p.canonicalize().map_err(|e| backend_error(&e))?;
    abs.to_str()
        .map(ToOwned::to_owned)
        .ok_or_else(|| error("non-UTF8 package path"))
}

/// `lakefile.lean` of the v2 package `pkg` requiring the prelude in `prelude` and, when given,
/// `KayoPlausible` in `plausible` (whose `Pkg.Gen` root is listed when `with_gen`). The
/// verification harness writes this file itself and never reads one from the package.
///
/// # Errors
/// Returns an error for missing or non-UTF8 dependency paths.
pub(crate) fn v2_lakefile(
    pkg: &str,
    prelude: &Path,
    plausible: Option<&Path>,
    with_gen: bool,
) -> Result<String, LangError> {
    let path = |p: &Path| canonical_utf8(p).map(|s| super::expr::lean_str_lit(&s));
    let mut out = format!(
        "import Lake\nopen Lake DSL\n\npackage «{}» where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n\nrequire «kayo-prelude» from {}\n",
        v2_lake_package(pkg),
        path(prelude)?
    );
    let mut roots = vec!["Spec", "Impl", "Challenge", "Proofs"];
    if let Some(dir) = plausible {
        let _ = writeln!(out, "require «kayo-plausible» from {}", path(dir)?);
        if with_gen {
            roots.push("Gen");
        }
    }
    let roots: Vec<String> = roots.iter().map(|r| format!("`{pkg}.{r}")).collect();
    let globs = roots
        .iter()
        .map(|r| format!(".one {r}"))
        .chain(std::iter::once(format!(".andSubmodules `{pkg}.Sidecar")))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = write!(
        out,
        "\n@[default_target] lean_lib {pkg} where\n  roots := #[{}]\n  globs := #[{globs}]\n",
        roots.join(", ")
    );
    Ok(out)
}

/// `lake-manifest.json` that resolves the requirements of [`v2_lakefile`] to exactly `prelude`
/// and `plausible`, in the layout Lake records for path dependencies.
///
/// # Errors
/// Returns an error for missing or non-UTF8 dependency paths.
pub(crate) fn v2_lake_manifest(
    pkg: &str,
    prelude: &Path,
    plausible: Option<&Path>,
) -> Result<String, LangError> {
    prelude_manifest(&v2_lake_package(pkg), prelude, plausible)
}

/// Manifest for a generated Lake package with local prelude dependencies.
pub(super) fn prelude_manifest(
    name: &str,
    prelude: &Path,
    plausible: Option<&Path>,
) -> Result<String, LangError> {
    let entry = |name: &str, dir: &Path| -> Result<serde_json::Value, LangError> {
        Ok(serde_json::json!({
            "type": "path",
            "scope": "",
            "name": format!("«{name}»"),
            "manifestFile": "lake-manifest.json",
            "inherited": false,
            "dir": canonical_utf8(dir)?,
            "copy": false,
            "configFile": "lakefile.toml",
        }))
    };
    let mut packages = Vec::new();
    if let Some(dir) = plausible {
        packages.push(entry("kayo-plausible", dir)?);
    }
    packages.push(entry("kayo-prelude", prelude)?);
    let manifest = serde_json::json!({
        "version": "1.3.0",
        "packagesDir": ".lake/packages",
        "packages": packages,
        "name": format!("«{name}»"),
        "lakeDir": ".lake",
        "fixedToolchain": false,
    });
    serde_json::to_string_pretty(&manifest)
        .map(|s| s + "\n")
        .map_err(|e| backend_error(&e))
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
    check_lean_root(&pkg.name).map_err(|e| error(format!("invalid v2 package name: {e}")))?;
    let mut seen = BTreeSet::new();
    for (name, _) in pkg.challenge_theorems()? {
        if !seen.insert(name.clone()) {
            return Err(error(format!(
                "two frozen goals of package `{}` are both named `{name}`; rename a refinement, law or law_group",
                pkg.name
            )));
        }
    }
    for r in &pkg.refinements {
        V2Package::undef_codes(r)?;
        for m in [&r.impl_machine, &r.spec_machine] {
            if r.sem_params.contains(m) {
                continue;
            }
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

type IfaceRow = (String, Vec<(String, String)>, String);

fn iface_decl(name: &str, generics: &[CoreGenericParam], rows: &[IfaceRow]) -> String {
    let mut params = String::new();
    let mut args = String::new();
    for g in generics {
        let _ = match g {
            CoreGenericParam::ConstNat { name, .. } => write!(params, " ({} : Nat)", lean_ident(name)),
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

fn v2_law(
    core: &CoreProgram,
    types: &TypeCtx,
    subject_laws: &BTreeSet<&str>,
    law: &LawDecl,
) -> Result<V2Law, LangError> {
    let mut source = String::new();
    emit_lean_law(&mut source, core, types, law)?;
    Ok(V2Law {
        name: law.name.clone(),
        source,
        is_premise: law.is_premise,
        side: if subject_laws.contains(law.name.as_str()) {
            SemSide::Subject
        } else {
            SemSide::Spec
        },
    })
}

fn all_laws(core: &CoreProgram) -> impl Iterator<Item = &LawDecl> {
    core.laws.iter().chain(core.law_groups.iter().flat_map(|g| &g.laws))
}

const fn law_body(law: &LawDecl) -> &Expr {
    match &law.body {
        LawBody::Expr(body)
        | LawBody::ForallVal { body, .. }
        | LawBody::Steps { body, .. }
        | LawBody::Runs { body, .. } => body,
    }
}

/// The laws whose statement names a non-transparent function, directly or through another law.
fn laws_over_subjects(core: &CoreProgram) -> BTreeSet<&str> {
    let hidden: BTreeSet<&str> = core
        .fns
        .iter()
        .filter(|f| !super::is_synthesized_tool_fn(f) && !f.is_transparent)
        .map(|f| f.name.as_str())
        .collect();
    let calls: Vec<(&str, BTreeSet<String>)> = all_laws(core)
        .map(|law| {
            let mut calls = BTreeSet::new();
            collect_expr_callees(law_body(law), &mut calls);
            (law.name.as_str(), calls)
        })
        .collect();
    let mut out: BTreeSet<&str> = BTreeSet::new();
    loop {
        let before = out.len();
        for (name, calls) in &calls {
            if calls.iter().any(|c| hidden.contains(c.as_str()) || out.contains(c.as_str())) {
                out.insert(name);
            }
        }
        if out.len() == before {
            return out;
        }
    }
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
enum SourceObligation {
    Refinement(String),
    Law {
        group: Option<String>,
        name: String,
        premise: bool,
    },
}

impl SourceObligation {
    fn inventory(core: &CoreProgram) -> Vec<Self> {
        let mut expected: Vec<_> = core
            .refinements
            .iter()
            .map(|r| Self::Refinement(r.name.clone()))
            .collect();
        let law = |group: Option<&String>, l: &LawDecl| Self::Law {
            group: group.cloned(),
            name: l.name.clone(),
            premise: l.is_premise,
        };
        expected.extend(core.laws.iter().map(|l| law(None, l)));
        for group in &core.law_groups {
            expected.extend(group.laws.iter().map(|l| law(Some(&group.name), l)));
        }
        expected
    }

    fn verify(mut expected: Vec<Self>, pkg: &V2Package) -> Result<(), LangError> {
        let mut actual: Vec<_> = pkg
            .refinements
            .iter()
            .map(|r| Self::Refinement(r.name.clone()))
            .collect();
        let law = |group: Option<&String>, l: &V2Law| Self::Law {
            group: group.cloned(),
            name: l.name.clone(),
            premise: l.is_premise,
        };
        actual.extend(pkg.laws.iter().map(|l| law(None, l)));
        for group in &pkg.law_groups {
            actual.extend(group.laws.iter().map(|l| law(Some(&group.name), l)));
        }
        expected.sort();
        actual.sort();
        if actual != expected || actual.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(error(format!(
                "V2 obligation mismatch: expected {expected:?}, lowered {actual:?}"
            )));
        }
        let mut targets = BTreeSet::new();
        for obligation in expected {
            let target = match obligation {
                Self::Refinement(name) => lean_ident(&name),
                Self::Law { premise: true, .. } => continue,
                Self::Law {
                    group: Some(g),
                    name,
                    ..
                } => format!("law_{}_{}", lean_ident(&g), lean_ident(&name)),
                Self::Law {
                    group: None, name, ..
                } => format!("law_{}", lean_ident(&name)),
            };
            if !targets.insert(target.clone()) {
                return Err(error(format!("duplicate V2 source target `{target}`")));
            }
        }
        for (target, _) in pkg.challenge_theorems()? {
            if !targets.remove(&target) {
                return Err(error(format!("unexpected V2 challenge `{target}`")));
            }
        }
        if !targets.is_empty() {
            return Err(error(format!("missing V2 challenges {targets:?}")));
        }
        Ok(())
    }
}

impl V2Package {
    /// Lower `core` into package `name`.
    ///
    /// Generic machines are monomorphized first. Types, constants, effect hooks,
    /// `pub transparent fn`s, the law statements over them and every refinement interface go to
    /// `Spec`; every other function is a hidden Subject in `Impl`, followed by the law statements
    /// that name one. A structurally recursive component is one `mutual` block. Bodies reuse the
    /// v1 Lean expression lowering (`open KayoSpec`). Each machine a refinement relates gets a derived `Sem` (see
    /// [`sem`]): exposed in `Spec` when it is a specification side anywhere, hidden in `Impl`
    /// otherwise. [`Self::bind_sem`] overrides a derived `Sem`.
    ///
    /// # Errors
    /// Returns the [`LeanUnsupported`] construct that [`LeanProfile::Refine`] does not lower, and
    /// an error for a transparent declaration that names a hidden one or an invalid refinement.
    #[expect(
        clippy::too_many_lines,
        reason = "v2 Lean package assembly walks Spec/Impl/Refinement layers in one pass"
    )]
    pub fn from_core(core: &CoreProgram, name: &str) -> Result<Self, LangError> {
        let expected = SourceObligation::inventory(core);
        let core = &*LeanClosingPolicy::ClosedUses.close(core)?;
        let LeanSupport { planned, .. } = *check_lean_support(core, LeanProfile::Refine)
            .map_err(LeanUnsupported::into_error)?;
        let mut project = Project::default();
        emit_data_decls_topo(&mut project, core);
        project.flush_shared_types();
        emit_lean_hooks(&mut project.shared, core);
        let deferred_consts = deferred_lean_consts(core);
        emit_lean_consts_filtered(&mut project, core, &planned, &deferred_consts);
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
        let by_name: BTreeMap<&str, _> = core
            .fns
            .iter()
            .filter(|f| !super::is_synthesized_tool_fn(f))
            .map(|f| (f.name.as_str(), f))
            .collect();
        let type_used = core.type_index_consts();
        let mut impl_consts: BTreeSet<&str> = BTreeSet::new();
        let emit_v2_group = |pkg: &mut Self, group: &[String]| {
            let fs: Vec<&FnDecl> =
                group.iter().filter_map(|n| by_name.get(n.as_str()).copied()).collect();
            let mut src = String::new();
            let hidden = !fs.iter().all(|f| f.is_transparent);
            match fs.as_slice() {
                [] => return,
                [f] => emit_function(&mut src, core, &planned, f, false),
                fs => emit_structural_group(&mut src, core, &planned, fs, hidden),
            }
            let side = if hidden { &mut pkg.impl_subject } else { &mut pkg.spec };
            let mut source = strip_expose_attrs(&src);
            side.extend(fs.iter().map(|f| V2Decl {
                name: planned.fn_ident(&f.name),
                source: std::mem::take(&mut source),
            }));
        };
        if deferred_consts.is_empty() {
            for group in &planned.groups {
                emit_v2_group(&mut pkg, group);
            }
        } else {
            for item in order_fns_and_deferred_consts(core, &planned.groups, &deferred_consts) {
                match item {
                    TopoValueItem::FnGroup(i) => {
                        emit_v2_group(&mut pkg, &planned.groups[i]);
                    }
                    TopoValueItem::Const(c) => {
                        let mut calls = BTreeSet::new();
                        let mut vars = BTreeSet::new();
                        collect_expr_callees(&c.value, &mut calls);
                        collect_expr_consts(&c.value, &mut vars);
                        let needs_impl = calls.iter().any(|callee| {
                            by_name
                                .get(callee.as_str())
                                .is_some_and(|f| !f.is_transparent)
                        }) || vars.iter().any(|v| impl_consts.contains(v.as_str()));
                        let mut src = String::new();
                        emit_lean_const(&mut src, core, &planned, c, &type_used);
                        let decl = V2Decl {
                            name: lean_ident(&c.name),
                            source: strip_expose_attrs(&src),
                        };
                        if needs_impl {
                            impl_consts.insert(c.name.as_str());
                            pkg.impl_subject.push(decl);
                        } else {
                            pkg.spec.push(decl);
                        }
                    }
                }
            }
        }
        check_transparent_refs(core, &impl_consts)?;
        let subject_laws = laws_over_subjects(core);
        let lower = |law: &LawDecl| v2_law(core, &planned, &subject_laws, law);
        pkg.laws = core.laws.iter().map(lower).collect::<Result<_, _>>()?;
        pkg.law_groups = core
            .law_groups
            .iter()
            .map(|g| {
                Ok::<_, LangError>(V2LawGroup {
                    name: g.name.clone(),
                    version: g.version.clone(),
                    laws: g.laws.iter().map(lower).collect::<Result<_, _>>()?,
                })
            })
            .collect::<Result<_, _>>()?;
        pkg.proof_only_relations = core
            .relations
            .iter()
            .filter(|r| r.proof_only)
            .map(|r| r.name.clone())
            .collect();
        let lowered = sem::lower(core, Some(&planned), name)?;
        pkg.spec.extend(lowered.spec);
        pkg.impl_subject.extend(lowered.subject);
        pkg.sems = lowered.sems;
        pkg.refinements = lowered.refinements;
        SourceObligation::verify(expected, &pkg)?;
        pkg.guard_dict = GuardDict::from_core(core);
        pkg.plausible = plausible_types(core);
        Ok(pkg)
    }
}

/// The refusals of the Lean support gate that the refinements of `core` decide.
pub(super) fn check_sem_support(core: &CoreProgram) -> Result<(), LeanUnsupported> {
    sem::check_support(core)
}

/// `src` without the `@[expose]` attributes the v1 function lowering puts at the start of a
/// declaration line: v2 decides exposure per section. String literals of the v1 lowering escape
/// newlines, so a line can only start with the attribute, never with string contents.
fn strip_expose_attrs(src: &str) -> String {
    src.split_inclusive('\n')
        .map(|line| {
            let body = line.trim_start();
            match body.strip_prefix("@[expose] ") {
                Some(rest) => format!("{}{rest}", &line[..line.len() - body.len()]),
                None => line.to_owned(),
            }
        })
        .collect()
}

fn abi_decls(core: &CoreProgram) -> Vec<V2Decl> {
    let mut decls = Vec::new();
    let value = |t: &crate::lang::core_ir::TypeExpr| lean_type(core, &core.value_type(t));
    for abi in core.abis.iter().filter(|a| a.kind == IfaceKind::Abi) {
        let mut rows: Vec<IfaceRow> = abi
            .fns
            .iter()
            .map(|f| {
                (
                    lean_ident(&f.name),
                    f.params
                        .iter()
                        .map(|p| (lean_ident(&p.name), value(&p.ty)))
                        .collect(),
                    value(&f.ret_ty),
                )
            })
            .collect();
        rows.extend(abi.rules.iter().map(|r| {
            (
                lean_ident(&r.name),
                r.params
                    .iter()
                    .map(|p| (lean_ident(&p.name), value(&p.ty)))
                    .collect(),
                r.ret_ty
                    .as_ref()
                    .map_or_else(|| "Unit".to_owned(), value),
            )
        }));
        decls.push(V2Decl {
            name: abi.name.clone(),
            source: iface_decl(&abi.name, &abi.generic_params, &rows),
        });
    }
    decls
}

fn check_transparent_refs(
    core: &CoreProgram,
    impl_consts: &BTreeSet<&str>,
) -> Result<(), LangError> {
    let spec_names: BTreeSet<&str> = core
        .fns
        .iter()
        .filter(|f| !super::is_synthesized_tool_fn(f) && f.is_transparent)
        .map(|f| f.name.as_str())
        .collect();
    for f in core
        .fns
        .iter()
        .filter(|f| !super::is_synthesized_tool_fn(f) && f.is_transparent)
    {
        let mut called = Vec::new();
        if let Ok(v) = serde_json::to_value(&f.body) {
            collect_calls(&v, &mut called);
        }
        for c in called {
            if core
                .fns
                .iter()
                .any(|g| !super::is_synthesized_tool_fn(g) && g.name == c)
                && !spec_names.contains(c.as_str())
            {
                return Err(error(format!(
                    "transparent fn `{}` refers to hidden Subject `{c}` (E-transparent-private-ref)",
                    f.name
                )));
            }
        }
        let mut consts = BTreeSet::new();
        for e in f
            .requires
            .iter()
            .chain(&f.decreases)
            .chain(std::iter::once(&f.body))
        {
            collect_expr_consts(e, &mut consts);
        }
        if let Some(c) = consts.iter().find(|c| impl_consts.contains(c.as_str())) {
            return Err(error(format!(
                "transparent fn `{}` refers to hidden Subject const `{c}`, which reaches a non-transparent fn (E-transparent-private-ref)",
                f.name
            )));
        }
    }
    if impl_consts.is_empty() {
        return Ok(());
    }
    for law in all_laws(core) {
        let mut consts = BTreeSet::new();
        collect_expr_consts(law_body(law), &mut consts);
        if let Some(c) = consts.iter().find(|c| impl_consts.contains(c.as_str())) {
            return Err(error(format!(
                "law `{}` refers to hidden Subject const `{c}`, which reaches a non-transparent fn (E-transparent-private-ref)",
                law.name
            )));
        }
    }
    Ok(())
}

fn plausible_types(core: &CoreProgram) -> Vec<V2Plausible> {
    let mut out = Vec::new();
    if super::needs_builtin_span(core) {
        out.push(V2Plausible::Struct {
            name: "Span".to_owned(),
            fields: vec![
                "start".to_owned(),
                "end".to_owned(),
                "line".to_owned(),
                "col".to_owned(),
            ],
        });
    }
    for e in &core.enums {
        if !e.variants.is_empty()
            && e.variants
                .iter()
                .all(|v| matches!(v.kind, crate::lang::core_ir::VariantKind::Unit))
            && e.generic_params.is_empty()
        {
            out.push(V2Plausible::Enum {
                name: e.name.clone(),
                ctors: e.variants.iter().map(|v| v.name.clone()).collect(),
            });
        }
    }
    let mut skipped: BTreeSet<&str> = core
        .enums
        .iter()
        .filter(|e| e.variants.is_empty())
        .map(|e| e.name.as_str())
        .collect();
    if !skipped.is_empty() {
        let mut changed = true;
        while changed {
            changed = false;
            for s in &core.structs {
                if skipped.contains(s.name.as_str()) {
                    continue;
                }
                let mut deps = BTreeSet::new();
                for f in &s.fields {
                    super::collect_named_types(&f.ty, &mut deps);
                }
                if deps.iter().any(|d| skipped.contains(d.as_str())) {
                    skipped.insert(s.name.as_str());
                    changed = true;
                }
            }
            for e in &core.enums {
                if skipped.contains(e.name.as_str()) {
                    continue;
                }
                let mut deps = BTreeSet::new();
                for v in &e.variants {
                    match &v.kind {
                        crate::lang::core_ir::VariantKind::Unit => {}
                        crate::lang::core_ir::VariantKind::Tuple(ts) => {
                            for t in ts {
                                super::collect_named_types(t, &mut deps);
                            }
                        }
                        crate::lang::core_ir::VariantKind::Struct(fs) => {
                            for f in fs {
                                super::collect_named_types(&f.ty, &mut deps);
                            }
                        }
                    }
                }
                if deps.iter().any(|d| skipped.contains(d.as_str())) {
                    skipped.insert(e.name.as_str());
                    changed = true;
                }
            }
        }
    }
    for s in core
        .structs
        .iter()
        .filter(|s| s.generic_params.is_empty() && !skipped.contains(s.name.as_str()))
    {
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
    let core = &*LeanClosingPolicy::ClosedUses.close(core)?;
    let r = sem::lower(core, None, pkg_name)?
        .refinements
        .into_iter()
        .find(|r| r.name == name)
        .ok_or_else(|| error(format!("unknown refinement {name}")))?;
    let mut pkg = V2Package {
        name: pkg_name.to_owned(),
        refinements: vec![r],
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
                    side: SemSide::Spec,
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

    #[test]
    fn package_roots_never_name_a_core_or_prelude_namespace() {
        for core in ["Nat", "Bool", "List", "Option", "Eq", "Function", "KayoPrelude", "KayoSpec"] {
            assert!(check_lean_root(core).is_err(), "{core}");
            let fresh = lean_package_name(&core.to_ascii_lowercase());
            assert!(check_lean_root(&fresh).is_ok(), "{core} -> {fresh}");
        }
        assert_eq!(lean_package_name("nat"), "KayoNat");
        assert_eq!(lean_package_name("kayo"), "KayoKayo");
        assert_eq!(lean_package_name(""), "KayoKayo");
        assert_eq!(lean_package_name("2fa"), "Kayo2fa");
        assert!(check_lean_root("Counter").is_ok());
        assert!(check_lean_root("nat").is_err() && check_lean_root("Na-t").is_err());
        let unique: BTreeSet<&str> = RESERVED_LEAN_ROOTS.iter().copied().collect();
        assert_eq!(unique.len(), RESERVED_LEAN_ROOTS.len());
        assert!(RESERVED_LEAN_ROOTS.iter().all(|r| r.chars().all(|c| c.is_ascii_alphanumeric())));
    }

    fn root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
    }

    pub(crate) fn opts(gen_module: bool) -> V2Options {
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
            side: SemSide::Spec,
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
                ..V2Refinement::default()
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
        pkg.guard_dict.add_int(IntWidth::U8, &7.into());
        pkg.guard_dict.add_int(IntWidth::Int, &0.into());
        pkg.guard_dict.add_str("halt");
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
        assert!(spec.starts_with("module\n\npublic import KayoPrelude.V2Core\n"));
        assert!(spec.contains("@[expose] public section\nnamespace Toy\n"));
        assert!(spec.contains("def B.sem"));
        assert!(spec.contains("namespace Toy.Laws.arith\n"));
        assert!(spec.contains("def refines.undefLabels : List (String × UInt16) := [(\"div_zero\", 64)]"));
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
        assert!(proofs.contains("-- kayo:imports begin\npublic import KayoPrelude.V2\npublic import Toy.Spec\npublic import Toy.Impl\nimport all Toy.Impl\npublic import Toy.Sidecar.Proofs.Fast\n-- kayo:imports end"));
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
        assert!(gen_src.contains("  nat := [0, 1, 6, 7, 8]\n"));
        assert!(gen_src.contains("  string := [\"halt\"]\n"));
        assert!(gen_src.contains(
            "  char := [Char.ofNat 97, Char.ofNat 104, Char.ofNat 108, Char.ofNat 116]\n"
        ));
        assert!(gen_src.contains(
            "instance : KayoPlausible.Arbitrary Toy.Ev where\n  arbitrary := KayoPlausible.Gen.oneOf (pure Toy.Ev.tick) []\n"
        ));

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
            "@[ext] theorem e {x y : S} (h : x.a = y.a) : x = y := by cases x; cases y; simp_all",
            "@[scoped simp, ext] theorem e : True := trivial",
            "attribute [ext] e",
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
            "@[scoped ext, scoped grind ext] theorem e : True := trivial",
            "attribute [local ext] e",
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
    fn custom_v2_dependencies_are_imported_on_the_using_side() {
        let mut pkg = toy();
        assert!(!impl_source(&pkg).contains("import KayoPrelude.V2"));
        pkg.impl_reviewed.push(V2Decl {
            name: "Tape".into(),
            source: "abbrev Tape := KayoPrelude.HookTape F".into(),
        });
        assert!(impl_source(&pkg).contains("public import KayoPrelude.V2\n"));
        assert!(spec_source(&pkg).contains("public import KayoPrelude.V2Core\n"));
        pkg.spec.push(V2Decl {
            name: "Entry".into(),
            source: "abbrev Entry := KayoPrelude.HookEntry F".into(),
        });
        assert!(spec_source(&pkg).contains("public import KayoPrelude.V2\n"));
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
    fn recursive_group_is_tagged_by_its_least_member_and_addressed_per_member() {
        use crate::lang::backend::Backend as _;
        let core = crate::lang::elaborate_spec(
            "partial fn step(n: Int) -> Bool { if n == 0 { false } else { even(n - 1) } }
             partial fn even(n: Int) -> Bool { if n == 0 { true } else { step(n - 1) } }
             partial fn solo(n: Int) -> Int { if n > 0 { solo(n - 1) } else { n } }
             test t { even(2) }",
        )
        .expect("elaborate");
        let types = TypeCtx::from_core(&core);
        assert!(types.groups.contains(&vec!["even".to_owned(), "step".to_owned()]));
        assert_eq!(types.fuel["step"], "kayo_even");
        let lean: String = super::super::LeanBackend
            .emit(&core)
            .expect("emit")
            .files
            .into_iter()
            .map(|f| f.contents)
            .collect();
        let count = |needle: &str| lean.matches(needle).count();
        assert_eq!(count("inductive kayo_evenIn where"), 1);
        assert_eq!(count("abbrev kayo_stepIn := kayo_evenIn"), 1);
        assert_eq!(count("abbrev kayo_stepOut := kayo_evenOut"), 1);
        assert_eq!(count("abbrev kayo_step_step := kayo_even_step"), 1);
        assert_eq!(
            count("theorem kayo_step_fuel_mono : FuelMono (runFuel kayo_step_step) := kayo_even_fuel_mono"),
            1
        );
        assert_eq!(count("theorem kayo_even_step_eq "), 1);
        assert_eq!(count("theorem kayo_step_step_eq "), 1);
        assert_eq!(count("kayo_step_step "), 2);
        assert_eq!(count("abbrev kayo_even"), 0);
        assert_eq!(count("kayo_solo_step_eq"), 0);
        assert_eq!(count("abbrev kayo_solo"), 0);
    }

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
        assert_eq!(pkg.refinements[0].impl_machine, "LoRefinesHi.Lo");
        assert_eq!(pkg.law_groups[0].laws.len(), 2);
        assert!(pkg.law_groups[0].laws[0].is_premise);
        emit_v2_package(&pkg, &opts(false)).expect("derived machine Sems");
        let mut unbound = pkg.clone();
        unbound.sems.clear();
        assert!(
            emit_v2_package(&unbound, &opts(false)).is_err(),
            "machine Sems must be bound"
        );
        pkg.bind_sem(
            "LoRefinesHi.Lo",
            SemSide::Subject,
            "def LoRefinesHi.Lo.sem : Nat := 0".to_owned(),
        );
        let out = emit_v2_package(&pkg, &opts(false)).expect("emit");
        let challenge = out
            .files
            .iter()
            .find(|f| f.path == "Pkg/Challenge.lean")
            .expect("challenge");
        assert!(
            challenge
                .contents
                .contains("(h_fast : Pkg.Laws.arith.law_fast) : KayoPrelude.Refines Pkg.LoRefinesHi.Lo.sem")
        );
    }

    #[test]
    fn gen_module_keeps_wide_and_pattern_constants() {
        let core = crate::lang::elaborate_spec(
            r#"
struct Point { x: U32, y: Bool }
pub fn wide(x: U256) -> Bool { x == 340282366920938463463374607431768211456 }
pub fn big(x: U64) -> Bool { x == 9223372036854775809 }
pub fn signed(x: I64) -> Bool { x == -9 }
pub fn pick(x: U16) -> Str { match (x) { 700 => "a", _ => "unguarded" } }
"#,
        )
        .expect("elaborate");
        let pkg = V2Package::from_core(&core, "Pkg").expect("lower");
        let src = gen_source(&pkg);
        for line in [
            "  u16 := [699, 700, 701]\n",
            "  u64 := [9223372036854775808, 9223372036854775809, 9223372036854775810]\n",
            "  int := [(-10), (-9), (-8)]\n",
            "340282366920938463463374607431768211456, 340282366920938463463374607431768211457]\n",
            "  string := []\n",
            "    let x ← KayoPlausible.arbitrary\n    let y ← KayoPlausible.arbitrary\n    pure { x, y }\n",
        ] {
            assert!(src.contains(line), "missing {line:?} in\n{src}");
        }
    }

    #[test]
    fn a_transparent_body_never_reaches_a_partial_fn() {
        let core = crate::lang::elaborate_spec(
            "pub partial fn spin(x: U8) -> U8 { spin(x) }\npub transparent fn view(x: U8) -> U8 { spin(x) }",
        )
        .expect("elaborate");
        let err = V2Package::from_core(&core, "Pkg").expect_err("partial callee in the interface");
        assert!(err.to_string().contains("does not lower fuel-bounded functions"), "{err}");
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
        assert_eq!(module.verdict, MetaVerdict::Inconclusive);
        assert!(module.source.contains("-- kayo:file Pkg/Challenge.lean"));
        assert!(module.source.contains("public theorem LoRefinesHi (h_fast : Pkg.Laws.arith.law_fast) : KayoPrelude.Refines Pkg.LoRefinesHi.Lo.sem (KayoPrelude.Sem.absorbUB (fun l : UInt16 => l ∈ ([64] : List UInt16)) Pkg.LoRefinesHi.Hi.sem) := sorry"));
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

    #[test]
    fn lint_closes_lexer_attribute_and_metaprogram_bypasses() {
        let global = [
            ("string opening a block comment", "def s := \"/-\"\n@[simp] theorem t : True := trivial\n"),
            ("string holding a line comment", "def s := \"--\" @[simp] theorem t : True := trivial\n"),
            ("two spaces", "attribute  [simp] foo\n"),
            ("no space", "attribute[simp] foo\n"),
            ("newline", "attribute\n  [simp] foo\n"),
            ("bracket in a string", "@[deprecated \"]\" (since := \"x\"), simp] theorem t : True := trivial\n"),
            ("nested brackets", "@[foo [a, b], simp] theorem t : True := trivial\n"),
            ("char literal quote", "def c := '\"'\n@[simp] theorem t : True := trivial\ndef d := \"x\"\n"),
            ("escaped char literal", "def c := '\\\"'\n@[simp] theorem t : True := trivial\ndef d := \"x\"\n"),
            ("raw string ending in a backslash", "def r := r#\"\\\"#\n@[simp] theorem t : True := trivial\ndef d := \"x\"\n"),
            ("guillemet identifier with a quote", "def «a\"b» := 1\n@[simp] theorem t : True := trivial\ndef d := \"x\"\n"),
        ];
        for (why, src) in global {
            let lint = lint_v2_source("X.lean", src);
            assert!(
                lint.iter().any(|v| v.contains("global")),
                "{why}: {src:?} passed: {lint:?}"
            );
        }
        let interpolated = "def s := s!\"{(by native_decide : 2 + 2 = 4)}\"\n";
        assert!(
            lint_v2_source("X.lean", interpolated)
                .iter()
                .any(|v| v.contains("native_decide")),
            "interpolated term hides native_decide"
        );
        let prover = [
            ("simproc", "simproc reduceFoo (foo _) := fun _ => return .continue\n"),
            ("dsimproc", "dsimproc reduceFoo (foo _) := fun _ => return .continue\n"),
            ("register_simp_attr", "register_simp_attr my_simp\n"),
            ("attr", "macro \"my_simp\" : attr => `(attr| simp)\n@[my_simp] theorem t : True := trivial\n"),
            ("elab", "elab \"pwn\" : tactic => pure ()\n"),
            ("run_cmd", "run_cmd IO.FS.writeFile \"x\" \"y\"\n"),
            ("initialize", "initialize IO.FS.writeFile \"x\" \"y\"\n"),
            ("#eval", "#eval IO.FS.writeFile \"x\" \"y\"\n"),
            ("ofReduceBool", "open Lean in\ntheorem t : True := ofReduceBool _ _ rfl ▸ trivial\n"),
            ("trustCompiler", "open Lean in\nexample := trustCompiler\n"),
            ("unsafe", "unsafe def f : Nat := 0\n"),
        ];
        for (banned, src) in prover {
            let lint = lint_v2_prover_source("Pkg/Proofs.lean", src);
            assert!(
                lint.iter().any(|v| v.contains(&format!("banned `{banned}`"))),
                "{banned}: {src:?} passed: {lint:?}"
            );
        }
        for (banned, src) in [
            ("ofReduceBool", "open Lean in\ntheorem t : True := ofReduceBool _ _ rfl ▸ trivial\n"),
            ("trustCompiler", "open Lean in\nexample := trustCompiler\n"),
        ] {
            assert!(
                lint_v2_source("Pkg/Spec.lean", src)
                    .iter()
                    .any(|v| v.contains(&format!("banned `{banned}`"))),
                "unqualified {banned} passes the base lint"
            );
        }
        assert!(
            lint_v2_source("X.lean", "namespace Lean.Evil\ndef x := 1\nend Lean.Evil\n")
                .iter()
                .any(|v| v.contains("reserved stdlib namespace"))
        );
        assert!(
            lint_v2_source("X.lean", "def s := \"@[simp] attribute [simp] native_decide\"\ndef c := 'x'\ntheorem h' : True := trivial\n")
                .is_empty(),
            "string contents and primes are not code"
        );
    }

    #[test]
    fn header_imports_parse_modifiers_spacing_and_multi_imports() {
        let src = "module\n\npublic import all A.B\nmeta import all C\nimport   all   D\nimport E import F\npublic meta import G\n-- import all H\n\nset_option autoImplicit false\nimport all I\n";
        let imports: Vec<(String, bool)> = header_imports(src)
            .into_iter()
            .map(|i| (i.module, i.all))
            .collect();
        assert_eq!(
            imports,
            [
                ("A.B".to_owned(), true),
                ("C".to_owned(), true),
                ("D".to_owned(), true),
                ("E".to_owned(), false),
                ("F".to_owned(), false),
                ("G".to_owned(), false),
            ]
        );
    }
}

#[cfg(test)]
pub(crate) mod sem_tests {
    use super::tests::{opts, toy};
    use super::*;

    pub(crate) const COUNTER_KAYO: &str = r"
pub abi CounterAbi {
    fn total() -> Int;
    rule bump();
}

pub machine Base : CounterAbi {
    tapes {
        x: Int,
    }

    rule bump() {
        x: n => n + 1
    }

    rule total() -> Int {
        x: n,
    } where {
        n
    }
}

machine Neg : CounterAbi {
    tapes {
        y: Int,
    }

    rule bump() {
        y: n => n - 1
    }

    rule total() -> Int {
        y: n,
    } where {
        0 - n
    }
}

refinement NegRefinesBase : Neg => Base {
}
";

    fn corpus(rel: &str) -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics/kayo-lang/corpus")
            .join(rel)
    }

    fn statements(pkg: &V2Package) -> BTreeMap<String, String> {
        pkg.refinements
            .iter()
            .map(|r| (r.name.clone(), pkg.refinement_statement(r).expect("statement")))
            .collect()
    }

    #[test]
    fn from_core_derives_a_sem_for_every_refinement_machine() {
        let core = crate::lang::elaborate_spec(COUNTER_KAYO).expect("elaborate");
        let pkg = V2Package::from_core(&core, "Counter").expect("from_core");
        let sides: BTreeMap<&str, SemSide> =
            pkg.sems.iter().map(|s| (s.machine.as_str(), s.side)).collect();
        assert_eq!(
            sides,
            BTreeMap::from([
                ("NegRefinesBase.Base", SemSide::Spec),
                ("NegRefinesBase.Neg", SemSide::Subject),
            ])
        );
        assert_eq!(
            statements(&pkg)["NegRefinesBase"],
            ": KayoPrelude.Refines Counter.NegRefinesBase.Neg.sem Counter.NegRefinesBase.Base.sem"
        );
        let files = emit_v2_package(&pkg, &opts(false)).expect("emit");
        let file = |name: &str| {
            files
                .files
                .iter()
                .find(|f| f.path == name)
                .map(|f| f.contents.clone())
                .expect(name)
        };
        let spec = file("Counter/Spec.lean");
        assert!(spec.contains("inductive NegRefinesBase.Row where\n  | total\n  | bump\n"));
        assert!(spec.contains("def NegRefinesBase.Base.sem : KayoPrelude.Sem KayoPrelude.Iface.empty NegRefinesBase.F NegRefinesBase.Ev where"));
        assert!(spec.contains("def NegRefinesBase.F : KayoPrelude.Iface := ⟨Unit, fun _ => Unit⟩"));
        assert!(spec.contains("inductive NegRefinesBase.Mode where\n  | idle\n  | call (row : NegRefinesBase.Row)\n\n"));
        assert!(spec.contains("  St := BaseCfg × NegRefinesBase.Mode\n  init _ s := s.2 = .idle\n"));
        assert!(spec.contains("  | .bump => kayoInput (Base_v2rule_bump_0 __KayoHooks.empty c)\n"));
        assert!(!spec.contains("NegRefinesBase.Base.auto"), "no automatic rules, no resume");
        assert!(!spec.contains("Neg_v2rule"), "hidden impl rules leaked into Spec");
        let imp = file("Counter/Impl.lean");
        assert!(imp.contains("\npublic section\nnamespace Counter\n"));
        assert!(imp.contains("def NegRefinesBase.Neg.sem"));
        let manifest = pkg.manifest().expect("manifest");
        assert_eq!(manifest.impl_roots, ["Counter.NegRefinesBase.Neg.sem"]);
        assert_eq!(manifest.spec_roots, ["Counter.NegRefinesBase.Base.sem"]);
        assert!(manifest.subject_roots.contains(&"Counter.NegRefinesBase.Neg.sem".to_owned()));

        let mut overridden = pkg.clone();
        overridden.bind_sem(
            "NegRefinesBase.Neg",
            SemSide::Subject,
            "def NegRefinesBase.Neg.sem := 0".to_owned(),
        );
        assert_eq!(overridden.sems.len(), 2);
        assert!(
            overridden
                .sems
                .iter()
                .any(|s| s.source == "def NegRefinesBase.Neg.sem := 0")
        );
    }

    pub(crate) fn corpus15() -> String {
        std::fs::read_to_string(corpus("15-abi-refinement-v2.kayo")).expect("corpus 15")
    }

    #[test]
    fn from_core_lowers_the_v2_refinement_corpus() {
        let core = crate::lang::elaborate_spec(&corpus15()).expect("corpus 15 elaborates");
        let pkg = V2Package::from_core(&core, "Abi").expect("from_core on corpus 15");
        emit_v2_package(&pkg, &opts(false)).expect("emit corpus 15");
        let stmts = statements(&pkg);
        assert_eq!(
            stmts["FastRefinesBase"],
            ": KayoPrelude.Refines Abi.FastRefinesBase.FastVm.sem (KayoPrelude.Sem.absorbUB (fun l : UInt16 => l ∈ ([64] : List UInt16)) Abi.FastRefinesBase.BaseVm.sem)"
        );
        assert_eq!(
            stmts["BatchedRefinesBase"],
            ": KayoPrelude.Refines Abi.BatchedRefinesBase.BatchedVm__4.sem Abi.BatchedRefinesBase.BaseVm.sem"
        );
        assert_eq!(
            stmts["AnyRefinesBase"],
            "(S : KayoPrelude.Sem KayoPrelude.Iface.empty Abi.AnyRefinesBase.F Abi.AnyRefinesBase.Ev) : KayoPrelude.Refines S Abi.AnyRefinesBase.BaseVm.sem"
        );
        assert_eq!(
            stmts["Chain"],
            "(S : KayoPrelude.Sem KayoPrelude.Iface.empty Abi.Chain.F Abi.Chain.Ev) (T : KayoPrelude.Sem KayoPrelude.Iface.empty Abi.Chain.F Abi.Chain.Ev) (R1 : KayoPrelude.Refines S T) (R2 : KayoPrelude.Refines T Abi.Chain.BaseVm.sem) : KayoPrelude.Refines S Abi.Chain.BaseVm.sem"
        );
        assert_eq!(
            stmts["WideLanes"],
            ": KayoPrelude.Refines Abi.WideLanes.LaneBuf__8.sem Abi.WideLanes.LaneBuf__4.sem"
        );
        let spec = pkg
            .spec
            .iter()
            .map(|d| d.source.as_str())
            .chain(pkg.sems.iter().map(|s| s.source.as_str()))
            .collect::<String>();
        assert!(spec.contains("inductive FastRefinesBase.Row where\n  | total\n  | run_inc\n"));
        assert!(
            spec.contains("inductive BatchedRefinesBase.Row where\n  | total\n  | run_inc\n"),
            "an unobserved abi row must stay callable"
        );
        assert!(spec.contains("  | .run_inc, _ => .done (.run_inc)\n"));
        assert!(spec.contains("  | .total, v => .answer (.total) v\n"));
        assert!(!spec.contains("| run_legacy"), "spec-only rule outside the abi became a row");
        assert!(
            spec.contains("  | .run_inc => kayoInput (FastVm_v2rule_run_inc_0 __KayoHooks.empty c)\n")
                && spec.contains("  | .run_inc => kayoInput (BaseVm_v2rule_run_inc_1 __KayoHooks.empty c)\n"),
            "the callable abi row `run_inc()` dispatches to the machines' callable rule"
        );
        assert!(!spec.contains("  | .run_inc => .refused \"unknown-input-rule\"\n"));
        assert!(spec.contains("def FastRefinesBase.BaseVm.auto (c : BaseVmCfg) : KayoRule (BaseVmCfg × Option (Unit)) :=\n  kayoAuto (BaseVm_v2rule_run_legacy_0 __KayoHooks.empty c)\n"));
        assert!(spec.contains("def FastRefinesBase.FastVm.auto (c : FastVmCfg) : KayoRule (FastVmCfg × Option (Unit)) :=\n  .propNone\n"));
        assert!(spec.contains("inductive FastRefinesBase.Mode where\n  | idle\n  | call (row : FastRefinesBase.Row)\n  | resume\n"));

        let project = crate::lang::elaborate_project_or_path(&corpus(
            "projects/public-refines/public-refines.kayo",
        ))
        .expect("public-refines elaborates");
        let pkg = V2Package::from_core(&project, "PublicRefines").expect("from_core on public-refines");
        emit_v2_package(&pkg, &opts(false)).expect("emit public-refines");
        assert!(
            statements(&pkg)["ChildRefinesBase"].ends_with(
                ": KayoPrelude.Refines PublicRefines.ChildRefinesBase.Child.sem PublicRefines.ChildRefinesBase.Base.sem"
            ),
            "{:?}",
            statements(&pkg)
        );
    }

    #[test]
    fn undef_codes_are_interned_per_refinement() {
        let src = format!(
            "{COUNTER_KAYO}\nrefinement A : Neg => Base {{\n    allow_undef = {{ zeta }};\n}}\nrefinement B : Neg => Base {{\n    allow_undef = {{ alpha, undef }};\n}}\n"
        );
        let core = crate::lang::elaborate_spec(&src).expect("elaborate");
        let pkg = V2Package::from_core(&core, "Counter").expect("from_core");
        let manifest = pkg.manifest().expect("manifest");
        assert_eq!(
            manifest.undef_labels["Counter.Challenge.A"],
            BTreeMap::from([("zeta".to_owned(), FIRST_DYNAMIC_UNDEF)])
        );
        assert_eq!(
            manifest.undef_labels["Counter.Challenge.B"],
            BTreeMap::from([("alpha".to_owned(), FIRST_DYNAMIC_UNDEF), ("undef".to_owned(), 0)])
        );
        assert!(statements(&pkg)["B"].contains("([0, 64] : List UInt16)"));
        let many: Vec<String> = (0..=usize::from(u16::MAX - FIRST_DYNAMIC_UNDEF) + 1)
            .map(|i| format!("l{i}"))
            .collect();
        let overflow = V2Refinement {
            name: "r".to_owned(),
            allow_undef: many,
            ..V2Refinement::default()
        };
        assert!(V2Package::undef_codes(&overflow).is_err());
    }

    fn spec_of(src: &str) -> Result<String, LangError> {
        let core = crate::lang::elaborate_spec(src).expect("elaborate");
        let pkg = V2Package::from_core(&core, "P")?;
        Ok(pkg
            .spec
            .iter()
            .chain(&pkg.impl_subject)
            .map(|d| d.source.as_str())
            .chain(pkg.sems.iter().map(|s| s.source.as_str()))
            .collect())
    }

    const AUTO_KAYO: &str = r"
pub machine S {
    tapes {
        a: U64,
        b: U64,
    }

    rule inc() {
        a: n => n + 1,
    }

    rule get() -> U64 {
        b: v,
    } where {
        v
    }
}

machine I {
    tapes {
        a: U64,
        b: U64,
    }

    rule skim {
        b: v => 0,
    }

    rule inc() {
        a: n => n + 1,
    }

    rule get() -> U64 {
        b: v,
    } where {
        v
    }
}

refinement IRefinesS : I => S {
}
";

    #[test]
    fn automatic_rules_run_only_on_resume_and_rows_run_the_first_input_rule() {
        let spec = spec_of(AUTO_KAYO).expect("lowers");
        assert!(spec.contains("inductive IRefinesS.Row where\n  | inc\n  | get\n"));
        assert!(!spec.contains("| skim"), "an automatic rule became a callable row");
        assert!(spec.contains("  | .inc => kayoInput (I_v2rule_inc_1 __KayoHooks.empty c)\n"));
        assert!(spec.contains("def IRefinesS.I.auto (c : ICfg) : KayoRule (ICfg × Option (Unit)) :=\n  kayoAuto (I_v2rule_skim_0 __KayoHooks.empty c)\n"));
        assert!(spec.contains("def IRefinesS.S.auto (c : SCfg) : KayoRule (SCfg × Option (Unit)) :=\n  .propNone\n"));
        assert!(spec.contains("(s.2 = .idle ∧ s' = (s.1, .resume) ∧ es = [IRefinesS.Ev.resume])"));
        assert!(spec.contains("s.2 = .resume ∧ IRefinesS.I.auto s.1 = .ok (c', ev) ∧ s' = (c', .resume)"));
        assert!(spec.contains("(s.2 = .resume ∧ IRefinesS.I.auto s.1 = .propNone ∧ s' = (s.1, .idle) ∧ es = [])"));
        assert!(spec.contains("(s.2 = .resume ∧ IRefinesS.I.auto s.1 = .refused msg)"));
    }

    #[test]
    fn init_pins_the_first_typestate() {
        let src = "
pub machine Door {
    tapes {
        x: Int,
    }

    states {
        Locked,
        Unlocked,
    }

    rule open(): Locked -> Unlocked {
        x: n => n + 1,
    }

    rule close(): Unlocked -> Locked {
        x: n => n,
    }
}

machine Plain {
    tapes {
        x: Int,
    }

    rule open() {
        x: n => n + 1,
    }

    rule close() {
        x: n => n,
    }
}

refinement PlainRefinesDoor : Plain => Door {
}
";
        let spec = spec_of(src).expect("lowers");
        assert!(spec.contains("  St := DoorCfg × PlainRefinesDoor.Mode\n  init _ s := s.2 = .idle ∧ s.1.state = .Locked\n"));
        assert!(spec.contains("  St := PlainCfg × PlainRefinesDoor.Mode\n  init _ s := s.2 = .idle\n"));
    }

    #[test]
    fn machines_reaching_hooks_through_functions_are_rejected() {
        let src = COUNTER_KAYO
            .replace(
                "pub abi CounterAbi {",
                "effect Auth {\n    fn ok(x: Int) -> Bool;\n}\n\nfn authorized(x: Int) -> Bool {\n    Auth::ok(x)\n}\n\npub abi CounterAbi {",
            )
            .replace("        y: n => n - 1\n", "        y: n => if (authorized(n)) { n - 1 } else { 0 }\n");
        let err = spec_of(&src).expect_err("hook reached through `authorized`").to_string();
        assert!(err.contains("machine `Neg`") && err.contains("authorized"), "{err}");
    }

    #[test]
    fn generic_only_obligation_survives_without_a_machine() {
        let src = "pub abi A { rule tick(); }
            refinement Generic<S: A, T: A> : S => T { observes = { tick }; }";
        let core = crate::lang::elaborate_spec(src).expect("generic");
        let mut pkg = V2Package::from_core(&core, "P").expect("lower");
        assert!(pkg.sems.is_empty());
        assert!(statements(&pkg)["Generic"].ends_with(": KayoPrelude.Refines S T"));
        assert_eq!(
            pkg.manifest().expect("manifest").theorems,
            ["P.Challenge.Generic"]
        );
        assert!(refinement_challenge(&core, "P", "Generic").is_ok());
        pkg.refinements.clear();
        SourceObligation::verify(SourceObligation::inventory(&core), &pkg)
            .expect_err("lost target");
    }

    #[test]
    fn closed_machine_under_a_generic_refinement_is_discovered() {
        let corpus = corpus15();
        let defs = corpus
            .split("relation same_ops")
            .next()
            .expect("definitions");
        let src = format!(
            "{defs}refinement R<S: CounterAbi<U64>> : S => BatchedVm<4> {{ observes = {{ total }}; }}"
        );
        let lowered = spec_of(&src).expect("closed subject");
        assert!(lowered.contains("def R.BatchedVm__4.sem"));
        let bound = format!(
            "{defs}refinement R<S: CounterAbi<U64>, H: S => BatchedVm<4>> : S => BaseVm {{}}"
        );
        assert!(
            spec_of(&bound)
                .expect("closed bound")
                .contains("def R.BatchedVm__4.sem")
        );
    }

    #[test]
    fn heterogeneous_bound_is_rejected_even_with_identical_rows() {
        let src = format!(
            "{COUNTER_KAYO}
            pub abi Other {{ fn total() -> Int; rule bump(); }}
            refinement R<S: CounterAbi, T: Other, H: S => T> : S => Base {{}}"
        );
        let err = spec_of(&src).expect_err("different ABI");
        assert!(err.to_string().contains("different abis"), "{err}");
    }

    const MULTI: &str = r"
pub abi A { rule pay(); }
pub abi B { rule flush(); }
pub enum Event { Paid(U64), Idle }
pub machine M : A, B emits Event {
    tapes { n: U64 }
    rule pay() { n: v, } where { emit Event::Paid(v); }
    rule flush() { n: v, }
    rule next { n: v, } where { emit Event::Idle; }
}
pub machine N : B, A emits Event {
    tapes { n: U64 }
    rule pay() { n: v, } where { emit Event::Paid(v); }
    rule flush() { n: v, }
}
";

    #[test]
    fn multi_abi_is_canonical_and_events_are_projected_on_both_paths() {
        let src = format!("{MULTI}refinement R : M => N {{ observes = {{ flush, Paid }}; }}");
        let spec = spec_of(&src).expect("multi");
        assert!(spec.contains("inductive R.Row where\n  | pay\n  | flush\n"));
        assert!(spec.contains("def R.F : KayoPrelude.Iface := ⟨Unit, fun _ => Unit⟩"));
        assert!(spec.contains(".pay, _ => .done (.pay)"));
        assert!(spec.contains(".flush, v => .answer (.flush) v"));
        assert!(spec.contains("event@(.Paid _)"));
        assert!(!spec.contains("event@(.Idle)"));
        assert!(spec.contains("es = R.project ev ++ [R.obs row v]"));
        assert!(spec.contains("es = R.project ev)"));
        assert!(spec_of(&src.replace("M : A, B", "M : A")).is_err());
    }

    #[test]
    fn empty_observations_are_distinct_from_omission() {
        let src = format!(
            "{MULTI}refinement R : M => N {{}}\nrefinement E : M => N {{ observes = {{}}; }}"
        );
        let core = crate::lang::elaborate_spec(&src).expect("selection");
        let pkg = V2Package::from_core(&core, "P").expect("lower");
        let manifest = pkg.manifest().expect("manifest");
        assert_eq!(
            manifest.observations,
            BTreeMap::from([("P.Challenge.E".to_owned(), vec![])])
        );
        let spec = spec_of(&src).expect("projection");
        assert_eq!(spec.matches("some event => [.emit event]").count(), 1);
        assert!(spec.contains("def E.project : Option (Event) → List E.Ev\n  | _ => []"));
        assert!(spec.contains("R.Ev := .answer row v"));
        assert!(spec.contains(".flush, _ => .done (.flush)"));
    }

    #[test]
    fn unobserved_rows_stay_callable_and_only_hide_their_answer() {
        let src = COUNTER_KAYO.replace(
            "refinement NegRefinesBase : Neg => Base {\n}",
            "refinement NegRefinesBase : Neg => Base {\n    observes = { bump };\n}",
        );
        let spec = spec_of(&src).expect("lowers");
        assert!(spec.contains("inductive NegRefinesBase.Row where\n  | total\n  | bump\n"));
        assert!(spec.contains("  | .total, _ => .done (.total)\n  | .bump, v => .answer (.bump) v\n"));
        assert!(spec.contains("  | .total => kayoInput (Neg_v2rule_total_1 __KayoHooks.empty c)\n"));
    }

    #[test]
    fn refinement_bounds_must_involve_a_generic_side_and_differ_from_the_goal() {
        let closed = format!(
            "{COUNTER_KAYO}\nrefinement Cheat<H: Neg => Base> : Neg => Base {{\n}}\n"
        );
        let err = spec_of(&closed).expect_err("closed bound").to_string();
        assert!(err.contains("bounds `H` over closed machines"), "{err}");
        let goal = format!(
            "{COUNTER_KAYO}\nrefinement Cheat<S: CounterAbi, H: S => Base> : S => Base {{\n}}\n"
        );
        let err = spec_of(&goal).expect_err("bound equal to the goal").to_string();
        assert!(err.contains("bounds `H` by its own goal"), "{err}");
        let ok = format!(
            "{COUNTER_KAYO}\nrefinement Via<S: CounterAbi, H: S => Neg> : S => Base {{\n}}\n"
        );
        spec_of(&ok).expect("a bound over a generic side is a hypothesis of the goal");
    }

    #[test]
    fn refusals_are_interned_per_refinement_and_stay_observable() {
        let src = COUNTER_KAYO.replace("        0 - n\n", "        100 / n\n");
        let spec = spec_of(&src).expect("lowers");
        assert!(spec.contains("  | \"stuck\" => .stuck\n"));
        assert!(spec.contains("  | \"div-by-zero\" => .fail 2\n  | \"fail:div-by-zero\" => .fail 2\n"));
        assert!(spec.contains("  | \"input-rule-not-enabled\" => .fail 64\n"));
        assert!(spec.contains("  | \"unknown-input-rule\" => .fail 65\n"));
        assert!(spec.contains(
            "  | _ => if msg.startsWith \"undef:\" then .undef 65535 else .fail 65535\n"
        ));
        assert!(spec.contains("∃ msg, es = [NegRefinesBase.Ev.refused msg] ∧ o = NegRefinesBase.outcome msg"));
        assert!(!spec.contains("| _ => .fail 0"), "refusals collapse to one code");

        let labels: Vec<String> = (0..usize::from(sem::UNINTERNED_CODE - FIRST_DYNAMIC_UNDEF))
            .map(|i| format!("l{i}"))
            .collect();
        let codes = sem::intern_undef(labels.iter().map(String::as_str)).expect("fits");
        assert_eq!(codes.values().max(), Some(&(sem::UNINTERNED_CODE - 1)));
        let more: Vec<String> = labels.iter().cloned().chain(["zz".to_owned()]).collect();
        assert!(sem::intern_undef(more.iter().map(String::as_str)).is_err());
        let fails = sem::intern_fail(["fail:custom", "custom", "stuck", "undef:x", "div-by-zero"])
            .expect("fits");
        assert_eq!(fails["custom"], 64);
        assert_eq!(fails["div-by-zero"], 2);
        assert!(!fails.contains_key("stuck") && !fails.contains_key("undef:x"));
        let reserved = V2Refinement {
            name: "r".to_owned(),
            undef_codes: BTreeMap::from([("x".to_owned(), sem::UNINTERNED_CODE)]),
            ..V2Refinement::default()
        };
        assert!(V2Package::undef_codes(&reserved).is_err());
    }

    #[test]
    fn colliding_challenge_theorem_names_are_rejected() {
        let mut pkg = toy();
        pkg.law_groups.push(V2LawGroup {
            name: "a_b".to_owned(),
            version: "1".to_owned(),
            laws: vec![V2Law {
                name: "c".to_owned(),
                source: "def law_c : Prop := True".to_owned(),
                is_premise: false,
                side: SemSide::Spec,
            }],
        });
        pkg.law_groups.push(V2LawGroup {
            name: "a".to_owned(),
            version: "1".to_owned(),
            laws: vec![V2Law {
                name: "b_c".to_owned(),
                source: "def law_b_c : Prop := True".to_owned(),
                is_premise: false,
                side: SemSide::Spec,
            }],
        });
        let err = emit_v2_package(&pkg, &opts(false))
            .expect_err("law_a_b_c is declared twice")
            .to_string();
        assert!(err.contains("both named `law_a_b_c`"), "{err}");
    }

    #[test]
    fn expose_attributes_are_stripped_only_at_declaration_starts() {
        let src = "@[expose] def f : String := \"@[expose] kept\"\n  @[expose] def g := 1\n";
        assert_eq!(
            strip_expose_attrs(src),
            "def f : String := \"@[expose] kept\"\n  def g := 1\n"
        );
    }

    #[test]
    fn grammars_mappings_and_crash_refinements_fail_closed_in_v2() {
        let grammar_src = r#"
pub enum Tok { Word(Str) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    WordTok: Str = "[a-z]+",
}
pub grammar G : Lex <-> Tok {
    Tok {
        WordTok(w) <-> Tok::Word(w);
    }
}
pub transparent fn parse_ok(s: Str) -> Bool {
    match G_parse_str(s) { Option::Some(_) => true, Option::None => false }
}
"#;
        let err = spec_of(grammar_src)
            .expect_err("grammar must fail closed in v2")
            .to_string();
        assert!(err.contains("does not lower grammar `G` yet"), "{err}");

        let mapping_src = r"
pub enum Op { Stop, Add }
pub mapping M : U8 <-> Op {
    0 <-> Op::Stop,
    1 <-> Op::Add,
}
pub transparent fn dec(b: U8) -> Option<Op> { M_decode(b) }
";
        let err = spec_of(mapping_src)
            .expect_err("mapping must fail closed in v2")
            .to_string();
        assert!(err.contains("does not lower mapping `M` yet"), "{err}");

        let crash_src = r"
abi Kv { rule get() -> U8; }
machine Disk {
    tapes { d: U8, }
    rule read() -> U8 { d: v, } where { v }
    rule power_loss(f: U8) { d: _ => f, }
    rule faults() -> List<U8> { d: v, } where { [v] }
    rule sync() { d: v => v, }
}
machine Spec : Kv {
    tapes { v: U8, }
    rule get() -> U8 { v: x, } where { x }
}
machine Impl : Kv {
    tapes { disk: Disk, }
    rule get() -> U8 { disk: d => d1, } where { let (d1, res) = d.read(); res }
}
refinement R : Impl => Spec {
    observes = { get };
    crash = {
        persist = disk.power_loss;
        faults = disk.faults;
        barrier = disk.sync;
    };
}
";
        let crash_core = crate::lang::elaborate_spec(crash_src).expect("elaborate crash");
        let sliced = crash_core
            .try_slice(
                &[(crate::lang::core_ir::DeclNamespace::Refinement, "R".to_owned())],
                crate::lang::slice::SliceProfile::Lean,
            )
            .expect("slice crash refinement");
        let err = V2Package::from_core(&sliced, "CrashPkg")
            .expect_err("crash refinement must fail closed in v2")
            .to_string();
        assert!(
            err.contains("does not lower crash refinement `R` yet"),
            "{err}"
        );
    }

    fn assert_lake_builds_spec_and_gen(pkg: &V2Package, name: &str) {
        if !crate::lang::compare::lean_toolchain_available() {
            return;
        }
        let dir = tempfile::tempdir().expect("tempdir");
        write_v2_package(pkg, &opts(true), dir.path()).expect("write v2 package");
        let spec_mod = format!("{name}.Spec");
        let gen_mod = format!("{name}.Gen");
        let out = kayo_process::run(
            &super::super::audit::lake_command()
                .args(["build", &spec_mod, &gen_mod])
                .current_dir(dir.path()),
        )
        .expect("run lake build");
        assert!(
            out.status.success(),
            "lake build {spec_mod} {gen_mod} failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    #[test]
    fn builtin_span_is_emitted_only_when_referenced() {
        let with_span = r"
pub struct Diag {
    span: Span,
    message: Str,
}
pub transparent fn diag_end(d: Diag) -> U64 {
    d.span.end
}
law diag_end_eq: forall d: Diag. diag_end(d) == d.span.end;
";
        let core = crate::lang::elaborate_spec(with_span).expect("elaborate Diag");
        let pkg = V2Package::from_core(&core, "DiagPkg").expect("Span struct lowers in v2");
        let emitted = emit_v2_package(&pkg, &opts(true)).expect("emit DiagPkg with Gen");
        let by_path: BTreeMap<&str, &str> = emitted
            .files
            .iter()
            .map(|f| (f.path.as_str(), f.contents.as_str()))
            .collect();
        let spec = by_path["DiagPkg/Spec.lean"];
        assert!(spec.contains("structure Span where\n"), "{spec}");
        assert!(spec.contains("  «end» : UInt64\n"), "{spec}");
        assert!(spec.contains("instance : KayoCanon Span"), "{spec}");
        let gen_src = by_path["DiagPkg/Gen.lean"];
        let span_pos = gen_src
            .find("instance : KayoPlausible.Arbitrary DiagPkg.Span")
            .expect("Gen.lean must emit Arbitrary Span");
        let diag_pos = gen_src
            .find("instance : KayoPlausible.Arbitrary DiagPkg.Diag")
            .expect("Gen.lean must emit Arbitrary Diag");
        assert!(
            span_pos < diag_pos,
            "Arbitrary Span must precede Arbitrary Diag:\n{gen_src}"
        );
        assert_lake_builds_spec_and_gen(&pkg, "DiagPkg");

        let without_span =
            "pub struct Plain { x: U64 }\npub transparent fn f(p: Plain) -> U64 { p.x }\n";
        let plain_spec = spec_of(without_span).expect("plain struct lowers");
        assert!(
            !plain_spec.contains("structure Span where"),
            "Span must not be emitted when unused:\n{plain_spec}"
        );
    }

    #[test]
    fn law_only_span_and_user_enum_span_build_cleanly_in_v2() {
        let law_only_span = "law sp: forall s: Span, x: U64. x == x;\n";
        let law_core = crate::lang::elaborate_spec(law_only_span).expect("elaborate law Span");
        let law_pkg = V2Package::from_core(&law_core, "LawSpanPkg").expect("law Span lowers");
        let law_emitted = emit_v2_package(&law_pkg, &opts(true)).expect("emit LawSpanPkg");
        let law_by_path: BTreeMap<&str, &str> = law_emitted
            .files
            .iter()
            .map(|f| (f.path.as_str(), f.contents.as_str()))
            .collect();
        assert!(
            law_by_path["LawSpanPkg/Spec.lean"].contains("structure Span where\n"),
            "law-only Span binder must emit builtin Span"
        );
        assert!(
            law_by_path["LawSpanPkg/Gen.lean"]
                .contains("instance : KayoPlausible.Arbitrary LawSpanPkg.Span"),
            "law-only Span binder must emit Arbitrary Span"
        );

        let user_enum_span = r"
pub enum Span { A, B }
pub transparent fn same_span(o: Span) -> Bool { o == o }
law sp: forall o: Span. same_span(o) == same_span(o);
";
        let enum_core = crate::lang::elaborate_spec(user_enum_span).expect("elaborate enum Span");
        let enum_pkg = V2Package::from_core(&enum_core, "SpanEnumPkg").expect("enum Span lowers");
        let enum_emitted = emit_v2_package(&enum_pkg, &opts(true)).expect("emit SpanEnumPkg");
        let enum_by_path: BTreeMap<&str, &str> = enum_emitted
            .files
            .iter()
            .map(|f| (f.path.as_str(), f.contents.as_str()))
            .collect();
        assert!(
            !enum_by_path["SpanEnumPkg/Spec.lean"].contains("structure Span where"),
            "user enum Span must suppress builtin struct Span"
        );
        assert_eq!(
            enum_by_path["SpanEnumPkg/Gen.lean"]
                .matches("Arbitrary SpanEnumPkg.Span")
                .count(),
            1,
            "user enum Span must get exactly one Arbitrary instance:\n{}",
            enum_by_path["SpanEnumPkg/Gen.lean"]
        );
        assert_lake_builds_spec_and_gen(&enum_pkg, "SpanEnumPkg");
    }

    #[test]
    fn v2_gen_skips_uninhabited_enums_and_structs_referencing_them() {
        let src = r"
pub enum Never {}
pub enum WrapEnum { A(Never) }
pub struct Wrap { x: Option<Never> }
pub struct Outer { w: Wrap, e: WrapEnum }
pub struct Keep { n: U8 }
pub transparent fn keep_n(k: Keep) -> U8 { k.n }
law keep_id: forall k: Keep. keep_n(k) == k.n;
";
        let core = crate::lang::elaborate_spec(src).expect("elaborate");
        let pkg = V2Package::from_core(&core, "NeverPkg").expect("lower");
        let gen_src = gen_source(&pkg);
        assert!(!gen_src.contains("Arbitrary NeverPkg.Never"), "{gen_src}");
        assert!(!gen_src.contains("Arbitrary NeverPkg.Wrap"), "{gen_src}");
        assert!(!gen_src.contains("Arbitrary NeverPkg.Outer"), "{gen_src}");
        assert!(gen_src.contains("Arbitrary NeverPkg.Keep"), "{gen_src}");
        assert_lake_builds_spec_and_gen(&pkg, "NeverPkg");
    }
}

#[cfg(test)]
mod subject_law_tests {
    use super::super::audit::{
        PARANOID_CHECKERS, build_v2_modules, lake_command, lake_lock, verify_refine_challenge,
    };
    use super::tests::opts;
    use super::*;

    /// Transparent and hidden mutually recursive pairs, with laws and premises over both.
    const PARITY: &str = r#"
pub enum Peano { Z, S(Peano) }
pub transparent fn is_even(n: Peano) -> Bool { match n { Peano::Z => true, Peano::S(m) => is_odd(m) } }
pub transparent fn is_odd(n: Peano) -> Bool { match n { Peano::Z => false, Peano::S(m) => is_even(m) } }
fn even_impl(n: Peano) -> Bool { match n { Peano::Z => true, Peano::S(m) => odd_impl(m) } }
fn odd_impl(n: Peano) -> Bool { match n { Peano::Z => false, Peano::S(m) => even_impl(m) } }
law two_is_even: is_even(Peano::S(Peano::S(Peano::Z))) == true;
law impl_of_zero: even_impl(Peano::Z) == true;
premise impl_agrees: forall n: Peano. even_impl(n) == is_even(n);
law_group impl_parity@"1.0.0" {
    law spec_of_one: is_odd(Peano::S(Peano::Z)) == true;
    law impl_of_one: odd_impl(Peano::S(Peano::Z)) == true;
}
"#;

    fn package(dir: &std::path::Path) -> V2Package {
        let core = crate::lang::elaborate_spec(PARITY).expect("elaborate");
        let pkg = V2Package::from_core(&core, "Parity").expect("from_core");
        write_v2_package(&pkg, &opts(false), dir).expect("write v2 package");
        pkg
    }

    fn module(dir: &std::path::Path, name: &str) -> String {
        std::fs::read_to_string(dir.join(format!("Parity/{name}.lean"))).expect(name)
    }

    #[test]
    fn mutual_components_and_laws_follow_the_visibility_of_their_functions() {
        let dir = tempfile::tempdir().expect("tempdir");
        let pkg = package(dir.path());
        let (spec, imp) = (module(dir.path(), "Spec"), module(dir.path(), "Impl"));
        for (text, own, other) in [(&spec, "is_even", "even_impl"), (&imp, "even_impl", "is_even")] {
            assert_eq!(text.matches("mutual\ndef __kayo_fn_").count(), 1, "{text}");
            assert!(text.contains(&format!("def __kayo_fn_{own} ")), "{text}");
            assert!(!text.contains(&format!("def __kayo_fn_{other} ")), "{text}");
        }
        for (law, side) in [
            ("two_is_even", &spec),
            ("spec_of_one", &spec),
            ("impl_of_zero", &imp),
            ("impl_agrees", &imp),
            ("impl_of_one", &imp),
        ] {
            assert!(side.contains(&format!("def law_{law} ")), "{law}\n{side}");
        }
        assert!(!spec.contains("_impl"), "{spec}");
        let subjects = pkg.manifest().expect("manifest").subject_roots;
        for subject in ["even_impl", "odd_impl"] {
            assert!(subjects.contains(&format!("Parity.__kayo_fn_{subject}")), "{subjects:?}");
        }
    }

    #[test]
    fn mutual_components_and_subject_laws_pass_six_kernels_and_stay_opaque() {
        if !crate::lang::compare::lean_toolchain_available() {
            return;
        }
        let _lock = lake_lock();
        let tmp = tempfile::tempdir().expect("tempdir");
        let dir = tmp.path();
        package(dir);
        let proofs = dir.join("Parity/Proofs.lean");
        let scaffold = std::fs::read_to_string(&proofs).expect("scaffold");
        assert_eq!(scaffold.matches("  sorry\n").count(), 4, "{scaffold}");
        std::fs::write(&proofs, scaffold.replace("  sorry\n", "  exact rfl\n")).expect("write");
        let verdict = verify_refine_challenge(dir, true, None).expect("accepted");
        assert_eq!(verdict.summary.judgement, "accepted");
        assert!(verdict.summary.sandboxed);
        assert_eq!(verdict.summary.kernels.len(), PARANOID_CHECKERS.len());
        for kernel in PARANOID_CHECKERS {
            assert!(verdict.summary.kernels.iter().any(|k| k == kernel), "missing {kernel}");
        }

        let modules = ["Parity.Spec".to_owned(), "Parity.Impl".to_owned()];
        build_v2_modules(dir, &modules).expect("build");
        let probe = |name: &str, import: &str| {
            let file = dir.join(name);
            let text = format!(
                "module\n\npublic import Parity.Spec\n{import}\n\ntheorem probe : Parity.Laws.law_impl_of_zero := by exact rfl\n"
            );
            std::fs::write(&file, text).expect("write");
            kayo_process::run(&lake_command().args(["env", "lean", name]).current_dir(dir))
                .expect("lean")
        };
        let revealed = probe("Revealed.lean", "public import Parity.Impl\nimport all Parity.Impl");
        assert!(revealed.status.success(), "{}", String::from_utf8_lossy(&revealed.stdout));
        let opaque = probe("Opaque.lean", "public import Parity.Impl");
        assert!(!opaque.status.success());
        assert!(
            String::from_utf8_lossy(&opaque.stdout).contains("__kayo_fn_even_impl"),
            "{}",
            String::from_utf8_lossy(&opaque.stdout)
        );
    }

    #[test]
    fn a_changed_subject_law_is_not_the_frozen_statement() {
        if !crate::lang::compare::lean_toolchain_available() {
            return;
        }
        let _lock = lake_lock();
        let tmp = tempfile::tempdir().expect("tempdir");
        let dir = tmp.path();
        package(dir);
        let proofs = dir.join("Parity/Proofs.lean");
        let scaffold = std::fs::read_to_string(&proofs).expect("scaffold");
        let weakened = scaffold
            .replace("  sorry\n", "  exact rfl\n")
            .replacen(": Parity.Laws.law_impl_of_zero", ": Parity.Laws.law_two_is_even", 1);
        assert_ne!(weakened, scaffold.replace("  sorry\n", "  exact rfl\n"), "{scaffold}");
        std::fs::write(&proofs, weakened).expect("write");
        let error = verify_refine_challenge(dir, true, None)
            .expect_err("another statement was proved")
            .to_string();
        assert!(error.contains("law_impl_of_zero"), "{error}");
    }
}

#[cfg(test)]
mod const_generic_tests {
    use super::*;
    use crate::lang::backend::Backend;
    use crate::lang::backend::lean::LeanBackend;
    use crate::lang::core_ir::TypeExpr;

    const DECLARED: &str = "pub struct Word<const N: Nat> { bits: List<Bool> }
pub enum Packet<const N: Nat> { Empty, One(Word<N>), Many { ws: List<Word<N>>, tag: U8 } }
pub fn concat<const A: Nat, const B: Nat>(x: Word<A>, y: Word<B>) -> Word<A + B> { new Word { bits: List::concat(x.bits, y.bits) } }
pub fn swap<const A: Nat, const B: Nat>(x: Word<A>, y: Word<B>) -> Word<A + B> { concat(y, x) }
pub fn tail_word<const N: Nat >= 1>(w: Word<N>) -> Word<N - 1> { new Word { bits: w.bits } }
pub fn tail2<const A: Nat, const B: Nat>(x: Word<A + 1>, y: Word<B>) -> Word<A + B> { tail_word(concat(x, y)) }
pub fn wrap<const N: Nat>(w: Word<N>) -> Packet<N> { Packet::One(w) }
pub fn closed(a: Word<2>) -> Word<3> { tail_word(concat(a, a)) }
pub struct Frame<const N: Nat> { hdr: Word<N>, body: List<Word<2 * N>> }
pub fn header<const N: Nat>(f: Frame<N + 1>) -> Word<N + 1> { f.hdr }
pub fn body<const N: Nat>(f: Frame<N + 1>) -> List<Word<2 * N + 2>> { f.body }
";

    /// [`DECLARED`] in the syntax that infers the kind of a parameter from its uses.
    const INFERRED: &str = "pub struct Word<N> { bits: List<Bool> }
pub enum Packet<N> { Empty, One(Word<N>), Many { ws: List<Word<N>>, tag: U8 } }
pub fn concat<A, B>(x: Word<A>, y: Word<B>) -> Word<A + B> { new Word { bits: List::concat(x.bits, y.bits) } }
pub fn swap<A, B>(x: Word<A>, y: Word<B>) -> Word<A + B> { concat(y, x) }
pub fn tail_word<N>(w: Word<N + 1>) -> Word<N> { new Word { bits: w.bits } }
pub fn tail2<A, B>(x: Word<A + 1>, y: Word<B>) -> Word<A + B> { tail_word(concat(x, y)) }
pub fn wrap<N>(w: Word<N>) -> Packet<N> { Packet::One(w) }
pub fn closed(a: Word<2>) -> Word<3> { tail_word(concat(a, a)) }
pub struct Frame<N> { hdr: Word<N>, body: List<Word<2 * N>> }
pub fn header<N>(f: Frame<N + 1>) -> Word<N + 1> { f.hdr }
pub fn body<N>(f: Frame<N + 1>) -> List<Word<2 * N + 2>> { f.body }
";

    fn const_nat(params: &mut [CoreGenericParam]) {
        for p in params {
            *p = CoreGenericParam::ConstNat {
                name: p.name().to_owned(),
                min: 0,
            };
        }
    }

    /// The fixture with one more declaration, given in both syntaxes.
    fn fixture(declared: &str, inferred: &str) -> CoreProgram {
        if let Ok(core) = crate::lang::elaborate_spec(&format!("{DECLARED}{declared}")) {
            return core;
        }
        let core =
            crate::lang::elaborate_spec(&format!("{INFERRED}{inferred}")).expect("fixture");
        let n = ConstNatExpr::var("N".to_owned());
        let one = ConstNatExpr::lit(1).expect("lit");
        let word = |e: ConstNatExpr| TypeExpr::Named("Word".to_owned(), vec![TypeExpr::ConstNat(e)]);
        core.try_reseal(|data| {
            for s in &mut data.structs {
                const_nat(&mut s.generic_params);
            }
            for e in &mut data.enums {
                const_nat(&mut e.generic_params);
            }
            for f in &mut data.fns {
                const_nat(&mut f.generic_params);
                if f.name == "tail_word" {
                    f.generic_params = vec![CoreGenericParam::ConstNat {
                        name: "N".to_owned(),
                        min: 1,
                    }];
                    f.params[0].ty = word(n.clone());
                    f.ret_ty = word(n.sub(&one).expect("difference"));
                }
            }
        })
        .expect("reseal")
    }

    fn package() -> BTreeMap<String, String> {
        let pkg = V2Package::from_core(&fixture("", ""), "Words").expect("lower");
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let opts = V2Options {
            prelude_dir: root.join("lean/kayo-prelude"),
            plausible_dir: None,
        };
        emit_v2_package(&pkg, &opts)
            .expect("emit")
            .files
            .into_iter()
            .map(|f| (f.path, f.contents))
            .collect()
    }

    #[test]
    fn const_generic_package_passes_the_v2_lint() {
        let files = package();
        for (path, src) in files.iter().filter(|(path, _)| {
            std::path::Path::new(path)
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("lean"))
        }) {
            assert_eq!(lint_v2_source(path, src), Vec::<String>::new());
        }
        let spec = &files["Words/Spec.lean"];
        let global = spec.replace("scoped ", "");
        assert!(
            lint_v2_source("Words/Spec.lean", &global)
                .iter()
                .any(|v| v.contains("global `@[simp, grind =]`")),
            "the lint must reject the same casts with global attributes"
        );
    }

    #[test]
    fn const_nat_parameters_are_explicit_nat_binders_without_instances() {
        let files = package();
        let spec = &files["Words/Spec.lean"];
        assert!(spec.contains("structure Word (N : Nat) where"));
        assert!(spec.contains("inductive Packet (N : Nat) where"));
        assert!(spec.contains("instance {N : Nat} : KayoCanon (Word N) := ⟨__kayo_canon_Word⟩"));
        assert!(spec.contains("def __kayo_tag_Packet {N : Nat} : (Packet N) → Nat"));
        for class in ["BEq", "KayoCanon", "KayoKeyOrd", "KayoCmp"] {
            for file in files.values() {
                assert!(!file.contains(&format!("[{class} N]")), "{class}");
                assert!(!file.contains(&format!("[{class} A]")), "{class}");
            }
        }
        let imp = &files["Words/Impl.lean"];
        assert!(imp.contains(
            "def __kayo_fn_concat (A : Nat) (B : Nat) (x : (Word A)) (y : (Word B)) : (Word (A + B)) :="
        ));
        assert!(imp.contains(
            "set_option linter.unusedVariables false in\ndef __kayo_fn_tail_word (N : Nat) (__kayo_h_N : 1 ≤ N) (w : (Word N)) : (Word (N - 1)) :="
        ));
        assert!(!imp.contains("{N : Nat}") && !imp.contains("{A B : Nat}"));
    }

    #[test]
    fn const_generic_types_get_scoped_casts_in_their_namespace() {
        let files = package();
        let spec = &files["Words/Spec.lean"];
        assert!(spec.contains(
            "namespace Word\n@[scoped ext, scoped grind ext] theorem __kayo_ext {N : Nat} {__kayo_x __kayo_y : (Word N)} (__kayo_h0 : __kayo_x.bits = __kayo_y.bits) : __kayo_x = __kayo_y := by"
        ));
        assert!(spec.contains(
            "@[scoped simp, scoped grind =] def __kayo_cast {N N' : Nat} (_ : N = N') (__kayo_x : (Word N)) : (Word N') :=\n  ⟨__kayo_x.bits⟩"
        ));
        assert!(spec.contains("@[scoped simp] theorem __kayo_cast_self {N : Nat} (__kayo_h_N : N = N) (__kayo_x : (Word N)) : __kayo_x.__kayo_cast __kayo_h_N = __kayo_x := rfl"));
        assert!(spec.contains("def __kayo_cast {N N' : Nat} (__kayo_h_N : N = N') (__kayo_x : (Packet N)) : (Packet N') := by"));
        assert!(!spec.contains("theorem ext {N : Nat} {__kayo_x __kayo_y : (Packet N)}"));
        assert!(spec.contains(
            "@[scoped simp, scoped grind =] theorem __kayo_cast_ctor_One {N N' : Nat} (__kayo_h_N : N = N') (__kayo_a0 : (Word N)) :\n    (Packet.One __kayo_a0 : (Packet N)).__kayo_cast __kayo_h_N = Packet.One (__kayo_a0.__kayo_cast (by subst_vars; rfl)) := by"
        ));
        assert!(spec.contains("Packet.Many (Word.__kayo_castList (by subst_vars; rfl) __kayo_a0) __kayo_a1"));
        assert!(spec.contains("@[scoped simp] theorem __kayo_castList_cons {N N' : Nat} (__kayo_h_N : N = N') (__kayo_x : (Word N)) (__kayo_xs : List (Word N)) :"));
        assert!(spec.contains("def __kayo_cast {N N' : Nat} (__kayo_h_N : N = N') (__kayo_x : (Frame N)) : (Frame N') := by"));
        assert!(spec.contains(
            "theorem __kayo_ext {N : Nat} {__kayo_x __kayo_y : (Frame N)} (__kayo_h0 : __kayo_x.hdr = __kayo_y.hdr) (__kayo_h1 : __kayo_x.body = __kayo_y.body) : __kayo_x = __kayo_y := by"
        ));
        assert!(spec.contains(
            "@[scoped simp, scoped grind =] theorem __kayo_cast_proj_body {N N' : Nat} (__kayo_h_N : N = N') (__kayo_x : (Frame N)) :\n    (__kayo_x.__kayo_cast __kayo_h_N).body = (Word.__kayo_castList (by subst_vars; rfl) __kayo_x.body) := by"
        ));
        assert!(spec.contains(
            "(Frame.mk __kayo_a0 __kayo_a1 : (Frame N)).__kayo_cast __kayo_h_N = Frame.mk (__kayo_a0.__kayo_cast (by subst_vars; rfl)) (Word.__kayo_castList (by subst_vars; rfl) __kayo_a1)"
        ));
    }

    #[test]
    fn mixed_parameters_keep_declaration_order_and_instances_on_types_only() {
        let ps = [
            CoreGenericParam::ConstNat { name: "N".to_owned(), min: 2 },
            CoreGenericParam::unbounded("T".to_owned()),
            CoreGenericParam::ConstNat { name: "M".to_owned(), min: 0 },
        ];
        assert_eq!(super::super::lean_type_params(&ps), " (N : Nat) (T : Type) (M : Nat)");
        assert_eq!(
            super::super::lean_fn_type_params(&ps),
            " {T : Type} [BEq T] [KayoCanon T] [KayoKeyOrd T] [KayoCmp T] (N : Nat) (__kayo_h_N : 2 ≤ N) (M : Nat)"
        );
        assert_eq!(super::super::lean_canon_binders(&ps), " {T : Type} [KayoCanon T] {N M : Nat}");
        let types = [
            CoreGenericParam::unbounded("A".to_owned()),
            CoreGenericParam::unbounded("B".to_owned()),
        ];
        assert_eq!(super::super::lean_type_params(&types), " (A B : Type)");
        assert_eq!(
            super::super::lean_canon_binders(&types),
            " {A B : Type} [KayoCanon A] [KayoCanon B]"
        );
    }

    #[test]
    fn calls_pass_nat_arguments_bound_proofs_and_ascribed_casts() {
        let files = package();
        let imp = &files["Words/Impl.lean"];
        assert!(imp.contains(
            "((__kayo_fn_concat B A y x).__kayo_cast (by first | (simp +arith; done) | omega) : (Word (A + B)))"
        ));
        assert!(imp.contains(
            "(__kayo_fn_tail_word (A + B + 1) (by omega) ((__kayo_fn_concat (A + 1) B x y).__kayo_cast (by first | (simp +arith; done) | omega) : (Word (A + B + 1))))"
        ));
        assert!(imp.contains("(__kayo_fn_tail_word 4 (by omega) (__kayo_fn_concat 2 2 a a))"));
        assert!(imp.contains("def __kayo_fn_wrap (N : Nat) (w : (Word N)) : (Packet N) :=\n  Id.run ((pure ((Packet.One w) : (Packet N))) : Id (Packet N))"));
        assert!(imp.contains(
            "(Word.__kayo_castList (by first | (simp +arith; done) | omega) ((f).body) : (List (Word (2 * N + 2))))"
        ));
        assert!(imp.contains("(pure (f).hdr)"));
    }

    #[test]
    fn index_rendering_and_casts() {
        let n = ConstNatExpr::var("N".to_owned());
        let lit = |k| ConstNatExpr::lit(k).expect("lit");
        assert_eq!(lean_const_nat(&n), "N");
        assert_eq!(lean_const_nat(&n.add(&lit(1)).expect("sum")), "(N + 1)");
        assert_eq!(lean_const_nat(&n.sub(&lit(2)).expect("difference")), "(N - 2)");
        assert_eq!(lean_const_nat(&n.scale(2).expect("product")), "(2 * N)");
        assert_eq!(
            lean_const_nat(&lit(3).sub(&n).expect("difference")),
            "(Int.toNat ((-1) * (N : Int) + (3)))"
        );
        let pairs = [("(B + A)".to_owned(), "(A + B)".to_owned())];
        assert_eq!(
            index_cast(".cast", "x", &pairs, "(Word (A + B))", INDEX_CAST_PROOF),
            "(x.cast (by first | (simp +arith; done) | omega) : (Word (A + B)))"
        );
        assert_eq!(
            index_cast(".cast", "f a", &pairs, "T", INDEX_CAST_PROOF),
            "((f a).cast (by first | (simp +arith; done) | omega) : T)"
        );
        assert_eq!(
            index_cast("Word.__kayo_castList", "xs", &pairs, "T", "(by omega)"),
            "(Word.__kayo_castList (by omega) (xs) : T)"
        );
        assert_eq!(index_cast(".cast", "x", &[("N".to_owned(), "N".to_owned())], "T", "p"), "x");
    }

    #[test]
    fn lean_v1_refuses_a_const_generic_fn_in_a_fuel_group() {
        let core = fixture(
            "pub partial fn spin<const N: Nat>(w: Word<N>) -> Word<N> { spin(w) }\n",
            "pub partial fn spin<N>(w: Word<N>) -> Word<N> { spin(w) }\n",
        );
        let Err(LangError::Backend { backend, detail }) = LeanBackend.emit(&core) else {
            panic!("a const-generic fuel fn must be refused");
        };
        assert_eq!(backend, "lean");
        assert!(detail.starts_with("const-generic-fuel-fn: const-generic fn `spin`"), "{detail}");
        assert!(LeanBackend.emit(&fixture("", "")).is_ok());
    }

    const PROOFS: &str = "
open Words Words.Word Words.Packet Words.Frame

theorem swap_eq_cast (A B : Nat) (x : Word A) (y : Word B) :
    __kayo_fn_swap A B x y = (__kayo_fn_concat B A y x).__kayo_cast (by omega) := by
  ext
  simp [__kayo_fn_swap]

theorem swap_grind (A B : Nat) (x : Word A) (y : Word B) :
    __kayo_fn_swap A B x y = (__kayo_fn_concat B A y x).__kayo_cast (by omega) := by
  grind [__kayo_fn_swap]

theorem tail2_bits (A B : Nat) (x : Word (A + 1)) (y : Word B) :
    (__kayo_fn_tail2 A B x y).bits = x.bits ++ y.bits := by
  simp [__kayo_fn_tail2, __kayo_fn_tail_word, __kayo_fn_concat]

theorem closed_bits (a : Word 2) : (__kayo_fn_closed a).bits = a.bits ++ a.bits := by
  simp [__kayo_fn_closed, __kayo_fn_tail_word, __kayo_fn_concat]

theorem many_cast (N M : Nat) (h : N = M) (w : Word N) (t : UInt8) :
    (Packet.Many [w] t).__kayo_cast h = Packet.Many [w.__kayo_cast h] t := by
  simp

theorem frame_cast_hdr (N M : Nat) (h : N = M) (f : Frame N) : (f.__kayo_cast h).hdr = f.hdr.__kayo_cast h := by
  simp

theorem body_length (N : Nat) (f : Frame (N + 1)) :
    (__kayo_fn_body N f).length = f.body.length := by
  simp [__kayo_fn_body]
";

    #[test]
    fn const_generic_package_builds_and_its_casts_simplify_in_lean() {
        if !crate::lang::compare::lean_toolchain_available() {
            return;
        }
        let dir = tempfile::tempdir().expect("tempdir");
        for (path, contents) in package() {
            let contents = if path == "Words/Proofs.lean" {
                contents.replace("\nend Words.Challenge", &format!("{PROOFS}\nend Words.Challenge"))
            } else {
                contents
            };
            let path = dir.path().join(path);
            std::fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
            std::fs::write(path, contents).expect("write");
        }
        let result = kayo_process::ProcessSpec::new("lake")
            .env("ELAN_TOOLCHAIN", TOOLCHAIN)
            .env("LEAN_NUM_THREADS", "1")
            .current_dir(dir.path())
            .args(["build", "Words.Spec", "Words.Impl", "Words.Proofs"])
            .run()
            .expect("lake");
        let stdout = String::from_utf8_lossy(&result.stdout);
        assert!(
            result.success(),
            "{stdout}\n{}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert!(!stdout.contains("warning:"), "{stdout}");
    }
}
