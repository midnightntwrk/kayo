#![forbid(unsafe_code)]
//! Exhaustive, alpha-invariant canonical Core-IR hashing and per-declaration Merkle-SCC digest
//! tables.
//!
//! Every encoder explicitly destructures every field and denies wildcard enum match arms
//! (`#[deny(clippy::wildcard_enum_match_arm)]`). Local variable binder identities (`VarId::id`)
//! and generic type parameters are alpha-canonicalized to deterministic first-seen indices,
//! ignoring source spellings (`VarId::name_hint`, `Param::name`) except where a shorthand struct
//! pattern field name is semantically a field projection.

use std::collections::{BTreeMap, BTreeSet};

use kayo_cas_core::ContentDigest;
use kayo_cas_core::v2::{EdgeSet, ImportPin};
use serde::{Deserialize, Serialize};

use crate::lang::ast::{AdmittedStates, ConstNatExpr};
use crate::lang::core_ir::{
    BinaryMode, BitField, BuiltinOp, CalleeTarget, CoreAbiRuleSig, CoreConst, CoreCrashClause,
    CoreCrashRuleRef, CoreGenericArg, CoreGenericParam, CoreGrammar, CoreGrammarRule,
    CoreLawGroup, CoreMachine, CoreNonTerm, CoreProgram,
    CoreProgramData, CoreRefinement, CoreRelation, CoreTape, CoreTokenSpec, CoreTy,
    CoreUseLawGroup, CoreUsingLawGroup, CtorOwner, DeclKey, DeclNamespace, EnumDecl, Expr,
    FieldDecl, FieldPat, FnDecl, FnOrigin, GrammarItem, GrammarRhs, GrammarSourceKind, HandleArm,
    HookBind, HookDecl, HookFnSig, IfaceKind, IntWidth, LawBody, LawDecl, MachineRef, MappingArm, MappingDecl,
    Param, Pat, QualTarget, QueryClause, QueryDecl, RuleDecl, RuleSignature, StatePat, StateTrans, StructDecl,
    TapeDiff, TestDecl, TryKind, TypeExpr, VarId, VariantDecl, VariantKind, WhereClause,
};
use crate::lang::hash::{CanonEncode as _, CanonSink, DeclSpelling};
use crate::lang::resolve::{GRAMMAR_SUFFIXES, MAPPING_SUFFIXES};

/// Schema version of canonical Core-IR framing.
///
/// Version 2 hashes resolved `Call`/`QualCall` targets and `FnDecl.origin`, and gives
/// `CorePat::U256` its own tag; independently, it writes declaration names in their digest
/// spelling and covers the v2 declarations (`abi`, `refinement`, `law_group`, `relation`).
/// Version 3 is the union of both version-2 schemas.
/// Version 4 hashes the kind and bounds of every `struct`, `enum` and `fn` generic parameter, the
/// minimum of const `Nat` parameters, the arguments and states of machine types, structured const
/// `Nat` type arguments, and the generic arguments of calls.
/// Version 5 adds reads of const `Nat` parameters as values, by the position of the parameter.
/// Version 6 adds the const `Nat` value of a constant to its interface, and binds a dependency that
/// is reached only through [`EdgeSet::IFACE`] by its interface digest instead of its closure.
/// Version 7 adds the machine state-set type to written types.
pub const CANON_CORE_VERSION: u32 = 7;

/// `CorePat::U256` tag, distinct from `CorePat::BigZ` (tag 3).
const PAT_TAG_U256: u8 = 23;

const DOMAIN_DECL_INTERFACE: &[u8] = b"kayo-dsl:v1:core-decl-interface\0";
const DOMAIN_DECL_SEMANTIC: &[u8] = b"kayo-dsl:v1:core-decl-semantic\0";
const DOMAIN_SCC_CLOSURE: &[u8] = b"kayo-dsl:v1:core-scc-closure\0";
const DOMAIN_TRANSITIVE_MEMBER: &[u8] = b"kayo-dsl:v1:core-transitive-member\0";
const DOMAIN_WORLD1_PROGRAM: &[u8] = b"kayo-dsl:v1:core-world1-program\0";
const DOMAIN_CORE_GRAMMAR: &[u8] = b"kayo-dsl:v1:core-grammar\0";
const DOMAIN_CORE_TEST: &[u8] = b"kayo-dsl:v1:core-test\0";
const DOMAIN_CORE_QUERY: &[u8] = b"kayo-dsl:v1:core-query\0";
const DOMAIN_CORE_MODULE: &[u8] = b"kayo-dsl:v1:core-module\0";
const DOMAIN_HUB_SYNTAX_RULE: &[u8] = b"kayo-dsl:v1:hub-syntax-rule\0";

/// Stratified Merkle-SCC content digests for a single World-1 declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct DefDigest {
    /// Signature/interface digest (body-invariant for functions, constants, hooks, mappings,
    /// machines, and laws).
    pub interface: ContentDigest,
    /// Alpha-invariant local semantic digest (includes full body, excludes transitive callees).
    pub semantic: ContentDigest,
    /// Merkle-SCC transitive closure digest over this declaration's semantic digest and all
    /// transitively referenced World-1 declarations. A declaration referenced only through
    /// [`EdgeSet::IFACE`] contributes its interface digest.
    pub transitive: ContentDigest,
}

/// Package-qualified provenance of one World-1 declaration.
///
/// `pkg` is the dependency package name for declarations loaded through `import pkg::mod::{..}`,
/// and [`QualKey::ROOT_PKG`] (the empty string) for declarations of the package being compiled.
/// It is provenance relative to one compilation and is never a digest input: digests encode the
/// published [`crate::lang::ast::PackageId`] of the owning package.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct QualKey {
    /// Owning package (empty for the root package).
    pub pkg: String,
    /// Owning module inside `pkg`.
    pub module: String,
    /// Declaration namespace.
    pub ns: DeclNamespace,
    /// Declaration name as written in its module.
    pub name: String,
}

impl QualKey {
    /// Package identifier of declarations owned by the package being compiled.
    pub const ROOT_PKG: &'static str = "";

    /// Splits a loader module identifier (`"mod"` or `"pkg::mod"`) into `(pkg, mod)`.
    #[must_use]
    pub fn split_module_id(module_id: &str) -> (&str, &str) {
        module_id
            .split_once("::")
            .unwrap_or((Self::ROOT_PKG, module_id))
    }

    /// Builds the provenance of `key` owned by loader module `module_id`.
    #[must_use]
    pub fn from_module_id(module_id: &str, key: &DeclKey) -> Self {
        let (pkg, module) = Self::split_module_id(module_id);
        Self {
            pkg: pkg.to_owned(),
            module: module.to_owned(),
            ns: key.0,
            name: key.1.clone(),
        }
    }

    /// Package-relative declaration path used as [`ImportPin::decl_path`]
    /// (`<module>::<name>#<namespace>`).
    #[must_use]
    pub fn decl_path(&self) -> String {
        format!("{}::{}#{}", self.module, self.name, namespace_tag(self.ns))
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
const fn namespace_tag(ns: DeclNamespace) -> &'static str {
    match ns {
        DeclNamespace::Constant => "const",
        DeclNamespace::Value => "fn",
        DeclNamespace::Query => "query",
        DeclNamespace::Type => "type",
        DeclNamespace::Machine => "machine",
        DeclNamespace::Grammar => "grammar",
        DeclNamespace::Mapping => "mapping",
        DeclNamespace::Law => "law",
        DeclNamespace::Effect => "effect",
        DeclNamespace::Tapes => "tapes",
        DeclNamespace::Tokens => "tokens",
        DeclNamespace::Abi => "abi",
        DeclNamespace::Refinement => "refinement",
        DeclNamespace::LawGroup => "law_group",
        DeclNamespace::Relation => "relation",
    }
}

/// Typed out-edges of one declaration.
pub type TypedDeps = BTreeMap<DeclKey, EdgeSet>;

/// Complete per-declaration Merkle-SCC digest table and dependency graph for a [`CoreProgram`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreDigestTable {
    /// Stratified [`DefDigest`] per World-1 declaration key.
    pub defs: BTreeMap<DeclKey, DefDigest>,
    /// Direct World-1 dependencies (`decl -> {referenced World-1 decls}`); always the key set of
    /// [`Self::typed_deps`].
    pub direct_deps: BTreeMap<DeclKey, BTreeSet<DeclKey>>,
    /// Typed direct World-1 dependencies (`decl -> {referenced decl -> EdgeSet}`).
    ///
    /// A hook named only in a header or `abi` row carries [`EdgeSet::HOOK_IFACE`]; only an actual
    /// `Effect::op(..)` call carries [`EdgeSet::HOOK_EXEC`], so executable hooks never reach pure
    /// consumers through signature mentions.
    pub typed_deps: BTreeMap<DeclKey, TypedDeps>,
    /// Package-qualified provenance of every World-1 declaration.
    pub qual_keys: BTreeMap<DeclKey, QualKey>,
    /// Generated functions without their own source coverage obligations.
    pub synthesized_fns: BTreeSet<String>,
    /// Order-independent, alpha-invariant World-1 program digest derived from all `defs`.
    pub world1_digest: ContentDigest,
}

impl CoreDigestTable {
    /// Returns the stratified [`DefDigest`] for `key`, if present.
    #[must_use]
    pub fn get(&self, key: &DeclKey) -> Option<&DefDigest> {
        self.defs.get(key)
    }

    /// Returns the typed edge set from `from` to `to` (empty when `from` does not reference `to`).
    #[must_use]
    pub fn edge(&self, from: &DeclKey, to: &DeclKey) -> EdgeSet {
        self.typed_deps
            .get(from)
            .and_then(|deps| deps.get(to))
            .copied()
            .unwrap_or_default()
    }

    /// Computes every declaration reachable from `roots` through edges intersecting `mask`,
    /// returning the union of the incoming edge kinds that reached each declaration (roots that
    /// exist in the table map to the empty set unless also reached through an edge).
    #[must_use]
    pub fn reach(&self, roots: &[DeclKey], mask: EdgeSet) -> BTreeMap<DeclKey, EdgeSet> {
        let mut reached: BTreeMap<DeclKey, EdgeSet> = BTreeMap::new();
        let mut stack: Vec<DeclKey> = Vec::new();
        for root in roots {
            if self.defs.contains_key(root) && !reached.contains_key(root) {
                reached.insert(root.clone(), EdgeSet::empty());
                stack.push(root.clone());
            }
        }
        while let Some(key) = stack.pop() {
            let Some(deps) = self.typed_deps.get(&key) else {
                continue;
            };
            for (dep, edges) in deps {
                let used = edges.intersection(mask);
                if used.is_empty() {
                    continue;
                }
                if let Some(seen) = reached.get_mut(dep) {
                    *seen |= used;
                } else {
                    reached.insert(dep.clone(), used);
                    stack.push(dep.clone());
                }
            }
        }
        reached
    }

    /// Package-qualified provenance of `key`.
    #[must_use]
    pub fn qual_key(&self, key: &DeclKey) -> Option<&QualKey> {
        self.qual_keys.get(key)
    }

    /// Deterministic per-declaration [`ImportPin`]s for every declaration owned by package
    /// `pkg_id` that `roots` depend on.
    ///
    /// Roots are used through `IFACE | SEM`. A declaration reached only through
    /// interface edges (`IFACE`, `HOOK_IFACE`) contributes only its interface-level out-edges
    /// and is pinned by interface digest alone; any other incoming edge pins its semantic digest
    /// too and follows all of its out-edges except `TEST` and `IMPORT_ALL`. Declarations of
    /// `pkg_id` that no root reaches (unused functions, ambient laws, unused hooks) never
    /// produce a pin, so editing them leaves every [`kayo_cas_core::v2::JudgeKey`] unchanged.
    /// The result is sorted by `decl_path`, and is empty for [`QualKey::ROOT_PKG`]: the package
    /// being compiled is never imported.
    #[must_use]
    pub fn import_pins_for(&self, roots: &[DeclKey], pkg_id: &str) -> Vec<ImportPin> {
        if pkg_id == QualKey::ROOT_PKG {
            return Vec::new();
        }
        let iface_only = EdgeSet::IFACE | EdgeSet::HOOK_IFACE;
        let iface_follow = EdgeSet::IFACE | EdgeSet::HOOK_IFACE | EdgeSet::CONFORM;
        let never = EdgeSet::TEST | EdgeSet::IMPORT_ALL;
        let mut incoming: BTreeMap<&DeclKey, EdgeSet> = BTreeMap::new();
        let mut stack: Vec<&DeclKey> = Vec::new();
        for root in roots {
            if let Some((key, _)) = self.defs.get_key_value(root) {
                let entry = incoming.entry(key).or_default();
                *entry |= EdgeSet::IFACE | EdgeSet::SEM;
                stack.push(key);
            }
        }
        while let Some(key) = stack.pop() {
            let into = incoming.get(key).copied().unwrap_or_default();
            let full = !iface_only.contains(into);
            let Some(deps) = self.typed_deps.get(key) else {
                continue;
            };
            for (dep, edges) in deps {
                let mut used = EdgeSet::from_bits_truncate(edges.bits() & !never.bits());
                if !full {
                    used = used.intersection(iface_follow);
                }
                if used.is_empty() {
                    continue;
                }
                let Some((dep_key, _)) = self.defs.get_key_value(dep) else {
                    continue;
                };
                let slot = incoming.entry(dep_key).or_default();
                let before = *slot;
                *slot |= used;
                if *slot != before {
                    stack.push(dep_key);
                }
            }
        }
        let mut pins: Vec<ImportPin> = incoming
            .into_iter()
            .filter_map(|(key, edges)| {
                let qual = self.qual_keys.get(key)?;
                if qual.pkg != pkg_id || edges.is_empty() {
                    return None;
                }
                let digest = self.defs.get(key)?;
                Some(ImportPin {
                    pkg_id: pkg_id.to_owned(),
                    decl_path: qual.decl_path(),
                    def_interface: digest.interface,
                    def_semantic: (!iface_only.contains(edges)).then_some(digest.semantic),
                    edges,
                })
            })
            .collect();
        pins.sort_by(|a, b| a.decl_path.cmp(&b.decl_path));
        pins
    }

    /// Computes the set of all World-1 declarations transitively reachable from `roots`.
    #[must_use]
    pub fn transitive_closure(&self, roots: &BTreeSet<DeclKey>) -> BTreeSet<DeclKey> {
        let mut visited = BTreeSet::new();
        let mut stack: Vec<DeclKey> = roots
            .iter()
            .filter(|k| self.defs.contains_key(*k))
            .cloned()
            .collect();
        while let Some(key) = stack.pop() {
            if !visited.insert(key.clone()) {
                continue;
            }
            if let Some(deps) = self.direct_deps.get(&key) {
                for dep in deps {
                    if !visited.contains(dep) {
                        stack.push(dep.clone());
                    }
                }
            }
        }
        visited
    }

    /// Computes `roots` plus every World-1 declaration that transitively depends on one of them:
    /// exactly the declarations whose transitive digest an edit to `roots` can move.
    #[must_use]
    pub fn reverse_closure(&self, roots: &BTreeSet<DeclKey>) -> BTreeSet<DeclKey> {
        let mut dependents: BTreeMap<&DeclKey, Vec<&DeclKey>> = BTreeMap::new();
        for (key, deps) in &self.direct_deps {
            for dep in deps {
                dependents.entry(dep).or_default().push(key);
            }
        }
        let mut visited: BTreeSet<DeclKey> = BTreeSet::new();
        let mut stack: Vec<&DeclKey> = roots.iter().collect();
        while let Some(key) = stack.pop() {
            if !visited.insert(key.clone()) {
                continue;
            }
            if let Some(users) = dependents.get(key) {
                stack.extend(users.iter().copied().filter(|u| !visited.contains(*u)));
            }
        }
        visited
    }
}

/// Computes the complete per-declaration Merkle-SCC [`CoreDigestTable`] for `program`.
///
/// # Panics
///
/// Panics if a digest worker panics.
#[must_use]
pub fn compute_digest_table(program: &CoreProgramData) -> CoreDigestTable {
    let known = DigestNames::new(program);
    let mut local_digests: BTreeMap<DeclKey, (ContentDigest, ContentDigest)> = BTreeMap::new();
    let mut typed_deps: BTreeMap<DeclKey, TypedDeps> = BTreeMap::new();
    let mut put = |(key, (iface, sem, deps)): (DeclKey, LocalDeclEntry)| {
        local_digests.insert(key.clone(), (iface, sem));
        typed_deps.insert(key, deps);
    };

    for s in &program.structs {
        put(STRUCT_HASHERS.entry(&s.name, s, &known));
    }
    for e in &program.enums {
        put(ENUM_HASHERS.entry(&e.name, e, &known));
    }
    for c in &program.consts {
        put(CONST_HASHERS.entry(&c.name, c, &known));
    }
    for h in &program.hooks {
        put(HOOK_HASHERS.entry(&h.name, h, &known));
    }
    for a in &program.abis {
        put(ABI_HASHERS.entry(&a.name, a, &known));
    }
    let world1_fns: Vec<&FnDecl> = program
        .fns
        .iter()
        .filter(|f| !is_synthesized_tool_fn(f))
        .collect();
    let parts = kayo_par::map_chunks(&world1_fns, 64, 4, |chunk| {
        chunk
            .iter()
            .map(|f| FN_HASHERS.entry(&f.name, f, &known))
            .collect::<Vec<_>>()
    });
    for entry in parts.into_iter().flatten() {
        put(entry);
    }
    for m in &program.mappings {
        put(MAPPING_HASHERS.entry(&m.name, m, &known));
    }
    for g in &program.grammars {
        put(GRAMMAR_HASHERS.entry(&g.name, g, &known));
    }
    for m in &program.machines {
        put(machine_entry(&m.name, m, &known));
    }
    for l in &program.laws {
        put(LAW_HASHERS.entry(&l.name, l, &known));
    }
    for g in &program.law_groups {
        put(LAW_GROUP_HASHERS.entry(&g.name, g, &known));
    }
    // A `use law_group` binding shares the `(LawGroup, name)` key with the `law_group` it
    // activates. When that group is declared in this program, its digest (members, version and
    // dependencies) is authoritative and the binding must not clobber it; the binding only fills
    // the slot for a group declared elsewhere, and the first binding of a name wins.
    let mut law_group_names: BTreeSet<&str> =
        program.law_groups.iter().map(|g| g.name.as_str()).collect();
    for u in &program.use_law_groups {
        if law_group_names.insert(u.name.as_str()) {
            put(USE_LAW_GROUP_HASHERS.entry(&u.name, u, &known));
        }
    }
    for r in &program.relations {
        put(RELATION_HASHERS.entry(&r.name, r, &known));
    }
    for r in &program.refinements {
        put(REFINEMENT_HASHERS.entry(&r.name, r, &known));
    }

    finish_digest_table(&known, &local_digests, typed_deps)
}

/// Declaration names of one program and their encoding in digests.
///
/// The loader may qualify a declaration name with its owner to keep it unique in the merged
/// program, which depends on the other loaded modules. Digests encode source spellings and package
/// identities instead, so a declaration digests identically whether its package is compiled as
/// the root or as a dependency. Only declaration and reference sites are respelled
/// ([`CanonSink::write_decl`]); literals and other strings are encoded verbatim.
struct DigestNames<'p> {
    program: &'p CoreProgramData,
    keys: BTreeSet<DeclKey>,
    renamed: std::sync::Arc<BTreeMap<String, (String, &'static [&'static str])>>,
}

impl<'p> DigestNames<'p> {
    fn new(program: &'p CoreProgramData) -> Self {
        let keys = known_decl_keys(program);
        let renamed = program
            .decl_modules
            .renamed()
            .iter()
            .map(|(canonical, source)| {
                let generated = |ns| keys.contains(&(ns, canonical.clone()));
                let suffixes: &'static [&'static str] = if generated(DeclNamespace::Grammar) {
                    GRAMMAR_SUFFIXES
                } else if generated(DeclNamespace::Mapping) {
                    MAPPING_SUFFIXES
                } else {
                    &[]
                };
                (canonical.clone(), (source.clone(), suffixes))
            })
            .collect();
        Self {
            program,
            keys,
            renamed: std::sync::Arc::new(renamed),
        }
    }

    fn spelling(&self) -> DeclSpelling {
        DeclSpelling {
            labels: BTreeMap::new(),
            renamed: std::sync::Arc::clone(&self.renamed),
        }
    }

    /// Source spelling of the declaration name `name`.
    fn source(&self, name: &str) -> String {
        self.spelling().spell(name).into_owned()
    }

    /// Structured `(package identity, module, source spelling)` label of `key`:
    /// `name@version::module::spelling` when the owning package is known, otherwise the source
    /// spelling (module-qualified when several modules declare it). `@` and `::` never occur in a
    /// source spelling, so the label is unambiguous.
    fn label(&self, key: &DeclKey) -> String {
        let source = self.source(&key.1);
        let Some(owner) = owner_of(self.program, key) else {
            return key.1.clone();
        };
        let (pkg, module) = QualKey::split_module_id(owner);
        match self.program.decl_modules.package(pkg) {
            Some(id) => format!("{}@{}::{module}::{source}", id.name, id.version),
            None if source == key.1 => key.1.clone(),
            None => format!("{owner}::{source}"),
        }
    }

    /// Spelling of declaration names while encoding `key`: source spellings, except that two
    /// declarations named by the digest that share a source spelling are encoded by their labels.
    fn spelling_for(&self, key: &DeclKey, deps: &TypedDeps) -> Option<DeclSpelling> {
        if self.renamed.is_empty() {
            return None;
        }
        let mut spelled: BTreeMap<String, BTreeMap<&str, &DeclKey>> = BTreeMap::new();
        for k in deps.keys().chain([key]) {
            spelled
                .entry(self.source(&k.1))
                .or_default()
                .entry(&k.1)
                .or_insert(k);
        }
        let mut out = self.spelling();
        out.labels = spelled
            .values()
            .filter(|names| names.len() > 1)
            .flatten()
            .map(|(name, k)| {
                let suffixes = self.renamed.get(*name).map_or(
                    match k.0 {
                        DeclNamespace::Grammar => GRAMMAR_SUFFIXES,
                        DeclNamespace::Mapping => MAPPING_SUFFIXES,
                        _ => &[],
                    },
                    |(_, suffixes)| *suffixes,
                );
                ((*name).to_owned(), (self.label(k), suffixes))
            })
            .collect();
        Some(out)
    }
}

type LocalDeclEntry = (ContentDigest, ContentDigest, TypedDeps);

struct DeclHashers<T> {
    ns: DeclNamespace,
    edge: EdgeSet,
    interface: fn(&mut CanonSink, &T),
    semantic: fn(&mut CanonSink, &T),
    deps: fn(&T, &mut DepSink<'_>),
}

impl<T> DeclHashers<T> {
    fn entry(&self, name: &str, decl: &T, known: &DigestNames<'_>) -> (DeclKey, LocalDeclEntry) {
        let key = (self.ns, name.to_owned());
        let mut sink = DepSink::new(&known.keys, self.edge);
        (self.deps)(decl, &mut sink);
        let mut deps = sink.out;
        deps.remove(&key);
        let spelling = known.spelling_for(&key, &deps).map(std::sync::Arc::new);
        let inst = match self.ns {
            DeclNamespace::Type => known.program.origins.machine_inst(name),
            _ => None,
        };
        let rules = inst.map_or(&[][..], |inst| &inst.restricted_rules);
        let iface = hash_interface(|sink| {
            if let Some(spelling) = &spelling {
                sink.spell_decls(std::sync::Arc::clone(spelling));
            }
            (self.interface)(sink, decl);
            encode_restricted_rules(sink, rules);
        });
        let sem = hash_semantic(|sink| {
            if let Some(spelling) = spelling {
                sink.spell_decls(spelling);
            }
            (self.semantic)(sink, decl);
            encode_restricted_rules(sink, rules);
        });
        (key, (iface, sem, deps))
    }
}

const STRUCT_HASHERS: DeclHashers<StructDecl> = DeclHashers {
    ns: DeclNamespace::Type,
    edge: EdgeSet::IFACE.union(EdgeSet::SEM),
    interface: encode_struct_decl,
    semantic: encode_struct_decl,
    deps: collect_struct_deps,
};
const ENUM_HASHERS: DeclHashers<EnumDecl> = DeclHashers {
    ns: DeclNamespace::Type,
    edge: EdgeSet::IFACE.union(EdgeSet::SEM),
    interface: encode_enum_decl,
    semantic: encode_enum_decl,
    deps: collect_enum_deps,
};
const CONST_HASHERS: DeclHashers<CoreConst> = DeclHashers {
    ns: DeclNamespace::Constant,
    edge: EdgeSet::SEM,
    interface: encode_const_interface,
    semantic: encode_const_semantic,
    deps: collect_const_deps,
};
const HOOK_HASHERS: DeclHashers<HookDecl> = DeclHashers {
    ns: DeclNamespace::Effect,
    edge: EdgeSet::IFACE.union(EdgeSet::SEM),
    interface: encode_hook_interface,
    semantic: encode_hook_semantic,
    deps: collect_hook_deps,
};
const FN_HASHERS: DeclHashers<FnDecl> = DeclHashers {
    ns: DeclNamespace::Value,
    edge: EdgeSet::SEM,
    interface: encode_fn_interface,
    semantic: encode_fn_semantic,
    deps: collect_fn_deps,
};
const MAPPING_HASHERS: DeclHashers<MappingDecl> = DeclHashers {
    ns: DeclNamespace::Mapping,
    edge: EdgeSet::IFACE.union(EdgeSet::SEM),
    interface: encode_mapping_interface,
    semantic: encode_mapping_semantic,
    deps: collect_mapping_deps,
};
const GRAMMAR_HASHERS: DeclHashers<CoreGrammar> = DeclHashers {
    ns: DeclNamespace::Grammar,
    edge: EdgeSet::IFACE.union(EdgeSet::SEM),
    interface: encode_grammar_interface,
    semantic: encode_grammar_semantic,
    deps: collect_grammar_deps,
};
fn machine_entry(
    name: &str,
    m: &CoreMachine,
    known: &DigestNames<'_>,
) -> (DeclKey, LocalDeclEntry) {
    let key = (DeclNamespace::Machine, name.to_owned());
    let mut sink = DepSink::new(&known.keys, EdgeSet::IFACE.union(EdgeSet::SEM));
    collect_machine_deps(m, &mut sink);
    let mut deps = sink.out;
    deps.remove(&key);
    let spelling = known.spelling_for(&key, &deps).map(std::sync::Arc::new);
    let iface = hash_interface(|sink| {
        if let Some(spelling) = &spelling {
            sink.spell_decls(std::sync::Arc::clone(spelling));
        }
        encode_machine_interface(sink, m, known.program);
    });
    let sem = hash_semantic(|sink| {
        if let Some(spelling) = spelling {
            sink.spell_decls(spelling);
        }
        encode_machine_semantic(sink, m, known.program);
    });
    (key, (iface, sem, deps))
}
const LAW_HASHERS: DeclHashers<LawDecl> = DeclHashers {
    ns: DeclNamespace::Law,
    edge: EdgeSet::SEM,
    interface: encode_law_interface,
    semantic: encode_law_semantic,
    deps: collect_law_deps,
};
const ABI_HASHERS: DeclHashers<HookDecl> = DeclHashers {
    ns: DeclNamespace::Abi,
    edge: EdgeSet::IFACE.union(EdgeSet::SEM),
    interface: encode_hook_interface,
    semantic: encode_hook_semantic,
    deps: collect_hook_deps,
};
const LAW_GROUP_HASHERS: DeclHashers<CoreLawGroup> = DeclHashers {
    ns: DeclNamespace::LawGroup,
    edge: EdgeSet::SEM,
    interface: encode_law_group_interface,
    semantic: encode_law_group_semantic,
    deps: collect_law_group_deps,
};
const USE_LAW_GROUP_HASHERS: DeclHashers<CoreUseLawGroup> = DeclHashers {
    ns: DeclNamespace::LawGroup,
    edge: EdgeSet::LAW_USE,
    interface: encode_use_law_group,
    semantic: encode_use_law_group,
    deps: |_, _| {},
};
const RELATION_HASHERS: DeclHashers<CoreRelation> = DeclHashers {
    ns: DeclNamespace::Relation,
    edge: EdgeSet::IFACE.union(EdgeSet::SEM),
    interface: encode_relation,
    semantic: encode_relation,
    deps: collect_relation_deps,
};
const REFINEMENT_HASHERS: DeclHashers<CoreRefinement> = DeclHashers {
    ns: DeclNamespace::Refinement,
    edge: EdgeSet::SEM,
    interface: encode_refinement_interface,
    semantic: encode_refinement_semantic,
    deps: collect_refinement_deps,
};

#[must_use]
pub(crate) fn is_synthesized_tool_fn(f: &FnDecl) -> bool {
    f.origin == FnOrigin::Synthesized && f.name.starts_with("__tool__")
}

fn world1_decl_count(program: &CoreProgramData) -> usize {
    program.structs.len()
        + program.enums.len()
        + program.consts.len()
        + program.hooks.len()
        + program
            .fns
            .iter()
            .filter(|f| !is_synthesized_tool_fn(f))
            .count()
        + program.mappings.len()
        + program.grammars.len()
        + program.machines.len()
        + program.laws.len()
        + program.abis.len()
        + program.law_groups.len()
        + program.use_law_groups.len()
        + program.relations.len()
        + program.refinements.len()
}

fn known_decl_keys(program: &CoreProgramData) -> BTreeSet<DeclKey> {
    fn add<'a>(
        out: &mut BTreeSet<DeclKey>,
        ns: DeclNamespace,
        names: impl Iterator<Item = &'a String>,
    ) {
        out.extend(names.map(|n| (ns, n.clone())));
    }
    let mut known = BTreeSet::new();
    add(
        &mut known,
        DeclNamespace::Type,
        program.structs.iter().map(|d| &d.name),
    );
    add(
        &mut known,
        DeclNamespace::Type,
        program.enums.iter().map(|d| &d.name),
    );
    add(
        &mut known,
        DeclNamespace::Constant,
        program.consts.iter().map(|d| &d.name),
    );
    add(
        &mut known,
        DeclNamespace::Effect,
        program.hooks.iter().map(|d| &d.name),
    );
    add(
        &mut known,
        DeclNamespace::Value,
        program
            .fns
            .iter()
            .filter(|f| !is_synthesized_tool_fn(f))
            .map(|d| &d.name),
    );
    add(
        &mut known,
        DeclNamespace::Mapping,
        program.mappings.iter().map(|d| &d.name),
    );
    add(
        &mut known,
        DeclNamespace::Grammar,
        program.grammars.iter().map(|d| &d.name),
    );
    add(
        &mut known,
        DeclNamespace::Machine,
        program.machines.iter().map(|d| &d.name),
    );
    add(
        &mut known,
        DeclNamespace::Law,
        program.laws.iter().map(|d| &d.name),
    );
    add(
        &mut known,
        DeclNamespace::Abi,
        program.abis.iter().map(|d| &d.name),
    );
    add(
        &mut known,
        DeclNamespace::LawGroup,
        program.law_groups.iter().map(|d| &d.name),
    );
    add(
        &mut known,
        DeclNamespace::LawGroup,
        program.use_law_groups.iter().map(|d| &d.name),
    );
    add(
        &mut known,
        DeclNamespace::Relation,
        program.relations.iter().map(|d| &d.name),
    );
    add(
        &mut known,
        DeclNamespace::Refinement,
        program.refinements.iter().map(|d| &d.name),
    );
    known
}

/// World-1 declarations whose content differs between `old` and `new`, paired by namespace and name.
///
/// Declarations present on only one side are reported too,
/// so an empty result means every World-1 declaration is structurally unchanged.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "one structural diff per World-1 namespace"
)]
pub fn changed_decl_keys(old: &CoreProgramData, new: &CoreProgramData) -> BTreeSet<DeclKey> {
    fn diff<T: PartialEq>(
        ns: DeclNamespace,
        old: &[T],
        new: &[T],
        name: fn(&T) -> &str,
        out: &mut BTreeSet<DeclKey>,
    ) {
        let old_by: BTreeMap<&str, &T> = old.iter().map(|d| (name(d), d)).collect();
        let new_by: BTreeMap<&str, &T> = new.iter().map(|d| (name(d), d)).collect();
        for (n, d) in &new_by {
            if old_by.get(n).is_none_or(|o| o != d) {
                out.insert((ns, (*n).to_owned()));
            }
        }
        for n in old_by.keys() {
            if !new_by.contains_key(n) {
                out.insert((ns, (*n).to_owned()));
            }
        }
    }
    let mut out = BTreeSet::new();
    diff(
        DeclNamespace::Type,
        &old.structs,
        &new.structs,
        |d| &d.name,
        &mut out,
    );
    diff(
        DeclNamespace::Type,
        &old.enums,
        &new.enums,
        |d| &d.name,
        &mut out,
    );
    diff(
        DeclNamespace::Constant,
        &old.consts,
        &new.consts,
        |d| &d.name,
        &mut out,
    );
    diff(
        DeclNamespace::Effect,
        &old.hooks,
        &new.hooks,
        |d| &d.name,
        &mut out,
    );
    let old_fns: Vec<&FnDecl> = old
        .fns
        .iter()
        .filter(|f| !is_synthesized_tool_fn(f))
        .collect();
    let new_fns: Vec<&FnDecl> = new
        .fns
        .iter()
        .filter(|f| !is_synthesized_tool_fn(f))
        .collect();
    diff(
        DeclNamespace::Value,
        &old_fns,
        &new_fns,
        |d| &d.name,
        &mut out,
    );
    diff(
        DeclNamespace::Mapping,
        &old.mappings,
        &new.mappings,
        |d| &d.name,
        &mut out,
    );
    diff(
        DeclNamespace::Grammar,
        &old.grammars,
        &new.grammars,
        |d| &d.name,
        &mut out,
    );
    diff(
        DeclNamespace::Machine,
        &old.machines,
        &new.machines,
        |d| &d.name,
        &mut out,
    );
    diff(
        DeclNamespace::Law,
        &old.laws,
        &new.laws,
        |d| &d.name,
        &mut out,
    );
    diff(
        DeclNamespace::Abi,
        &old.abis,
        &new.abis,
        |d| &d.name,
        &mut out,
    );
    diff(
        DeclNamespace::LawGroup,
        &old.law_groups,
        &new.law_groups,
        |d| &d.name,
        &mut out,
    );
    diff(
        DeclNamespace::LawGroup,
        &old.use_law_groups,
        &new.use_law_groups,
        |d| &d.name,
        &mut out,
    );
    diff(
        DeclNamespace::Relation,
        &old.relations,
        &new.relations,
        |d| &d.name,
        &mut out,
    );
    diff(
        DeclNamespace::Refinement,
        &old.refinements,
        &new.refinements,
        |d| &d.name,
        &mut out,
    );
    let (old, new) = (&old.origins.structs, &new.origins.structs);
    let moved = old.keys().chain(new.keys()).filter(|name| old.get(*name) != new.get(*name));
    out.extend(moved.map(|name| (DeclNamespace::Type, name.clone())));
    out
}

fn local_decl_entry(
    program: &CoreProgramData,
    key: &DeclKey,
    known: &DigestNames<'_>,
) -> Option<LocalDeclEntry> {
    fn find<'a, T>(decls: &'a [T], name: &str, name_of: fn(&T) -> &str) -> Option<&'a T> {
        decls.iter().find(|d| name_of(d) == name)
    }
    let name = key.1.as_str();
    let (_, entry) = match key.0 {
        DeclNamespace::Type => match find(&program.enums, name, |d| &d.name) {
            Some(e) => ENUM_HASHERS.entry(name, e, known),
            None => STRUCT_HASHERS.entry(name, find(&program.structs, name, |d| &d.name)?, known),
        },
        DeclNamespace::Constant => {
            CONST_HASHERS.entry(name, find(&program.consts, name, |d| &d.name)?, known)
        }
        DeclNamespace::Effect => {
            HOOK_HASHERS.entry(name, find(&program.hooks, name, |d| &d.name)?, known)
        }
        DeclNamespace::Value => {
            let f = program
                .fns
                .iter()
                .find(|d| !is_synthesized_tool_fn(d) && d.name == name)?;
            FN_HASHERS.entry(name, f, known)
        }
        DeclNamespace::Mapping => {
            MAPPING_HASHERS.entry(name, find(&program.mappings, name, |d| &d.name)?, known)
        }
        DeclNamespace::Grammar => {
            GRAMMAR_HASHERS.entry(name, find(&program.grammars, name, |d| &d.name)?, known)
        }
        DeclNamespace::Machine => {
            machine_entry(name, find(&program.machines, name, |d| &d.name)?, known)
        }
        DeclNamespace::Law => {
            LAW_HASHERS.entry(name, find(&program.laws, name, |d| &d.name)?, known)
        }
        DeclNamespace::Abi => {
            ABI_HASHERS.entry(name, find(&program.abis, name, |d| &d.name)?, known)
        }
        DeclNamespace::LawGroup => match find(&program.law_groups, name, |d| &d.name) {
            Some(g) => LAW_GROUP_HASHERS.entry(name, g, known),
            None => USE_LAW_GROUP_HASHERS.entry(
                name,
                find(&program.use_law_groups, name, |d| &d.name)?,
                known,
            ),
        },
        DeclNamespace::Relation => {
            RELATION_HASHERS.entry(name, find(&program.relations, name, |d| &d.name)?, known)
        }
        DeclNamespace::Refinement => {
            REFINEMENT_HASHERS.entry(name, find(&program.refinements, name, |d| &d.name)?, known)
        }
        DeclNamespace::Query | DeclNamespace::Tapes | DeclNamespace::Tokens => return None,
    };
    Some(entry)
}

/// Recomputes the digest table of `program` from `old` by rehashing only the `changed` declarations.
///
/// Unchanged declarations reuse their interface digest, semantic digest and direct dependencies from `old`;
/// the Merkle-SCC stage then reruns over the whole graph,
/// so the result equals [`compute_digest_table`] whenever this returns `Some`.
/// Returns `None`, and the caller must fall back to a full computation,
/// when the World-1 key set differs from `old`, a name is declared twice,
/// or a changed declaration's interface digest moved.
#[must_use]
pub fn compute_digest_table_delta(
    program: &CoreProgramData,
    old: &CoreDigestTable,
    changed: &BTreeSet<DeclKey>,
) -> Option<CoreDigestTable> {
    let known = DigestNames::new(program);
    if known.keys.len() != world1_decl_count(program) || !known.keys.iter().eq(old.defs.keys()) {
        return None;
    }
    let mut local_digests: BTreeMap<DeclKey, (ContentDigest, ContentDigest)> = old
        .defs
        .iter()
        .map(|(k, d)| (k.clone(), (d.interface, d.semantic)))
        .collect();
    let mut typed_deps = old.typed_deps.clone();
    for key in changed {
        let (iface, sem, deps) = local_decl_entry(program, key, &known)?;
        if local_digests
            .get(key)
            .is_none_or(|(old_iface, _)| *old_iface != iface)
        {
            return None;
        }
        local_digests.insert(key.clone(), (iface, sem));
        typed_deps.insert(key.clone(), deps);
    }
    let table = finish_digest_table(&known, &local_digests, typed_deps);
    debug_assert!(
        {
            let dependents = old.reverse_closure(changed);
            table.defs.iter().all(|(k, d)| {
                dependents.contains(k)
                    || old
                        .defs
                        .get(k)
                        .is_some_and(|o| o.transitive == d.transitive)
            })
        },
        "a transitive digest moved outside the reverse-dependency closure of the edit"
    );
    Some(table)
}

fn finish_digest_table(
    names: &DigestNames<'_>,
    local_digests: &BTreeMap<DeclKey, (ContentDigest, ContentDigest)>,
    typed_deps: BTreeMap<DeclKey, TypedDeps>,
) -> CoreDigestTable {
    let direct_deps: BTreeMap<DeclKey, BTreeSet<DeclKey>> = typed_deps
        .iter()
        .map(|(key, deps)| (key.clone(), deps.keys().cloned().collect()))
        .collect();
    let program = names.program;
    let mut keys: Vec<EncodedKey> = local_digests
        .keys()
        .map(|key| EncodedKey {
            encoded: (key.0, names.label(key)),
            key: key.clone(),
        })
        .collect();
    keys.sort();
    let key_to_idx: BTreeMap<&DeclKey, usize> = keys
        .iter()
        .enumerate()
        .map(|(idx, key)| (&key.key, idx))
        .collect();

    let n = keys.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut rev_adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    // An `IFACE`-only dependency contributes its interface digest and never its implementation.
    let mut iface_deps: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (u, key) in keys.iter().enumerate() {
        for (dep, edges) in typed_deps.get(&key.key).into_iter().flatten() {
            if let Some(&v) = key_to_idx.get(dep) {
                if *edges == EdgeSet::IFACE {
                    iface_deps[u].push(v);
                } else {
                    adj[u].push(v);
                    rev_adj[v].push(u);
                }
            }
        }
    }

    let (scc_of, sccs) = kosaraju_scc(n, &adj, &rev_adj);
    let mut scc_digest: Vec<ContentDigest> =
        vec![ContentDigest::from_bytes([0_u8; 32]); sccs.len()];
    let mut scc_rep: Vec<usize> = vec![0; sccs.len()];
    for (scc_idx, members) in sccs.iter().enumerate() {
        scc_rep[scc_idx] = members.iter().copied().min().unwrap_or(0);
    }

    // Reverse SCC order processes child (dependency) SCCs strictly before parent SCCs.
    for scc_idx in (0..sccs.len()).rev() {
        let mut members = sccs[scc_idx].clone();
        members.sort_unstable();

        let mut child_sccs: BTreeMap<&EncodedKey, ContentDigest> = BTreeMap::new();
        for &u in &members {
            for &v in &adj[u] {
                let target_scc = scc_of[v];
                if target_scc != scc_idx {
                    child_sccs.insert(&keys[scc_rep[target_scc]], scc_digest[target_scc]);
                }
            }
        }

        let interfaces: BTreeSet<usize> =
            members.iter().flat_map(|&u| &iface_deps[u]).copied().collect();
        scc_digest[scc_idx] =
            hash_scc_closure(&members, &keys, local_digests, &child_sccs, &interfaces);
    }

    let mut defs: BTreeMap<DeclKey, DefDigest> = BTreeMap::new();
    for (idx, key) in keys.iter().enumerate() {
        let (interface, semantic) = local_digests[&key.key];
        let transitive = hash_transitive_member(key, &scc_digest[scc_of[idx]]);
        defs.insert(
            key.key.clone(),
            DefDigest {
                interface,
                semantic,
                transitive,
            },
        );
    }

    let world1_digest = hash_world1_program(&keys, &defs);

    let qual_keys = defs
        .keys()
        .filter_map(|key| Some((key.clone(), qual_key_of(names, key)?)))
        .collect();

    CoreDigestTable {
        defs,
        direct_deps,
        typed_deps,
        qual_keys,
        synthesized_fns: program
            .fns
            .iter()
            .filter(|f| {
                f.origin == crate::lang::core_ir::FnOrigin::Synthesized
                    && !is_synthesized_tool_fn(f)
            })
            .map(|f| f.name.clone())
            .collect(),
        world1_digest,
    }
}

/// Declaration key with its load-independent digest encoding, ordered by that encoding.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct EncodedKey {
    encoded: DeclKey,
    key: DeclKey,
}

/// Owning module of `key`; synthesized `mapping` callables inherit the module of their mapping.
///
/// A program elaborated from a single source string is the module `main`. In a loaded program an
/// unowned declaration has no owner at all, which [`verify_owned`] refuses at seal.
fn owner_of<'p>(program: &'p CoreProgramData, key: &DeclKey) -> Option<&'p str> {
    if !program.decl_modules.is_tracked() {
        return Some("main");
    }
    program
        .decl_modules
        .get(key.0, &key.1)
        .or_else(|| {
            if key.0 != DeclNamespace::Value {
                return None;
            }
            program
                .fns
                .iter()
                .find(|f| f.name == key.1)
                .and_then(|f| match &f.origin {
                    crate::lang::core_ir::FnOrigin::Mapping { mapping, .. } => {
                        program.decl_modules.get(DeclNamespace::Mapping, mapping)
                    }
                    crate::lang::core_ir::FnOrigin::Source
                    | crate::lang::core_ir::FnOrigin::Synthesized => None,
                })
        })
        .map(String::as_str)
}

/// Refuses a loaded program with a declaration no module owns: its provenance, and with it its
/// import pins, would be unknown.
///
/// # Errors
/// Returns an `invalid-core` refusal naming the first unowned declaration.
pub(crate) fn verify_owned(program: &CoreProgramData) -> Result<(), crate::lang::LangError> {
    match known_decl_keys(program)
        .iter()
        .find(|key| owner_of(program, key).is_none())
    {
        None => Ok(()),
        Some((ns, name)) => Err(crate::lang::LangError::refusal(
            "invalid-core",
            crate::lang::Span::default(),
            format!("{ns:?} declaration `{name}` is owned by no loaded module"),
        )),
    }
}

/// Provenance of `key`, under its source spelling; `None` when no loaded module owns it.
fn qual_key_of(names: &DigestNames<'_>, key: &DeclKey) -> Option<QualKey> {
    let owner = owner_of(names.program, key)?;
    let source = names.source(&key.1);
    Some(QualKey::from_module_id(owner, &(key.0, source)))
}

#[inline(never)]
fn hash_scc_closure(
    members: &[usize],
    keys: &[EncodedKey],
    local_digests: &BTreeMap<DeclKey, (ContentDigest, ContentDigest)>,
    child_sccs: &BTreeMap<&EncodedKey, ContentDigest>,
    interfaces: &BTreeSet<usize>,
) -> ContentDigest {
    let mut sink = CanonSink::with_version(DOMAIN_SCC_CLOSURE, CANON_CORE_VERSION);
    sink.write_usize(members.len());
    for &u in members {
        let key = &keys[u];
        key.encoded.canon_encode(&mut sink);
        let (_, sem) = local_digests[&key.key];
        sink.write_digest(&sem);
    }
    sink.write_usize(child_sccs.len());
    for (child_key, child_hash) in child_sccs {
        child_key.encoded.canon_encode(&mut sink);
        sink.write_digest(child_hash);
    }
    sink.write_usize(interfaces.len());
    for &v in interfaces {
        let key = &keys[v];
        key.encoded.canon_encode(&mut sink);
        let (iface, _) = local_digests[&key.key];
        sink.write_digest(&iface);
    }
    sink.finish()
}

#[inline(never)]
fn hash_transitive_member(key: &EncodedKey, scc_hash: &ContentDigest) -> ContentDigest {
    let mut member_sink = CanonSink::with_version(DOMAIN_TRANSITIVE_MEMBER, CANON_CORE_VERSION);
    key.encoded.canon_encode(&mut member_sink);
    member_sink.write_digest(scc_hash);
    member_sink.finish()
}

#[inline(never)]
fn hash_world1_program(keys: &[EncodedKey], defs: &BTreeMap<DeclKey, DefDigest>) -> ContentDigest {
    let mut world1_sink = CanonSink::with_version(DOMAIN_WORLD1_PROGRAM, CANON_CORE_VERSION);
    world1_sink.write_usize(keys.len());
    for key in keys {
        key.encoded.canon_encode(&mut world1_sink);
        world1_sink.write_digest(&defs[&key.key].transitive);
    }
    world1_sink.finish()
}

/// Computes the deterministic, alpha-invariant, order-independent World-1 [`ContentDigest`] of
/// `program`.
#[must_use]
pub fn canon_core_world1(program: &CoreProgram) -> ContentDigest {
    compute_digest_table(program).world1_digest
}

/// Computes the deterministic, span-free, alpha-invariant [`ContentDigest`] of a [`CoreGrammar`].
#[must_use]
pub fn canon_core_grammar(grammar: &CoreGrammar) -> ContentDigest {
    let mut sink = CanonSink::with_version(DOMAIN_CORE_GRAMMAR, CANON_CORE_VERSION);
    encode_grammar_semantic(&mut sink, grammar);
    sink.finish()
}

/// Computes the deterministic, span-free, alpha-invariant [`ContentDigest`] of a World-2
/// [`TestDecl`].
#[must_use]
pub fn canon_core_test(test: &TestDecl) -> ContentDigest {
    let mut sink = CanonSink::with_version(DOMAIN_CORE_TEST, CANON_CORE_VERSION);
    let TestDecl {
        name,
        hook_binds,
        body,
    } = test;
    let ty_params = TypeParamRenamer::default();
    let mut renamer = AlphaRenamer::default();
    sink.write_str(name);
    encode_hook_binds(&mut sink, hook_binds, &ty_params, &mut renamer);
    encode_expr(&mut sink, body, &ty_params, &mut renamer);
    sink.finish()
}

/// Computes the deterministic, span-free, alpha-invariant [`ContentDigest`] of a World-2
/// [`QueryDecl`].
#[must_use]
pub fn canon_core_query(query: &QueryDecl) -> ContentDigest {
    let mut sink = CanonSink::with_version(DOMAIN_CORE_QUERY, CANON_CORE_VERSION);
    let QueryDecl {
        name,
        params,
        ret_ty,
        body,
        type_refs: _,
    } = query;
    let ty_params = TypeParamRenamer::default();
    let mut renamer = AlphaRenamer::default();
    sink.write_str(name);
    sink.write_usize(params.len());
    for p in params {
        let canon_id = renamer.bind_id(p.id);
        sink.write_u32(canon_id);
        encode_type_expr(&mut sink, &p.ty, &ty_params);
    }
    encode_type_expr(&mut sink, ret_ty, &ty_params);
    encode_expr(&mut sink, body, &ty_params, &mut renamer);
    sink.finish()
}

/// Computes the canonical module content digest from module identity, imported module digests,
/// and the sorted [`DefDigest::transitive`] entries owned by the module.
#[must_use]
pub(crate) fn canon_module_digest(
    module_id: &str,
    import_digests: &[(&str, &str)],
    owned_defs: &[(DeclKey, ContentDigest)],
) -> ContentDigest {
    let mut sink = CanonSink::with_version(DOMAIN_CORE_MODULE, CANON_CORE_VERSION);
    sink.write_str(module_id);
    sink.write_usize(import_digests.len());
    for (imp_id, imp_digest) in import_digests {
        sink.write_str(imp_id);
        sink.write_str(imp_digest);
    }
    sink.write_usize(owned_defs.len());
    for (key, digest) in owned_defs {
        key.canon_encode(&mut sink);
        sink.write_digest(digest);
    }
    sink.finish()
}

/// Collects the queries, laws and World-1 roots reachable through test bodies and hook bindings.
/// Include query and law names in the filter to follow their outgoing references.
#[must_use]
pub fn collect_observer_refs<'a>(
    core: &CoreProgram,
    tests: impl IntoIterator<Item = &'a TestDecl>,
    known: &BTreeSet<DeclKey>,
) -> BTreeSet<DeclKey> {
    let mut pending = BTreeSet::new();
    for test in tests {
        pending.extend(collect_test_direct_refs(test, known));
    }
    let mut seen = BTreeSet::new();
    while let Some(key) = pending.pop_first() {
        if seen.contains(&key) {
            continue;
        }
        match key.0 {
            DeclNamespace::Query => {
                if let Some(query) = core.queries.iter().find(|q| q.name == key.1) {
                    pending.extend(collect_query_direct_refs(query, known));
                }
            }
            DeclNamespace::Law => {
                if let Some(law) = core.laws.iter().find(|l| l.name == key.1) {
                    let mut sink = DepSink::new(known, EdgeSet::TEST);
                    collect_law_deps(law, &mut sink);
                    pending.extend(sink.into_keys());
                }
            }
            _ => {}
        }
        seen.insert(key);
    }
    seen
}

/// Collects direct declaration references from a World-2 [`TestDecl`] filtered to `known_keys`.
#[must_use]
pub fn collect_test_direct_refs(
    test: &TestDecl,
    known_keys: &BTreeSet<DeclKey>,
) -> BTreeSet<DeclKey> {
    let mut deps = DepSink::new(known_keys, EdgeSet::TEST);
    let TestDecl {
        name: _,
        hook_binds,
        body,
    } = test;
    collect_hook_binds_deps(hook_binds, &mut deps);
    collect_expr_deps(body, &mut deps);
    deps.into_keys()
}

/// Collects direct declaration references from a World-2 [`QueryDecl`] filtered to `known_keys`.
#[must_use]
pub fn collect_query_direct_refs(
    query: &QueryDecl,
    known_keys: &BTreeSet<DeclKey>,
) -> BTreeSet<DeclKey> {
    let mut deps = DepSink::new(known_keys, EdgeSet::TEST);
    let QueryDecl {
        name: _,
        params,
        ret_ty,
        body,
        type_refs: _,
    } = query;
    for p in params {
        collect_type_expr_deps(&p.ty, &mut deps);
    }
    collect_type_expr_deps(ret_ty, &mut deps);
    collect_expr_deps(body, &mut deps);
    deps.into_keys()
}

#[inline(never)]
fn hash_interface(f: impl FnOnce(&mut CanonSink)) -> ContentDigest {
    let mut sink = CanonSink::with_version(DOMAIN_DECL_INTERFACE, CANON_CORE_VERSION);
    f(&mut sink);
    sink.finish()
}

#[inline(never)]
fn hash_semantic(f: impl FnOnce(&mut CanonSink)) -> ContentDigest {
    let mut sink = CanonSink::with_version(DOMAIN_DECL_SEMANTIC, CANON_CORE_VERSION);
    f(&mut sink);
    sink.finish()
}

/// Iterative Kosaraju SCC returning `(scc_of_node, sccs)` where edges between distinct SCCs go
/// strictly from lower SCC indices to higher SCC indices (`u -> v` implies `scc_of[u] < scc_of[v]`).
fn kosaraju_scc(
    n: usize,
    adj: &[Vec<usize>],
    rev_adj: &[Vec<usize>],
) -> (Vec<usize>, Vec<Vec<usize>>) {
    let mut visited = vec![false; n];
    let mut order = Vec::with_capacity(n);

    for start in 0..n {
        if visited[start] {
            continue;
        }
        let mut stack: Vec<(usize, usize)> = vec![(start, 0)];
        visited[start] = true;
        while let Some((u, next_i)) = stack.last_mut() {
            let u_node = *u;
            if *next_i < adj[u_node].len() {
                let v = adj[u_node][*next_i];
                *next_i += 1;
                if !visited[v] {
                    visited[v] = true;
                    stack.push((v, 0));
                }
            } else {
                stack.pop();
                order.push(u_node);
            }
        }
    }

    let mut scc_of = vec![usize::MAX; n];
    let mut sccs = Vec::new();
    for &root in order.iter().rev() {
        if scc_of[root] != usize::MAX {
            continue;
        }
        let scc_idx = sccs.len();
        let mut comp = Vec::new();
        let mut stack = vec![root];
        scc_of[root] = scc_idx;
        while let Some(u) = stack.pop() {
            comp.push(u);
            for &v in &rev_adj[u] {
                if scc_of[v] == usize::MAX {
                    scc_of[v] = scc_idx;
                    stack.push(v);
                }
            }
        }
        sccs.push(comp);
    }

    (scc_of, sccs)
}

#[derive(Default)]
struct AlphaRenamer {
    map: BTreeMap<u32, u32>,
    next: u32,
}

impl AlphaRenamer {
    fn bind_id(&mut self, raw: u32) -> u32 {
        if let Some(&existing) = self.map.get(&raw) {
            return existing;
        }
        let assigned = self.fresh();
        self.map.insert(raw, assigned);
        assigned
    }

    /// Canonical id for a binder with no raw `VarId`; never aliases any other binder.
    const fn fresh(&mut self) -> u32 {
        let assigned = self.next;
        self.next = self.next.saturating_add(1);
        assigned
    }

    fn ref_id(&mut self, raw: u32) -> u32 {
        self.bind_id(raw)
    }
}

#[derive(Default)]
struct NameRenamer {
    map: BTreeMap<String, u32>,
    next: u32,
}

impl NameRenamer {
    fn bind_or_ref(&mut self, name: &str) -> u32 {
        if let Some(&existing) = self.map.get(name) {
            return existing;
        }
        let assigned = self.next;
        self.next = self.next.saturating_add(1);
        self.map.insert(name.to_owned(), assigned);
        assigned
    }
}

#[derive(Default)]
struct TypeParamRenamer {
    map: BTreeMap<String, u32>,
}

impl TypeParamRenamer {
    fn from_params(params: &[String]) -> Self {
        let mut map = BTreeMap::new();
        for (idx, p) in params.iter().enumerate() {
            let id = u32::try_from(idx).unwrap_or(u32::MAX);
            map.insert(p.clone(), id);
        }
        Self { map }
    }

    fn lookup(&self, name: &str) -> Option<u32> {
        self.map.get(name).copied()
    }
}

// ---------------------------------------------------------------------------
// Exhaustive Core-IR encoders
// ---------------------------------------------------------------------------

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_int_width(sink: &mut CanonSink, w: IntWidth) {
    let tag = match w {
        IntWidth::U8 => 1,
        IntWidth::U16 => 2,
        IntWidth::U32 => 3,
        IntWidth::U64 => 4,
        IntWidth::I64 => 5,
        IntWidth::U256 => 6,
        IntWidth::Int => 7,
    };
    sink.write_tag(tag);
}

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_float_width(sink: &mut CanonSink, width: crate::lang::core_ir::FloatWidth) {
    let tag = match width {
        crate::lang::core_ir::FloatWidth::F32 => 1,
        crate::lang::core_ir::FloatWidth::F64 => 2,
    };
    sink.write_tag(tag);
}

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_binary_mode(sink: &mut CanonSink, mode: BinaryMode) {
    match mode {
        BinaryMode::Logical => sink.write_tag(1),
        BinaryMode::Comparison => sink.write_tag(2),
        BinaryMode::Numeric(w) => {
            sink.write_tag(3);
            encode_int_width(sink, w);
        }
        BinaryMode::Concat => sink.write_tag(4),
        BinaryMode::Float(w) => {
            sink.write_tag(5);
            encode_float_width(sink, w);
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_try_kind(sink: &mut CanonSink, kind: TryKind) {
    let tag = match kind {
        TryKind::Option => 1,
        TryKind::Result => 2,
    };
    sink.write_tag(tag);
}

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_ctor_owner(sink: &mut CanonSink, owner: CtorOwner) {
    let tag = match owner {
        CtorOwner::Enum => 1,
        CtorOwner::MachineState => 2,
    };
    sink.write_tag(tag);
}

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_fn_origin(sink: &mut CanonSink, origin: &FnOrigin) {
    match origin {
        FnOrigin::Source => sink.write_tag(1),
        FnOrigin::Mapping { mapping, dir } => {
            sink.write_tag(2);
            sink.write_decl(mapping);
            sink.write_str(dir.suffix());
        }
        FnOrigin::Synthesized => sink.write_tag(3),
    }
}

/// Encodes the resolved target of a `Call`; evaluators dispatch on it, not on `callee`.
#[deny(clippy::wildcard_enum_match_arm)]
fn encode_callee_target(sink: &mut CanonSink, target: &CalleeTarget) {
    match target {
        CalleeTarget::Fn(name) => {
            sink.write_tag(1);
            sink.write_decl(name);
        }
        CalleeTarget::Query(name) => {
            sink.write_tag(2);
            sink.write_decl(name);
        }
        CalleeTarget::Law(name) => {
            sink.write_tag(3);
            sink.write_decl(name);
        }
        CalleeTarget::Grammar { grammar, op } => {
            sink.write_tag(4);
            sink.write_decl(grammar);
            sink.write_str(op.suffix());
        }
        CalleeTarget::Mapping { mapping, dir } => {
            sink.write_tag(5);
            sink.write_decl(mapping);
            sink.write_str(dir.suffix());
        }
        CalleeTarget::Builtin(op) => {
            sink.write_tag(6);
            encode_builtin_op(sink, *op);
        }
    }
}

/// Encodes the resolved target of a `QualCall`; evaluators dispatch on it, not on `ns`/`op`.
#[deny(clippy::wildcard_enum_match_arm)]
fn encode_qual_target(sink: &mut CanonSink, target: &QualTarget) {
    match target {
        QualTarget::Builtin(op) => {
            sink.write_tag(1);
            encode_builtin_op(sink, *op);
        }
        QualTarget::Hook { effect, op } => {
            sink.write_tag(2);
            sink.write_decl(effect);
            sink.write_str(op);
        }
        QualTarget::Ctor {
            enum_name,
            owner,
            variant,
        } => {
            sink.write_tag(3);
            sink.write_decl(enum_name);
            encode_ctor_owner(sink, *owner);
            sink.write_str(variant);
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive BuiltinOp canonical encoder"
)]
fn encode_builtin_op(sink: &mut CanonSink, op: BuiltinOp) {
    match op {
        BuiltinOp::MapEmpty => sink.write_tag(1),
        BuiltinOp::MapInsert => sink.write_tag(2),
        BuiltinOp::MapGet => sink.write_tag(3),
        BuiltinOp::MapGetOr => sink.write_tag(4),
        BuiltinOp::MapContains => sink.write_tag(5),
        BuiltinOp::MapRemove => sink.write_tag(6),
        BuiltinOp::MapEntries => sink.write_tag(7),
        BuiltinOp::SetEmpty => sink.write_tag(8),
        BuiltinOp::SetInsert => sink.write_tag(9),
        BuiltinOp::SetContains => sink.write_tag(10),
        BuiltinOp::ListLen => sink.write_tag(11),
        BuiltinOp::ListPush => sink.write_tag(12),
        BuiltinOp::ListGet => sink.write_tag(13),
        BuiltinOp::ListGetOr => sink.write_tag(14),
        BuiltinOp::ListSet => sink.write_tag(15),
        BuiltinOp::ListTake => sink.write_tag(16),
        BuiltinOp::ListDrop => sink.write_tag(17),
        BuiltinOp::ListReverse => sink.write_tag(18),
        BuiltinOp::ListConcat => sink.write_tag(19),
        BuiltinOp::StrLen => sink.write_tag(20),
        BuiltinOp::StrConcat => sink.write_tag(21),
        BuiltinOp::StrStartsWith => sink.write_tag(22),
        BuiltinOp::StrEndsWith => sink.write_tag(23),
        BuiltinOp::StrStripPrefix => sink.write_tag(24),
        BuiltinOp::StrStripSuffix => sink.write_tag(25),
        BuiltinOp::StrSlice => sink.write_tag(26),
        BuiltinOp::StrByteAt => sink.write_tag(27),
        BuiltinOp::StrUnescapeLit => sink.write_tag(28),
        BuiltinOp::BytesEmpty => sink.write_tag(29),
        BuiltinOp::BytesFromU8 => sink.write_tag(30),
        BuiltinOp::BytesFromList => sink.write_tag(31),
        BuiltinOp::BytesZeros => sink.write_tag(32),
        BuiltinOp::BytesLen => sink.write_tag(33),
        BuiltinOp::BytesGet => sink.write_tag(34),
        BuiltinOp::BytesGetOr => sink.write_tag(35),
        BuiltinOp::BytesSlice => sink.write_tag(36),
        BuiltinOp::BytesConcat => sink.write_tag(37),
        BuiltinOp::BytesToU256Be => sink.write_tag(38),
        BuiltinOp::BytesFromU256Be => sink.write_tag(39),
        BuiltinOp::U256ToHex => sink.write_tag(40),
        BuiltinOp::U256FromHex => sink.write_tag(41),
        BuiltinOp::IntWrappingAdd(w) => {
            sink.write_tag(42);
            encode_int_width(sink, w);
        }
        BuiltinOp::IntWrappingSub(w) => {
            sink.write_tag(43);
            encode_int_width(sink, w);
        }
        BuiltinOp::IntWrappingMul(w) => {
            sink.write_tag(44);
            encode_int_width(sink, w);
        }
        BuiltinOp::IntCheckedAdd(w) => {
            sink.write_tag(45);
            encode_int_width(sink, w);
        }
        BuiltinOp::IntCheckedSub(w) => {
            sink.write_tag(46);
            encode_int_width(sink, w);
        }
        BuiltinOp::IntCheckedMul(w) => {
            sink.write_tag(47);
            encode_int_width(sink, w);
        }
        BuiltinOp::IntCheckedDiv(w) => {
            sink.write_tag(48);
            encode_int_width(sink, w);
        }
        BuiltinOp::IntCheckedRem(w) => {
            sink.write_tag(49);
            encode_int_width(sink, w);
        }
        BuiltinOp::IntTruncDiv(w) => {
            sink.write_tag(50);
            encode_int_width(sink, w);
        }
        BuiltinOp::IntTruncRem(w) => {
            sink.write_tag(51);
            encode_int_width(sink, w);
        }
        BuiltinOp::IntSaturatingAdd(w) => {
            sink.write_tag(52);
            encode_int_width(sink, w);
        }
        BuiltinOp::IntSaturatingSub(w) => {
            sink.write_tag(53);
            encode_int_width(sink, w);
        }
        BuiltinOp::IntSaturatingMul(w) => {
            sink.write_tag(54);
            encode_int_width(sink, w);
        }
        BuiltinOp::IntToStr(w) => {
            sink.write_tag(55);
            encode_int_width(sink, w);
        }
        BuiltinOp::IntCast(src, dst) => {
            sink.write_tag(56);
            encode_int_width(sink, src);
            encode_int_width(sink, dst);
        }
        BuiltinOp::SpanOf => sink.write_tag(57),
        BuiltinOp::FloatFromBits(w) => {
            sink.write_tag(58);
            encode_float_width(sink, w);
        }
        BuiltinOp::FloatToBits(w) => {
            sink.write_tag(59);
            encode_float_width(sink, w);
        }
        BuiltinOp::FloatIsNaN(w) => {
            sink.write_tag(60);
            encode_float_width(sink, w);
        }
        BuiltinOp::FloatIsInfinite(w) => {
            sink.write_tag(61);
            encode_float_width(sink, w);
        }
        BuiltinOp::FloatNeg(w) => {
            sink.write_tag(62);
            encode_float_width(sink, w);
        }
        BuiltinOp::FloatAbs(w) => {
            sink.write_tag(63);
            encode_float_width(sink, w);
        }
        BuiltinOp::FloatAdd(w) => {
            sink.write_tag(64);
            encode_float_width(sink, w);
        }
        BuiltinOp::FloatSub(w) => {
            sink.write_tag(65);
            encode_float_width(sink, w);
        }
        BuiltinOp::FloatMul(w) => {
            sink.write_tag(66);
            encode_float_width(sink, w);
        }
        BuiltinOp::FloatDiv(w) => {
            sink.write_tag(67);
            encode_float_width(sink, w);
        }
        BuiltinOp::FloatRem(w) => {
            sink.write_tag(68);
            encode_float_width(sink, w);
        }
        BuiltinOp::FloatSqrt(w) => {
            sink.write_tag(69);
            encode_float_width(sink, w);
        }
        BuiltinOp::FloatIeeeEq(w) => {
            sink.write_tag(70);
            encode_float_width(sink, w);
        }
        BuiltinOp::FloatIeeeLt(w) => {
            sink.write_tag(71);
            encode_float_width(sink, w);
        }
        BuiltinOp::FloatIeeeLe(w) => {
            sink.write_tag(72);
            encode_float_width(sink, w);
        }
        BuiltinOp::FloatIeeeGt(w) => {
            sink.write_tag(73);
            encode_float_width(sink, w);
        }
        BuiltinOp::FloatIeeeGe(w) => {
            sink.write_tag(74);
            encode_float_width(sink, w);
        }
        BuiltinOp::FloatCast(src, dst) => {
            sink.write_tag(75);
            encode_float_width(sink, src);
            encode_float_width(sink, dst);
        }
        BuiltinOp::IntClz(w) => encode_tagged_width(sink, 76, w),
        BuiltinOp::IntCtz(w) => encode_tagged_width(sink, 77, w),
        BuiltinOp::IntPopcnt(w) => encode_tagged_width(sink, 78, w),
        BuiltinOp::IntRotl(w) => encode_tagged_width(sink, 79, w),
        BuiltinOp::IntRotr(w) => encode_tagged_width(sink, 80, w),
        BuiltinOp::IntLtS(w) => encode_tagged_width(sink, 81, w),
        BuiltinOp::IntLeS(w) => encode_tagged_width(sink, 82, w),
        BuiltinOp::IntGtS(w) => encode_tagged_width(sink, 83, w),
        BuiltinOp::IntGeS(w) => encode_tagged_width(sink, 84, w),
        BuiltinOp::IntDivS(w) => encode_tagged_width(sink, 85, w),
        BuiltinOp::IntRemS(w) => encode_tagged_width(sink, 86, w),
        BuiltinOp::IntCheckedDivS(w) => encode_tagged_width(sink, 87, w),
        BuiltinOp::IntCheckedRemS(w) => encode_tagged_width(sink, 88, w),
        BuiltinOp::IntShrSMasked(w) => encode_tagged_width(sink, 89, w),
        BuiltinOp::IntShrSSat(w) => encode_tagged_width(sink, 90, w),
        BuiltinOp::IntSext(w) => encode_tagged_width(sink, 91, w),
        BuiltinOp::SyntaxArenaRoot => sink.write_tag(92),
        BuiltinOp::SyntaxArenaNodeCount => sink.write_tag(93),
        BuiltinOp::SyntaxArenaNodeKind => sink.write_tag(94),
        BuiltinOp::SyntaxArenaNodeIsLeaf => sink.write_tag(95),
        BuiltinOp::SyntaxArenaNodeSpan => sink.write_tag(96),
        BuiltinOp::SyntaxArenaChildren => sink.write_tag(97),
        BuiltinOp::SyntaxArenaChildCount => sink.write_tag(98),
        BuiltinOp::SyntaxArenaChildAt => sink.write_tag(99),
        BuiltinOp::SyntaxArenaLeafText => sink.write_tag(100),
        BuiltinOp::SyntaxArenaSource => sink.write_tag(101),
    }
}

fn encode_tagged_width(sink: &mut CanonSink, tag: u8, w: IntWidth) {
    sink.write_tag(tag);
    encode_int_width(sink, w);
}

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_type_expr(sink: &mut CanonSink, ty: &TypeExpr, ty_params: &TypeParamRenamer) {
    match ty {
        TypeExpr::Unit => sink.write_tag(1),
        TypeExpr::Bool => sink.write_tag(2),
        TypeExpr::U8 => sink.write_tag(3),
        TypeExpr::U16 => sink.write_tag(4),
        TypeExpr::U32 => sink.write_tag(5),
        TypeExpr::U64 => sink.write_tag(6),
        TypeExpr::I64 => sink.write_tag(7),
        TypeExpr::U256 => sink.write_tag(8),
        TypeExpr::F32 => sink.write_tag(22),
        TypeExpr::F64 => sink.write_tag(23),
        TypeExpr::Int => sink.write_tag(9),
        TypeExpr::Str => sink.write_tag(10),
        TypeExpr::Bytes => sink.write_tag(11),
        TypeExpr::Option(inner) => {
            sink.write_tag(12);
            encode_type_expr(sink, inner, ty_params);
        }
        TypeExpr::Result(ok, err) => {
            sink.write_tag(13);
            encode_type_expr(sink, ok, ty_params);
            encode_type_expr(sink, err, ty_params);
        }
        TypeExpr::List(inner) => {
            sink.write_tag(14);
            encode_type_expr(sink, inner, ty_params);
        }
        TypeExpr::Trace(inner) => {
            sink.write_tag(15);
            encode_type_expr(sink, inner, ty_params);
        }
        TypeExpr::Map(k, v) => {
            sink.write_tag(16);
            encode_type_expr(sink, k, ty_params);
            encode_type_expr(sink, v, ty_params);
        }
        TypeExpr::Set(inner) => {
            sink.write_tag(17);
            encode_type_expr(sink, inner, ty_params);
        }
        TypeExpr::Pool(inner) => {
            sink.write_tag(18);
            encode_type_expr(sink, inner, ty_params);
        }
        TypeExpr::Tuple(a, b, is_tail) => {
            sink.write_tag(19);
            encode_type_expr(sink, a, ty_params);
            encode_type_expr(sink, b, ty_params);
            sink.write_bool(*is_tail);
        }
        TypeExpr::Named(name, args) => {
            if args.is_empty()
                && let Some(param_idx) = ty_params.lookup(name)
            {
                sink.write_tag(20);
                sink.write_u32(param_idx);
            } else {
                sink.write_tag(21);
                sink.write_decl(name);
                sink.write_usize(args.len());
                for arg in args {
                    encode_type_expr(sink, arg, ty_params);
                }
            }
        }
        TypeExpr::ConstNat(expr) => encode_const_nat_expr(sink, expr, ty_params),
        TypeExpr::MachineStates(machine, states) => {
            sink.write_tag(if states.in_args().is_empty() { 25 } else { 26 });
            encode_type_expr(sink, machine, ty_params);
            encode_admitted_states(sink, states);
        }
    }
}

/// Encodes a canonical [`ConstNatExpr`] with const generic parameters alpha-renamed to their
/// positional index; terms are re-sorted by renamed key so the encoding is alpha-invariant.
fn encode_const_nat_expr(sink: &mut CanonSink, expr: &ConstNatExpr, ty_params: &TypeParamRenamer) {
    sink.write_tag(24);
    sink.write_i128(i128::from(expr.constant()));
    let terms: BTreeMap<Result<u32, &str>, i64> = expr
        .terms()
        .iter()
        .map(|(name, coeff)| (ty_params.lookup(name).ok_or(String::as_str(name)), *coeff))
        .collect();
    sink.write_usize(terms.len());
    for (key, coeff) in terms {
        match key {
            Ok(param_idx) => {
                sink.write_tag(0);
                sink.write_u32(param_idx);
            }
            Err(name) => {
                sink.write_tag(1);
                sink.write_decl(name);
            }
        }
        sink.write_i128(i128::from(coeff));
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_core_ty(sink: &mut CanonSink, ty: &CoreTy, ty_params: &TypeParamRenamer) {
    match ty {
        CoreTy::Unit => sink.write_tag(1),
        CoreTy::Bool => sink.write_tag(2),
        CoreTy::Str => sink.write_tag(3),
        CoreTy::Bytes => sink.write_tag(4),
        CoreTy::Int(w) => {
            sink.write_tag(5);
            encode_int_width(sink, *w);
        }
        CoreTy::Float(w) => {
            sink.write_tag(20);
            encode_float_width(sink, *w);
        }
        CoreTy::Pair(a, b) => {
            sink.write_tag(6);
            encode_core_ty(sink, a, ty_params);
            encode_core_ty(sink, b, ty_params);
        }
        CoreTy::List(inner) => {
            sink.write_tag(7);
            encode_core_ty(sink, inner, ty_params);
        }
        CoreTy::Option(inner) => {
            sink.write_tag(8);
            encode_core_ty(sink, inner, ty_params);
        }
        CoreTy::Result(ok, err) => {
            sink.write_tag(9);
            encode_core_ty(sink, ok, ty_params);
            encode_core_ty(sink, err, ty_params);
        }
        CoreTy::Map(k, v) => {
            sink.write_tag(10);
            encode_core_ty(sink, k, ty_params);
            encode_core_ty(sink, v, ty_params);
        }
        CoreTy::Set(inner) => {
            sink.write_tag(11);
            encode_core_ty(sink, inner, ty_params);
        }
        CoreTy::Struct(name, args) => {
            sink.write_tag(12);
            sink.write_decl(name);
            sink.write_usize(args.len());
            for arg in args {
                encode_core_ty(sink, arg, ty_params);
            }
        }
        CoreTy::Enum(name, args) => {
            sink.write_tag(13);
            sink.write_decl(name);
            sink.write_usize(args.len());
            for arg in args {
                encode_core_ty(sink, arg, ty_params);
            }
        }
        CoreTy::MachineState(m) => {
            sink.write_tag(14);
            encode_machine_ref(sink, m, ty_params);
        }
        CoreTy::Trace(m) => {
            sink.write_tag(15);
            encode_machine_ref(sink, m, ty_params);
        }
        CoreTy::Step(m) => {
            sink.write_tag(16);
            encode_machine_ref(sink, m, ty_params);
        }
        CoreTy::Tapes(m) => {
            sink.write_tag(17);
            encode_machine_ref(sink, m, ty_params);
        }
        CoreTy::TypeParam(name) => {
            sink.write_tag(18);
            if let Some(idx) = ty_params.lookup(name) {
                sink.write_tag(1);
                sink.write_u32(idx);
            } else {
                sink.write_tag(0);
                sink.write_str(name);
            }
        }
        CoreTy::Nat(expr) => {
            sink.write_tag(19);
            encode_const_nat_expr(sink, expr, ty_params);
        }
    }
}

fn encode_machine_ref(sink: &mut CanonSink, m: &MachineRef, ty_params: &TypeParamRenamer) {
    let MachineRef { name, args, states } = m;
    sink.write_decl(name);
    encode_generic_args(sink, args, ty_params);
    match states {
        Some(states) => {
            sink.write_tag(1);
            sink.write_usize(states.len());
            for state in states {
                sink.write_str(state);
            }
        }
        None => sink.write_tag(0),
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_generic_args(sink: &mut CanonSink, args: &[CoreGenericArg], ty_params: &TypeParamRenamer) {
    sink.write_usize(args.len());
    for arg in args {
        match arg {
            CoreGenericArg::Type(ty) => {
                sink.write_tag(0);
                encode_core_ty(sink, ty, ty_params);
            }
            CoreGenericArg::Nat(expr) => {
                sink.write_tag(1);
                encode_const_nat_expr(sink, expr, ty_params);
            }
        }
    }
}

fn encode_admitted_states(sink: &mut CanonSink, states: &AdmittedStates) {
    let set = |sink: &mut CanonSink, states: &BTreeSet<String>| {
        sink.write_usize(states.len());
        for state in states {
            sink.write_str(state);
        }
    };
    set(sink, states);
    if states.in_args().is_empty() {
        return;
    }
    sink.write_usize(states.in_args().len());
    for (path, states) in states.in_args() {
        encode_path(sink, path);
        set(sink, states);
    }
}

fn encode_path(sink: &mut CanonSink, path: &[usize]) {
    sink.write_usize(path.len());
    for i in path {
        sink.write_usize(*i);
    }
}

/// Appended only for a machine with a state set in the signature of a rule, so other declarations
/// keep their digests.
fn encode_restricted_rules(sink: &mut CanonSink, rules: &[RuleSignature]) {
    if rules.is_empty() {
        return;
    }
    sink.write_tag(25);
    sink.write_usize(rules.len());
    for RuleSignature { name, types } in rules {
        sink.write_str(name);
        sink.write_usize(types.len());
        for t in types {
            let sets = t.state_sets();
            sink.write_usize(sets.len());
            for (path, states) in sets {
                encode_path(sink, &path);
                sink.write_tag(if states.in_args().is_empty() { 25 } else { 26 });
                encode_admitted_states(sink, &states);
            }
        }
    }
}

fn encode_field_decl(sink: &mut CanonSink, f: &FieldDecl, ty_params: &TypeParamRenamer) {
    let FieldDecl { name, ty } = f;
    sink.write_str(name);
    encode_type_expr(sink, ty, ty_params);
}

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_variant_kind(sink: &mut CanonSink, kind: &VariantKind, ty_params: &TypeParamRenamer) {
    match kind {
        VariantKind::Unit => sink.write_tag(1),
        VariantKind::Tuple(tys) => {
            sink.write_tag(2);
            sink.write_usize(tys.len());
            for t in tys {
                encode_type_expr(sink, t, ty_params);
            }
        }
        VariantKind::Struct(fields) => {
            sink.write_tag(3);
            sink.write_usize(fields.len());
            for f in fields {
                encode_field_decl(sink, f, ty_params);
            }
        }
    }
}

fn encode_variant_decl(sink: &mut CanonSink, v: &VariantDecl, ty_params: &TypeParamRenamer) {
    let VariantDecl {
        name,
        is_terminal,
        kind,
    } = v;
    sink.write_str(name);
    sink.write_bool(*is_terminal);
    encode_variant_kind(sink, kind, ty_params);
}

fn encode_struct_decl(sink: &mut CanonSink, s: &StructDecl) {
    let StructDecl {
        name,
        linearity,
        generic_params,
        fields,
        type_refs: _,
    } = s;
    let ty_params = generic_param_renamer(generic_params);
    sink.write_tag(1);
    sink.write_decl(name);
    linearity.canon_encode(sink);
    encode_generic_params(sink, generic_params, &ty_params);
    sink.write_usize(fields.len());
    for f in fields {
        encode_field_decl(sink, f, &ty_params);
    }
}

fn encode_enum_decl(sink: &mut CanonSink, e: &EnumDecl) {
    let EnumDecl {
        name,
        generic_params,
        variants,
        type_refs: _,
    } = e;
    let ty_params = generic_param_renamer(generic_params);
    sink.write_tag(2);
    sink.write_decl(name);
    encode_generic_params(sink, generic_params, &ty_params);
    sink.write_usize(variants.len());
    for v in variants {
        encode_variant_decl(sink, v, &ty_params);
    }
}

fn encode_const_interface(sink: &mut CanonSink, c: &CoreConst) {
    let CoreConst {
        name,
        ty,
        value: _,
        nat_value,
        type_refs: _,
    } = c;
    let ty_params = TypeParamRenamer::default();
    sink.write_tag(3);
    sink.write_decl(name);
    encode_type_expr(sink, ty, &ty_params);
    match nat_value {
        None => sink.write_tag(0),
        Some(value) => {
            sink.write_tag(1);
            sink.write_i128((*value).into());
        }
    }
}

fn encode_const_semantic(sink: &mut CanonSink, c: &CoreConst) {
    encode_const_interface(sink, c);
    let ty_params = TypeParamRenamer::default();
    let mut renamer = AlphaRenamer::default();
    encode_expr(sink, &c.value, &ty_params, &mut renamer);
}

fn encode_hook_fn_sig(sink: &mut CanonSink, sig: &HookFnSig, ty_params: &TypeParamRenamer) {
    let HookFnSig {
        name,
        params,
        ret_ty,
    } = sig;
    sink.write_str(name);
    sink.write_usize(params.len());
    for p in params {
        // Parameter names are omitted for alpha-invariance.
        encode_type_expr(sink, &p.ty, ty_params);
    }
    encode_type_expr(sink, ret_ty, ty_params);
}

fn generic_param_renamer(params: &[CoreGenericParam]) -> TypeParamRenamer {
    TypeParamRenamer::from_params(&CoreGenericParam::names(params))
}

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_iface_kind(sink: &mut CanonSink, kind: IfaceKind) {
    sink.write_tag(match kind {
        IfaceKind::Effect => 0,
        IfaceKind::Abi => 1,
    });
}

/// Parameter names are omitted for alpha-invariance; each parameter is identified by position.
#[deny(clippy::wildcard_enum_match_arm)]
fn encode_generic_params(
    sink: &mut CanonSink,
    params: &[CoreGenericParam],
    ty_params: &TypeParamRenamer,
) {
    sink.write_usize(params.len());
    for p in params {
        match p {
            CoreGenericParam::Type { name: _, abi_bound } => {
                sink.write_tag(0);
                match abi_bound {
                    Some(ty) => {
                        sink.write_tag(1);
                        encode_type_expr(sink, ty, ty_params);
                    }
                    None => sink.write_tag(0),
                }
            }
            CoreGenericParam::ConstNat { name: _, min } => {
                sink.write_tag(1);
                sink.write_i128(i128::from(*min));
            }
            CoreGenericParam::RefBound {
                name: _,
                impl_ty,
                spec_ty,
            } => {
                sink.write_tag(2);
                encode_type_expr(sink, impl_ty, ty_params);
                encode_type_expr(sink, spec_ty, ty_params);
            }
        }
    }
}

fn encode_abi_rule_sig(sink: &mut CanonSink, sig: &CoreAbiRuleSig, ty_params: &TypeParamRenamer) {
    let CoreAbiRuleSig {
        name,
        params,
        ret_ty,
    } = sig;
    sink.write_str(name);
    sink.write_usize(params.len());
    for p in params {
        // Parameter names are omitted for alpha-invariance.
        encode_type_expr(sink, &p.ty, ty_params);
    }
    match ret_ty {
        Some(ty) => {
            sink.write_tag(1);
            encode_type_expr(sink, ty, ty_params);
        }
        None => sink.write_tag(0),
    }
}

fn encode_using_law_groups(sink: &mut CanonSink, groups: &[CoreUsingLawGroup]) {
    sink.write_usize(groups.len());
    for g in groups {
        let CoreUsingLawGroup {
            group,
            version,
            except,
        } = g;
        sink.write_decl(group);
        sink.write_str(version);
        let mut sorted: Vec<&str> = except.iter().map(String::as_str).collect();
        sorted.sort_unstable();
        sorted.dedup();
        sink.write_usize(sorted.len());
        for l in sorted {
            sink.write_str(l);
        }
    }
}

fn encode_name_set(sink: &mut CanonSink, names: &[String], decls: bool) {
    let mut sorted: Vec<&str> = names.iter().map(String::as_str).collect();
    sorted.sort_unstable();
    sorted.dedup();
    sink.write_usize(sorted.len());
    for n in sorted {
        if decls {
            sink.write_decl(n);
        } else {
            sink.write_str(n);
        }
    }
}

fn encode_hook_interface(sink: &mut CanonSink, h: &HookDecl) {
    let HookDecl {
        name,
        kind,
        generic_params,
        fns,
        rules,
        laws: _,
        type_refs: _,
    } = h;
    let ty_params = generic_param_renamer(generic_params);
    sink.write_tag(4);
    sink.write_decl(name);
    sink.write_usize(fns.len());
    for f in fns {
        encode_hook_fn_sig(sink, f, &ty_params);
    }
    // Appended only for v2 interfaces so plain `effect` declarations keep their digests.
    if *kind != IfaceKind::Effect || !generic_params.is_empty() || !rules.is_empty() {
        sink.write_tag(1);
        encode_iface_kind(sink, *kind);
        encode_generic_params(sink, generic_params, &ty_params);
        sink.write_usize(rules.len());
        for r in rules {
            encode_abi_rule_sig(sink, r, &ty_params);
        }
    }
}

fn encode_hook_semantic(sink: &mut CanonSink, h: &HookDecl) {
    encode_hook_interface(sink, h);
    sink.write_usize(h.laws.len());
    for law in &h.laws {
        encode_member_law_semantic(sink, law);
    }
}

fn encode_fn_interface(sink: &mut CanonSink, f: &FnDecl) {
    let FnDecl {
        name,
        origin,
        generic_params,
        is_transparent,
        is_partial,
        decreases,
        decreases_owner,
        requires,
        params,
        ret_ty,
        body: _,
        type_refs: _,
    } = f;
    let ty_params = generic_param_renamer(generic_params);
    sink.write_tag(5);
    sink.write_decl(name);
    encode_fn_origin(sink, origin);
    encode_generic_params(sink, generic_params, &ty_params);
    sink.write_bool(*is_partial);
    sink.write_bool(decreases.is_some());
    sink.write_bool(requires.is_some());
    sink.write_usize(params.len());
    for p in params {
        // Parameter names are omitted for alpha-invariance.
        encode_type_expr(sink, &p.ty, &ty_params);
    }
    encode_type_expr(sink, ret_ty, &ty_params);
    // Appended only when set so other functions keep their digests.
    if let Some(owner) = decreases_owner {
        sink.write_tag(2);
        sink.write_str(owner);
    }
    // Appended only when set so non-transparent functions keep their digests; a transparent body
    // is part of the reviewed interface that downstream proofs unfold.
    if *is_transparent {
        sink.write_tag(1);
        encode_fn_body(sink, f);
    }
}

fn encode_fn_semantic(sink: &mut CanonSink, f: &FnDecl) {
    encode_fn_interface(sink, f);
    if !f.is_transparent {
        encode_fn_body(sink, f);
    }
}

fn encode_fn_body(sink: &mut CanonSink, f: &FnDecl) {
    let ty_params = generic_param_renamer(&f.generic_params);
    let mut renamer = AlphaRenamer::default();
    for p in &f.params {
        let canon = renamer.bind_id(p.id);
        sink.write_u32(canon);
    }
    match &f.decreases {
        Some(expr) => {
            sink.write_tag(1);
            encode_expr(sink, expr, &ty_params, &mut renamer);
        }
        None => sink.write_tag(0),
    }
    match &f.requires {
        Some(expr) => {
            sink.write_tag(1);
            encode_expr(sink, expr, &ty_params, &mut renamer);
        }
        None => sink.write_tag(0),
    }
    encode_expr(sink, &f.body, &ty_params, &mut renamer);
}

fn encode_mapping_interface(sink: &mut CanonSink, m: &MappingDecl) {
    let MappingDecl {
        name,
        src_ty,
        dst_ty,
        arms: _,
    } = m;
    let ty_params = TypeParamRenamer::default();
    sink.write_tag(6);
    sink.write_decl(name);
    encode_type_expr(sink, src_ty, &ty_params);
    encode_type_expr(sink, dst_ty, &ty_params);
}

fn encode_mapping_semantic(sink: &mut CanonSink, m: &MappingDecl) {
    encode_mapping_interface(sink, m);
    sink.write_usize(m.arms.len());
    for arm in &m.arms {
        let MappingArm { lhs, rhs } = arm;
        // Mapping arm lhs and rhs are lowered in independent scopes and linked by variable name.
        let mut arm_names = NameRenamer::default();
        encode_pat_by_name(sink, lhs, &mut arm_names);
        encode_pat_by_name(sink, rhs, &mut arm_names);
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_grammar_source_kind(sink: &mut CanonSink, kind: &GrammarSourceKind) {
    match kind {
        GrammarSourceKind::Str => sink.write_tag(1),
        GrammarSourceKind::TokensGroup(name) => {
            sink.write_tag(2);
            sink.write_decl(name);
        }
        GrammarSourceKind::ScannerMachine(name) => {
            sink.write_tag(3);
            sink.write_decl(name);
        }
        GrammarSourceKind::Bytes => sink.write_tag(4),
    }
}

fn encode_token_spec(sink: &mut CanonSink, tok: &CoreTokenSpec, ty_params: &TypeParamRenamer) {
    let CoreTokenSpec {
        name,
        ty,
        pattern,
        scope,
        is_skip,
    } = tok;
    sink.write_str(name);
    encode_type_expr(sink, ty, ty_params);
    sink.write_str(pattern);
    sink.write_str(scope);
    sink.write_bool(*is_skip);
}

fn encode_grammar_interface(sink: &mut CanonSink, g: &CoreGrammar) {
    let CoreGrammar {
        name,
        source_kind,
        ast_ty,
        tokens,
        nonterms,
        token_dfas: _,
        lr_table: _,
        // Strictly World-2 presentation metadata: formatting tweaks NEVER invalidate
        // World-1 `DefDigest`, `world1_digest`, Lean proofs, or Z3 caches!
        format: _,
        runtime_cache: _,
    } = g;
    let ty_params = TypeParamRenamer::default();
    sink.write_tag(7);
    sink.write_decl(name);
    encode_grammar_source_kind(sink, source_kind);
    sink.write_decl(ast_ty);
    sink.write_usize(tokens.len());
    for tok in tokens {
        encode_token_spec(sink, tok, &ty_params);
    }
    sink.write_usize(nonterms.len());
    for nt in nonterms {
        sink.write_str(&nt.name);
        sink.write_usize(nt.params.len());
        for p in &nt.params {
            encode_type_expr(sink, &p.ty, &ty_params);
        }
        sink.write_decl(&nt.ast_ty);
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive alpha-invariant CoreGrammarRule canonical encoder"
)]
fn encode_grammar_rule(sink: &mut CanonSink, nt_params: &[Param], rule: &CoreGrammarRule) {
    let CoreGrammarRule {
        bindings,
        level,
        assoc,
        items,
        rhs,
        guard,
    } = rule;
    let ty_params = TypeParamRenamer::default();
    let mut renamer = AlphaRenamer::default();
    let mut var_to_canon: BTreeMap<String, u32> = BTreeMap::new();

    for p in nt_params {
        let canon = renamer.bind_id(p.id);
        var_to_canon.insert(p.name.clone(), canon);
    }

    let mut bind_capture = |var: &str, r: &mut AlphaRenamer| -> u32 {
        let canon = match bindings.get(var) {
            Some(&raw_id) => r.bind_id(raw_id),
            None => r.fresh(),
        };
        var_to_canon.insert(var.to_owned(), canon);
        canon
    };

    sink.write_usize(*level);
    assoc.canon_encode(sink);
    sink.write_usize(items.len());
    for item in items {
        match item {
            GrammarItem::Lit(lit) => {
                sink.write_tag(1);
                sink.write_str(lit);
            }
            GrammarItem::TokCap { tok_name, var } => {
                sink.write_tag(2);
                sink.write_str(tok_name);
                let c = bind_capture(var, &mut renamer);
                sink.write_u32(c);
            }
            GrammarItem::TokVariant {
                enum_name,
                variant,
                vars,
            } => {
                sink.write_tag(3);
                sink.write_decl(enum_name);
                sink.write_str(variant);
                sink.write_usize(vars.len());
                for var in vars {
                    let c = bind_capture(var, &mut renamer);
                    sink.write_u32(c);
                }
            }
            GrammarItem::ByteRead {
                var,
                kind,
                len_expr,
            } => {
                sink.write_tag(4);
                kind.canon_encode(sink);
                match len_expr {
                    Some(expr) => {
                        sink.write_tag(1);
                        encode_expr(sink, expr, &ty_params, &mut renamer);
                    }
                    None => sink.write_tag(0),
                }
                let c = bind_capture(var, &mut renamer);
                sink.write_u32(c);
            }
            GrammarItem::NonTerm(name) => {
                sink.write_tag(5);
                let c = bind_capture(name, &mut renamer);
                sink.write_u32(c);
            }
            GrammarItem::TypedNonTerm {
                var,
                nonterm,
                args,
                repeat,
            } => {
                sink.write_tag(6);
                sink.write_decl(nonterm);
                sink.write_usize(args.len());
                for arg in args {
                    encode_expr(sink, arg, &ty_params, &mut renamer);
                }
                repeat.canon_encode(sink);
                let c = bind_capture(var, &mut renamer);
                sink.write_u32(c);
            }
        }
    }

    match rhs {
        GrammarRhs::Ctor {
            enum_name,
            variant,
            args,
        } => {
            sink.write_tag(1);
            sink.write_decl(enum_name);
            sink.write_str(variant);
            sink.write_usize(args.len());
            for arg in args {
                if let Some(&c) = var_to_canon.get(arg) {
                    sink.write_tag(1);
                    sink.write_u32(c);
                } else {
                    sink.write_tag(0);
                    sink.write_str(arg);
                }
            }
        }
        GrammarRhs::UnitCtor { enum_name, variant } => {
            sink.write_tag(2);
            sink.write_decl(enum_name);
            sink.write_str(variant);
        }
        GrammarRhs::BracketVar(var) => {
            sink.write_tag(3);
            if let Some(&c) = var_to_canon.get(var) {
                sink.write_tag(1);
                sink.write_u32(c);
            } else {
                sink.write_tag(0);
                sink.write_str(var);
            }
        }
    }

    match guard {
        Some(expr) => {
            sink.write_tag(1);
            encode_expr(sink, expr, &ty_params, &mut renamer);
        }
        None => sink.write_tag(0),
    }
}

fn encode_grammar_semantic(sink: &mut CanonSink, g: &CoreGrammar) {
    encode_grammar_interface(sink, g);
    sink.write_usize(g.nonterms.len());
    for nt in &g.nonterms {
        let CoreNonTerm {
            name: _,
            params,
            ast_ty: _,
            rules,
        } = nt;
        sink.write_usize(rules.len());
        for rule in rules {
            encode_grammar_rule(sink, params, rule);
        }
    }
}

fn encode_tape(sink: &mut CanonSink, t: &CoreTape, ty_params: &TypeParamRenamer) {
    let CoreTape { name, readonly, ty } = t;
    sink.write_str(name);
    sink.write_bool(*readonly);
    encode_type_expr(sink, ty, ty_params);
}

fn encode_rule_interface(sink: &mut CanonSink, r: &RuleDecl, ty_params: &TypeParamRenamer) {
    let RuleDecl {
        name,
        inputs: _,
        has_input_parens,
        input,
        extra_inputs,
        state_trans: _,
        ret_ty,
        diffs: _,
        where_clauses: _,
        ret_expr: _,
        else_of,
    } = r;
    // Twin provenance is folded into the name with NUL separators (never valid in identifiers),
    // which keeps the encoding injective and leaves every pre-EF-10 digest unchanged.
    match else_of {
        Some(origin) => sink.write_str(&format!(
            "{name}\u{0}else\u{0}{}\u{0}{}",
            origin.rule, origin.index
        )),
        None => sink.write_str(name),
    }
    sink.write_bool(*has_input_parens);
    match input {
        Some((_, ty)) => {
            sink.write_tag(1);
            encode_type_expr(sink, ty, ty_params);
        }
        None => sink.write_tag(0),
    }
    sink.write_usize(extra_inputs.len());
    for (_, ty) in extra_inputs {
        encode_type_expr(sink, ty, ty_params);
    }
    match ret_ty {
        Some(ty) => {
            sink.write_tag(1);
            encode_type_expr(sink, ty, ty_params);
        }
        None => sink.write_tag(0),
    }
}

fn encode_machine_interface(sink: &mut CanonSink, m: &CoreMachine, program: &CoreProgramData) {
    let CoreMachine {
        name,
        template: _,
        generic_params,
        ifaces,
        hooks,
        emits,
        tapes,
        states,
        rules,
        type_refs: _,
    } = m;
    let ty_params = generic_param_renamer(generic_params);
    sink.write_tag(8);
    sink.write_decl(name);
    let mut sorted_hooks: Vec<&str> = hooks.iter().map(String::as_str).collect();
    sorted_hooks.sort_unstable();
    sink.write_usize(sorted_hooks.len());
    for h in sorted_hooks {
        sink.write_decl(h);
    }
    match emits {
        Some(ty) => {
            sink.write_tag(1);
            encode_type_expr(sink, ty, &ty_params);
        }
        None => sink.write_tag(0),
    }
    sink.write_usize(tapes.len());
    for t in tapes {
        encode_tape(sink, t, &ty_params);
    }
    sink.write_usize(states.len());
    for st in states {
        encode_variant_decl(sink, st, &ty_params);
    }
    sink.write_usize(rules.len());
    for r in rules {
        encode_rule_interface(sink, r, &ty_params);
    }
    let has_effect = ifaces.iter().any(|ty| program.is_effect_iface(ty));
    if ifaces.len() >= 2 || has_effect {
        sink.write_tag(2);
        encode_generic_params(sink, generic_params, &ty_params);
        sink.write_usize(ifaces.len());
        for ty in ifaces {
            sink.write_tag(u8::from(program.is_effect_iface(ty)));
            encode_type_expr(sink, ty, &ty_params);
        }
    } else if !generic_params.is_empty() || !ifaces.is_empty() {
        sink.write_tag(1);
        encode_generic_params(sink, generic_params, &ty_params);
        match ifaces.first() {
            Some(ty) => {
                sink.write_tag(1);
                encode_type_expr(sink, ty, &ty_params);
            }
            None => sink.write_tag(0),
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_where_clause(
    sink: &mut CanonSink,
    clause: &WhereClause,
    ty_params: &TypeParamRenamer,
    renamer: &mut AlphaRenamer,
) {
    match clause {
        WhereClause::Requires(expr) => {
            sink.write_tag(1);
            encode_expr(sink, expr, ty_params, renamer);
        }
        WhereClause::Let(pat, expr) => {
            sink.write_tag(2);
            encode_expr(sink, expr, ty_params, renamer);
            encode_pat(sink, pat, renamer);
        }
        WhereClause::Emit(expr) => {
            sink.write_tag(3);
            encode_expr(sink, expr, ty_params, renamer);
        }
    }
}

fn encode_machine_semantic(sink: &mut CanonSink, m: &CoreMachine, program: &CoreProgramData) {
    encode_machine_interface(sink, m, program);
    let ty_params = generic_param_renamer(&m.generic_params);
    for r in &m.rules {
        let mut renamer = AlphaRenamer::default();
        // Bind tapes in deterministic machine tape order.
        for t in &m.tapes {
            if let Some(&raw_id) = r.inputs.get(&t.name) {
                let canon = renamer.bind_id(raw_id);
                sink.write_u32(canon);
            }
        }
        match &r.state_trans {
            Some(StateTrans { from, to: _ }) => {
                sink.write_tag(1);
                encode_state_pat(sink, from, &mut renamer);
            }
            None => sink.write_tag(0),
        }
        sink.write_usize(r.diffs.len());
        for d in &r.diffs {
            let TapeDiff {
                tape,
                pat,
                after: _,
            } = d;
            sink.write_str(tape);
            encode_pat(sink, pat, &mut renamer);
        }
        // Bind rule input parameters in positional order (names omitted for alpha-invariance).
        for (in_name, _) in r.input.iter().chain(&r.extra_inputs) {
            if let Some(&raw_id) = r.inputs.get(in_name) {
                let canon = renamer.bind_id(raw_id);
                sink.write_u32(canon);
            }
        }
        sink.write_usize(r.where_clauses.len());
        for w in &r.where_clauses {
            encode_where_clause(sink, w, &ty_params, &mut renamer);
        }
        for d in &r.diffs {
            match &d.after {
                Some(expr) => {
                    sink.write_tag(1);
                    encode_expr(sink, expr, &ty_params, &mut renamer);
                }
                None => sink.write_tag(0),
            }
        }
        match &r.state_trans {
            Some(StateTrans { from: _, to }) => {
                sink.write_tag(1);
                encode_expr(sink, to, &ty_params, &mut renamer);
            }
            None => sink.write_tag(0),
        }
        match &r.ret_expr {
            Some(expr) => {
                sink.write_tag(1);
                encode_expr(sink, expr, &ty_params, &mut renamer);
            }
            None => sink.write_tag(0),
        }
    }
}

fn encode_law_interface(sink: &mut CanonSink, l: &LawDecl) {
    encode_law_header(sink, l, true);
}

/// A `law_group` member or `effect` law is named inside its owner and never renamed.
fn encode_member_law_interface(sink: &mut CanonSink, l: &LawDecl) {
    encode_law_header(sink, l, false);
}

fn encode_law_header(sink: &mut CanonSink, l: &LawDecl, declared: bool) {
    let LawDecl {
        name,
        is_premise,
        inputs: _,
        body: _,
        using_groups: _,
        type_refs: _,
    } = l;
    sink.write_tag(9);
    if declared {
        sink.write_decl(name);
    } else {
        sink.write_str(name);
    }
    // Appended only when set so `law` declarations keep their digests.
    if *is_premise {
        sink.write_tag(1);
    }
}

fn encode_law_semantic(sink: &mut CanonSink, l: &LawDecl) {
    encode_law_interface(sink, l);
    encode_law_body(sink, l);
}

fn encode_member_law_semantic(sink: &mut CanonSink, l: &LawDecl) {
    encode_member_law_interface(sink, l);
    encode_law_body(sink, l);
}

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_law_body(sink: &mut CanonSink, l: &LawDecl) {
    let ty_params = TypeParamRenamer::default();
    let mut renamer = AlphaRenamer::default();
    match &l.body {
        LawBody::Expr(expr) => {
            sink.write_tag(1);
            encode_expr(sink, expr, &ty_params, &mut renamer);
        }
        LawBody::ForallVal { params, body } => {
            sink.write_tag(2);
            sink.write_usize(params.len());
            for p in params {
                let canon = renamer.bind_id(p.id);
                sink.write_u32(canon);
                encode_type_expr(sink, &p.ty, &ty_params);
            }
            encode_expr(sink, body, &ty_params, &mut renamer);
        }
        LawBody::Steps {
            s1,
            s2,
            machine,
            kind,
            body,
        } => {
            sink.write_tag(3);
            sink.write_decl(machine);
            sink.write_str(kind);
            if let Some(&id1) = l.inputs.get(s1) {
                let c1 = renamer.bind_id(id1);
                sink.write_u32(c1);
            }
            if let Some(&id2) = l.inputs.get(s2) {
                let c2 = renamer.bind_id(id2);
                sink.write_u32(c2);
            }
            encode_expr(sink, body, &ty_params, &mut renamer);
        }
        LawBody::Runs {
            first,
            mid,
            last,
            machine,
            kind,
            body,
        } => {
            sink.write_tag(4);
            sink.write_decl(machine);
            sink.write_str(kind);
            sink.write_bool(mid.is_some());
            if let Some(&id_first) = l.inputs.get(first) {
                let c = renamer.bind_id(id_first);
                sink.write_u32(c);
            }
            if let Some(&id_last) = l.inputs.get(last) {
                let c = renamer.bind_id(id_last);
                sink.write_u32(c);
            }
            if let Some(mid_name) = mid
                && let Some(&id_mid) = l.inputs.get(mid_name)
            {
                let c = renamer.bind_id(id_mid);
                sink.write_u32(c);
            }
            encode_expr(sink, body, &ty_params, &mut renamer);
        }
    }
    // Appended only when present so laws without `using` keep their digests.
    if !l.using_groups.is_empty() {
        sink.write_tag(1);
        encode_using_law_groups(sink, &l.using_groups);
    }
}

fn encode_law_group_interface(sink: &mut CanonSink, g: &CoreLawGroup) {
    let CoreLawGroup {
        name,
        version,
        laws,
    } = g;
    sink.write_tag(10);
    sink.write_decl(name);
    sink.write_str(version);
    let mut members: Vec<&LawDecl> = laws.iter().collect();
    members.sort_by(|a, b| a.name.cmp(&b.name));
    sink.write_usize(members.len());
    for l in members {
        encode_member_law_interface(sink, l);
    }
}

fn encode_law_group_semantic(sink: &mut CanonSink, g: &CoreLawGroup) {
    encode_law_group_interface(sink, g);
    let mut members: Vec<&LawDecl> = g.laws.iter().collect();
    members.sort_by(|a, b| a.name.cmp(&b.name));
    for l in members {
        encode_member_law_semantic(sink, l);
    }
}

fn encode_use_law_group(sink: &mut CanonSink, u: &CoreUseLawGroup) {
    let CoreUseLawGroup {
        package,
        module,
        name,
        version,
    } = u;
    sink.write_tag(11);
    sink.write_opt_str(package.as_deref());
    sink.write_str(module);
    sink.write_decl(name);
    sink.write_str(version);
}

fn encode_relation(sink: &mut CanonSink, r: &CoreRelation) {
    let CoreRelation {
        name,
        params,
        proof_only,
    } = r;
    let ty_params = TypeParamRenamer::default();
    sink.write_tag(12);
    sink.write_decl(name);
    sink.write_usize(params.len());
    for p in params {
        // Parameter names are omitted for alpha-invariance.
        encode_type_expr(sink, &p.ty, &ty_params);
    }
    sink.write_bool(*proof_only);
}

fn encode_refinement_interface(sink: &mut CanonSink, r: &CoreRefinement) {
    let CoreRefinement {
        name,
        generic_params,
        impl_ty,
        spec_ty,
        map_expr: _,
        observes,
        allow_undef,
        crash,
        using_groups: _,
        type_refs: _,
    } = r;
    let ty_params = generic_param_renamer(generic_params);
    sink.write_tag(13);
    sink.write_decl(name);
    encode_generic_params(sink, generic_params, &ty_params);
    encode_type_expr(sink, impl_ty, &ty_params);
    encode_type_expr(sink, spec_ty, &ty_params);
    encode_name_set(sink, observes, true);
    encode_name_set(sink, allow_undef, false);
    if let Some(crash) = crash {
        encode_crash_clause(sink, crash);
    }
}

/// Written only when present; its tag is distinct from the `map` tags that otherwise follow.
fn encode_crash_clause(sink: &mut CanonSink, c: &CoreCrashClause) {
    let CoreCrashClause {
        persist,
        faults,
        barrier,
        reboot,
    } = c;
    sink.write_tag(2);
    for refs in [persist, faults, barrier] {
        let set: BTreeSet<&CoreCrashRuleRef> = refs.iter().collect();
        sink.write_usize(set.len());
        for CoreCrashRuleRef { tape, rule } in set {
            sink.write_str(tape);
            sink.write_str(rule);
        }
    }
    sink.write_opt_str(reboot.as_deref());
}

fn encode_refinement_semantic(sink: &mut CanonSink, r: &CoreRefinement) {
    encode_refinement_interface(sink, r);
    let ty_params = generic_param_renamer(&r.generic_params);
    match &r.map_expr {
        Some(expr) => {
            sink.write_tag(1);
            encode_expr(sink, expr, &ty_params, &mut AlphaRenamer::default());
        }
        None => sink.write_tag(0),
    }
    encode_using_law_groups(sink, &r.using_groups);
}

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_state_pat(sink: &mut CanonSink, sp: &StatePat, renamer: &mut AlphaRenamer) {
    match sp {
        StatePat::Unit(name) => {
            sink.write_tag(1);
            sink.write_str(name);
        }
        StatePat::Tuple(name, pats) => {
            sink.write_tag(2);
            sink.write_str(name);
            sink.write_usize(pats.len());
            for p in pats {
                encode_pat(sink, p, renamer);
            }
        }
        StatePat::Struct(name, fields) => {
            sink.write_tag(3);
            sink.write_str(name);
            encode_field_pats(sink, fields, renamer);
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_field_pats(sink: &mut CanonSink, fields: &[FieldPat], renamer: &mut AlphaRenamer) {
    sink.write_usize(fields.len());
    for fp in fields {
        match fp {
            FieldPat::Named(field_name, pat) => {
                sink.write_tag(1);
                sink.write_str(field_name);
                encode_pat(sink, pat, renamer);
            }
            FieldPat::Shorthand(var) => {
                // Canonicalize shorthand `{ f }` identically to `{ f: x }` so renaming a
                // shorthand-bound variable to an explicit binding preserves alpha-equivalence.
                sink.write_tag(1);
                sink.write_str(&var.name_hint);
                sink.write_tag(6);
                let canon = renamer.bind_id(var.id);
                sink.write_u32(canon);
            }
            FieldPat::Rest => sink.write_tag(2),
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_bit_field(sink: &mut CanonSink, bf: &BitField, renamer: &mut AlphaRenamer) {
    match bf {
        BitField::Lit { value, width } => {
            sink.write_tag(1);
            sink.write_i128(*value);
            sink.write_u32(*width);
        }
        BitField::Var { name, width } => {
            sink.write_tag(2);
            let canon = renamer.bind_id(name.id);
            sink.write_u32(canon);
            sink.write_u32(*width);
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive alpha-invariant CorePat canonical encoder"
)]
fn encode_pat(sink: &mut CanonSink, pat: &Pat, renamer: &mut AlphaRenamer) {
    match pat {
        Pat::Wild => sink.write_tag(1),
        Pat::Int(n) => {
            sink.write_tag(2);
            sink.write_i128(*n);
        }
        Pat::BigZ(n) => {
            sink.write_tag(3);
            sink.write_str(&n.to_string());
        }
        Pat::U256(n) => {
            sink.write_tag(PAT_TAG_U256);
            sink.write_str(&n.to_dec_string());
        }
        Pat::Float(w, bits) => {
            sink.write_tag(22);
            encode_float_width(sink, *w);
            sink.write_i128(i128::from(*bits));
        }
        Pat::Bool(b) => {
            sink.write_tag(4);
            sink.write_bool(*b);
        }
        Pat::Str(s) => {
            sink.write_tag(5);
            sink.write_str(s);
        }
        Pat::Bind(var) => {
            sink.write_tag(6);
            let canon = renamer.bind_id(var.id);
            sink.write_u32(canon);
        }
        Pat::EqVar(var) => {
            sink.write_tag(7);
            let canon = renamer.ref_id(var.id);
            sink.write_u32(canon);
        }
        Pat::At(var, inner) => {
            sink.write_tag(8);
            let canon = renamer.bind_id(var.id);
            sink.write_u32(canon);
            encode_pat(sink, inner, renamer);
        }
        Pat::Or(lhs, rhs) => {
            sink.write_tag(9);
            encode_pat(sink, lhs, renamer);
            encode_pat(sink, rhs, renamer);
        }
        Pat::Some(inner) => {
            sink.write_tag(10);
            encode_pat(sink, inner, renamer);
        }
        Pat::None => sink.write_tag(11),
        Pat::Ok(inner) => {
            sink.write_tag(12);
            encode_pat(sink, inner, renamer);
        }
        Pat::Err(inner) => {
            sink.write_tag(13);
            encode_pat(sink, inner, renamer);
        }
        Pat::Tuple(a, b) => {
            sink.write_tag(14);
            encode_pat(sink, a, renamer);
            encode_pat(sink, b, renamer);
        }
        Pat::Ctor {
            enum_name,
            owner,
            variant,
            args,
        } => {
            sink.write_tag(15);
            sink.write_decl(enum_name);
            encode_ctor_owner(sink, *owner);
            sink.write_str(variant);
            sink.write_usize(args.len());
            for arg in args {
                encode_pat(sink, arg, renamer);
            }
        }
        Pat::CtorStruct {
            enum_name,
            owner,
            variant,
            fields,
        } => {
            sink.write_tag(16);
            sink.write_decl(enum_name);
            encode_ctor_owner(sink, *owner);
            sink.write_str(variant);
            encode_field_pats(sink, fields, renamer);
        }
        Pat::Struct { name, fields } => {
            sink.write_tag(17);
            sink.write_opt_decl(name.as_deref());
            encode_field_pats(sink, fields, renamer);
        }
        Pat::Bits(bits) => {
            sink.write_tag(18);
            sink.write_usize(bits.len());
            for bf in bits {
                encode_bit_field(sink, bf, renamer);
            }
        }
        Pat::ListEmpty => sink.write_tag(19),
        Pat::ListSingle(inner) => {
            sink.write_tag(20);
            encode_pat(sink, inner, renamer);
        }
        Pat::ListCons { head, tail } => {
            sink.write_tag(21);
            encode_pat(sink, head, renamer);
            encode_pat(sink, tail, renamer);
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_field_pats_by_name(sink: &mut CanonSink, fields: &[FieldPat], names: &mut NameRenamer) {
    sink.write_usize(fields.len());
    for fp in fields {
        match fp {
            FieldPat::Named(field_name, pat) => {
                sink.write_tag(1);
                sink.write_str(field_name);
                encode_pat_by_name(sink, pat, names);
            }
            FieldPat::Shorthand(var) => {
                sink.write_tag(1);
                sink.write_str(&var.name_hint);
                sink.write_tag(6);
                let canon = names.bind_or_ref(&var.name_hint);
                sink.write_u32(canon);
            }
            FieldPat::Rest => sink.write_tag(2),
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive name-based CorePat canonical encoder for MappingArm"
)]
fn encode_pat_by_name(sink: &mut CanonSink, pat: &Pat, names: &mut NameRenamer) {
    match pat {
        Pat::Wild => sink.write_tag(1),
        Pat::Int(n) => {
            sink.write_tag(2);
            sink.write_i128(*n);
        }
        Pat::BigZ(n) => {
            sink.write_tag(3);
            sink.write_str(&n.to_string());
        }
        Pat::U256(n) => {
            sink.write_tag(PAT_TAG_U256);
            sink.write_str(&n.to_dec_string());
        }
        Pat::Float(w, bits) => {
            sink.write_tag(22);
            encode_float_width(sink, *w);
            sink.write_i128(i128::from(*bits));
        }
        Pat::Bool(b) => {
            sink.write_tag(4);
            sink.write_bool(*b);
        }
        Pat::Str(s) => {
            sink.write_tag(5);
            sink.write_str(s);
        }
        Pat::Bind(var) => {
            sink.write_tag(6);
            let canon = names.bind_or_ref(&var.name_hint);
            sink.write_u32(canon);
        }
        Pat::EqVar(var) => {
            sink.write_tag(7);
            let canon = names.bind_or_ref(&var.name_hint);
            sink.write_u32(canon);
        }
        Pat::At(var, inner) => {
            sink.write_tag(8);
            let canon = names.bind_or_ref(&var.name_hint);
            sink.write_u32(canon);
            encode_pat_by_name(sink, inner, names);
        }
        Pat::Or(lhs, rhs) => {
            sink.write_tag(9);
            encode_pat_by_name(sink, lhs, names);
            encode_pat_by_name(sink, rhs, names);
        }
        Pat::Some(inner) => {
            sink.write_tag(10);
            encode_pat_by_name(sink, inner, names);
        }
        Pat::None => sink.write_tag(11),
        Pat::Ok(inner) => {
            sink.write_tag(12);
            encode_pat_by_name(sink, inner, names);
        }
        Pat::Err(inner) => {
            sink.write_tag(13);
            encode_pat_by_name(sink, inner, names);
        }
        Pat::Tuple(a, b) => {
            sink.write_tag(14);
            encode_pat_by_name(sink, a, names);
            encode_pat_by_name(sink, b, names);
        }
        Pat::Ctor {
            enum_name,
            owner,
            variant,
            args,
        } => {
            sink.write_tag(15);
            sink.write_decl(enum_name);
            encode_ctor_owner(sink, *owner);
            sink.write_str(variant);
            sink.write_usize(args.len());
            for arg in args {
                encode_pat_by_name(sink, arg, names);
            }
        }
        Pat::CtorStruct {
            enum_name,
            owner,
            variant,
            fields,
        } => {
            sink.write_tag(16);
            sink.write_decl(enum_name);
            encode_ctor_owner(sink, *owner);
            sink.write_str(variant);
            encode_field_pats_by_name(sink, fields, names);
        }
        Pat::Struct { name, fields } => {
            sink.write_tag(17);
            sink.write_opt_decl(name.as_deref());
            encode_field_pats_by_name(sink, fields, names);
        }
        Pat::Bits(bits) => {
            sink.write_tag(18);
            sink.write_usize(bits.len());
            for bf in bits {
                match bf {
                    BitField::Lit { value, width } => {
                        sink.write_tag(1);
                        sink.write_i128(*value);
                        sink.write_u32(*width);
                    }
                    BitField::Var { name, width } => {
                        sink.write_tag(2);
                        let canon = names.bind_or_ref(&name.name_hint);
                        sink.write_u32(canon);
                        sink.write_u32(*width);
                    }
                }
            }
        }
        Pat::ListEmpty => sink.write_tag(19),
        Pat::ListSingle(inner) => {
            sink.write_tag(20);
            encode_pat_by_name(sink, inner, names);
        }
        Pat::ListCons { head, tail } => {
            sink.write_tag(21);
            encode_pat_by_name(sink, head, names);
            encode_pat_by_name(sink, tail, names);
        }
    }
}

fn encode_hook_binds(
    sink: &mut CanonSink,
    binds: &[HookBind],
    ty_params: &TypeParamRenamer,
    renamer: &mut AlphaRenamer,
) {
    sink.write_usize(binds.len());
    for hb in binds {
        let HookBind {
            hook,
            op,
            args,
            result,
        } = hb;
        sink.write_decl(hook);
        sink.write_str(op);
        sink.write_usize(args.len());
        for a in args {
            encode_expr(sink, a, ty_params, renamer);
        }
        encode_expr(sink, result, ty_params, renamer);
    }
}

fn encode_handle_arms(
    sink: &mut CanonSink,
    arms: &[HandleArm],
    ty_params: &TypeParamRenamer,
    renamer: &mut AlphaRenamer,
) {
    sink.write_usize(arms.len());
    for arm in arms {
        let HandleArm {
            state_pat,
            rule_name,
            arg,
            captures,
        } = arm;
        encode_state_pat(sink, state_pat, renamer);
        sink.write_str(rule_name);
        encode_expr(sink, arg, ty_params, renamer);
        sink.write_usize(captures.len());
        for VarId { id, name_hint: _ } in captures {
            sink.write_u32(renamer.ref_id(*id));
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn encode_query_clause(
    sink: &mut CanonSink,
    clause: &QueryClause,
    ty_params: &TypeParamRenamer,
    renamer: &mut AlphaRenamer,
) {
    match clause {
        QueryClause::Requires(expr) => {
            sink.write_tag(1);
            encode_expr(sink, expr, ty_params, renamer);
        }
        QueryClause::RequiresForall { var, list_id, pred } => {
            sink.write_tag(2);
            let canon_list = renamer.ref_id(list_id.id);
            let canon_var = renamer.bind_id(var.id);
            sink.write_u32(canon_list);
            sink.write_u32(canon_var);
            encode_expr(sink, pred, ty_params, renamer);
        }
        QueryClause::Let(pat, expr) => {
            sink.write_tag(3);
            encode_expr(sink, expr, ty_params, renamer);
            encode_pat(sink, pat, renamer);
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive alpha-invariant CoreExpr canonical encoder"
)]
fn encode_expr(
    sink: &mut CanonSink,
    expr: &Expr,
    ty_params: &TypeParamRenamer,
    renamer: &mut AlphaRenamer,
) {
    match expr {
        Expr::Unconstrained(ty) => {
            sink.write_tag(40);
            encode_core_ty(sink, ty, ty_params);
        }
        Expr::Unit(ty) => {
            sink.write_tag(1);
            encode_core_ty(sink, ty, ty_params);
        }
        Expr::Int(n, ty) => {
            sink.write_tag(2);
            sink.write_i128(*n);
            encode_core_ty(sink, ty, ty_params);
        }
        Expr::BigInt(s, ty) => {
            sink.write_tag(3);
            sink.write_str(s);
            encode_core_ty(sink, ty, ty_params);
        }
        Expr::Float(w, bits, ty) => {
            sink.write_tag(41);
            encode_float_width(sink, *w);
            sink.write_i128(i128::from(*bits));
            encode_core_ty(sink, ty, ty_params);
        }
        Expr::Bool(b, ty) => {
            sink.write_tag(4);
            sink.write_bool(*b);
            encode_core_ty(sink, ty, ty_params);
        }
        Expr::Str(s, ty) => {
            sink.write_tag(5);
            sink.write_str(s);
            encode_core_ty(sink, ty, ty_params);
        }
        Expr::Var(VarId { id, name_hint: _ }, ty) => {
            sink.write_tag(6);
            let canon = renamer.ref_id(*id);
            sink.write_u32(canon);
            encode_core_ty(sink, ty, ty_params);
        }
        Expr::Const(name, ty) => {
            sink.write_tag(7);
            sink.write_decl(name);
            encode_core_ty(sink, ty, ty_params);
        }
        Expr::ConstParam { name, ty } => {
            sink.write_tag(42);
            if let Some(idx) = ty_params.lookup(name) {
                sink.write_tag(0);
                sink.write_u32(idx);
            } else {
                sink.write_tag(1);
                sink.write_decl(name);
            }
            encode_core_ty(sink, ty, ty_params);
        }
        Expr::Coerce {
            value,
            src,
            ns,
            op,
            result_ty,
        } => {
            sink.write_tag(8);
            encode_int_width(sink, *src);
            sink.write_str(ns);
            sink.write_str(op);
            encode_expr(sink, value, ty_params, renamer);
            encode_core_ty(sink, result_ty, ty_params);
        }
        Expr::Tuple(a, b, ty) => {
            sink.write_tag(9);
            encode_expr(sink, a, ty_params, renamer);
            encode_expr(sink, b, ty_params, renamer);
            encode_core_ty(sink, ty, ty_params);
        }
        Expr::Quantifier {
            universal,
            var,
            list_id,
            pred,
            result_ty,
        } => {
            sink.write_tag(10);
            sink.write_bool(*universal);
            let canon_list = renamer.ref_id(list_id.id);
            let canon_var = renamer.bind_id(var.id);
            sink.write_u32(canon_list);
            sink.write_u32(canon_var);
            encode_expr(sink, pred, ty_params, renamer);
            encode_core_ty(sink, result_ty, ty_params);
        }
        Expr::Some(inner, ty) => {
            sink.write_tag(11);
            encode_expr(sink, inner, ty_params, renamer);
            encode_core_ty(sink, ty, ty_params);
        }
        Expr::None(ty) => {
            sink.write_tag(12);
            encode_core_ty(sink, ty, ty_params);
        }
        Expr::Ok(inner, ty) => {
            sink.write_tag(13);
            encode_expr(sink, inner, ty_params, renamer);
            encode_core_ty(sink, ty, ty_params);
        }
        Expr::Err(inner, ty) => {
            sink.write_tag(14);
            encode_expr(sink, inner, ty_params, renamer);
            encode_core_ty(sink, ty, ty_params);
        }
        Expr::MachineInit {
            machine,
            generic_args,
            fields,
            hook_binds,
            result_ty,
        } => {
            sink.write_tag(15);
            sink.write_decl(machine);
            encode_generic_args(sink, generic_args, ty_params);
            sink.write_usize(fields.len());
            for (k, v) in fields {
                sink.write_str(k);
                encode_expr(sink, v, ty_params, renamer);
            }
            encode_hook_binds(sink, hook_binds, ty_params, renamer);
            encode_core_ty(sink, result_ty, ty_params);
        }
        Expr::MachineRun {
            machine,
            generic_args,
            fields,
            handle_arms,
            hook_binds,
            result_ty,
        } => {
            sink.write_tag(16);
            sink.write_decl(machine);
            encode_generic_args(sink, generic_args, ty_params);
            sink.write_usize(fields.len());
            for (k, v) in fields {
                sink.write_str(k);
                encode_expr(sink, v, ty_params, renamer);
            }
            encode_handle_arms(sink, handle_arms, ty_params, renamer);
            encode_hook_binds(sink, hook_binds, ty_params, renamer);
            encode_core_ty(sink, result_ty, ty_params);
        }
        Expr::ListFold {
            list,
            init,
            acc_var,
            elem_var,
            body,
            result_ty,
        } => {
            sink.write_tag(17);
            encode_expr(sink, list, ty_params, renamer);
            encode_expr(sink, init, ty_params, renamer);
            let canon_acc = renamer.bind_id(acc_var.id);
            let canon_elem = renamer.bind_id(elem_var.id);
            sink.write_u32(canon_acc);
            sink.write_u32(canon_elem);
            encode_expr(sink, body, ty_params, renamer);
            encode_core_ty(sink, result_ty, ty_params);
        }
        Expr::QualCall {
            ns,
            owner,
            op,
            builtin,
            target,
            args,
            result_ty,
        } => {
            sink.write_tag(18);
            sink.write_decl(ns);
            match owner {
                Some(o) => {
                    sink.write_tag(1);
                    encode_ctor_owner(sink, *o);
                }
                None => sink.write_tag(0),
            }
            sink.write_str(op);
            match builtin {
                Some(b) => {
                    sink.write_tag(1);
                    encode_builtin_op(sink, *b);
                }
                None => sink.write_tag(0),
            }
            encode_qual_target(sink, target);
            match args {
                Some(xs) => {
                    sink.write_tag(1);
                    sink.write_usize(xs.len());
                    for a in xs {
                        encode_expr(sink, a, ty_params, renamer);
                    }
                }
                None => sink.write_tag(0),
            }
            encode_core_ty(sink, result_ty, ty_params);
        }
        Expr::CtorStruct {
            enum_name,
            owner,
            variant,
            fields,
            result_ty,
        } => {
            sink.write_tag(19);
            sink.write_decl(enum_name);
            encode_ctor_owner(sink, *owner);
            sink.write_str(variant);
            sink.write_usize(fields.len());
            for (k, v) in fields {
                sink.write_str(k);
                encode_expr(sink, v, ty_params, renamer);
            }
            encode_core_ty(sink, result_ty, ty_params);
        }
        Expr::StructLit {
            name,
            base,
            fields,
            result_ty,
        } => {
            sink.write_tag(20);
            sink.write_decl(name);
            match base {
                Some(b) => {
                    sink.write_tag(1);
                    encode_expr(sink, b, ty_params, renamer);
                }
                None => sink.write_tag(0),
            }
            sink.write_usize(fields.len());
            for (k, v) in fields {
                sink.write_str(k);
                encode_expr(sink, v, ty_params, renamer);
            }
            encode_core_ty(sink, result_ty, ty_params);
        }
        Expr::List(items, ty) => {
            sink.write_tag(21);
            sink.write_usize(items.len());
            for item in items {
                encode_expr(sink, item, ty_params, renamer);
            }
            encode_core_ty(sink, ty, ty_params);
        }
        Expr::ListCons {
            head,
            tail,
            result_ty,
        } => {
            sink.write_tag(22);
            encode_expr(sink, head, ty_params, renamer);
            encode_expr(sink, tail, ty_params, renamer);
            encode_core_ty(sink, result_ty, ty_params);
        }
        Expr::Call {
            builtin,
            target,
            callee,
            generic_args,
            args,
            result_ty,
        } => {
            sink.write_tag(23);
            match builtin {
                Some(b) => {
                    sink.write_tag(1);
                    encode_builtin_op(sink, *b);
                }
                None => sink.write_tag(0),
            }
            sink.write_decl(callee);
            encode_callee_target(sink, target);
            encode_generic_args(sink, generic_args, ty_params);
            sink.write_usize(args.len());
            for a in args {
                encode_expr(sink, a, ty_params, renamer);
            }
            encode_core_ty(sink, result_ty, ty_params);
        }
        Expr::MethodCall {
            base,
            method,
            args,
            result_ty,
        } => {
            sink.write_tag(24);
            encode_expr(sink, base, ty_params, renamer);
            sink.write_str(method);
            sink.write_usize(args.len());
            for a in args {
                encode_expr(sink, a, ty_params, renamer);
            }
            encode_core_ty(sink, result_ty, ty_params);
        }
        Expr::Field {
            base,
            field,
            result_ty,
        } => {
            sink.write_tag(25);
            encode_expr(sink, base, ty_params, renamer);
            sink.write_str(field);
            encode_core_ty(sink, result_ty, ty_params);
        }
        Expr::Try(inner, kind, ty) => {
            sink.write_tag(26);
            encode_expr(sink, inner, ty_params, renamer);
            encode_try_kind(sink, *kind);
            encode_core_ty(sink, ty, ty_params);
        }
        Expr::Assert {
            cond,
            rest,
            result_ty,
        } => {
            sink.write_tag(27);
            encode_expr(sink, cond, ty_params, renamer);
            match rest {
                Some(r) => {
                    sink.write_tag(1);
                    encode_expr(sink, r, ty_params, renamer);
                }
                None => sink.write_tag(0),
            }
            encode_core_ty(sink, result_ty, ty_params);
        }
        Expr::Let {
            pat,
            ty,
            value,
            body,
            result_ty,
        } => {
            sink.write_tag(28);
            encode_expr(sink, value, ty_params, renamer);
            match ty {
                Some(t) => {
                    sink.write_tag(1);
                    encode_type_expr(sink, t, ty_params);
                }
                None => sink.write_tag(0),
            }
            encode_pat(sink, pat, renamer);
            encode_expr(sink, body, ty_params, renamer);
            encode_core_ty(sink, result_ty, ty_params);
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            result_ty,
            site: _,
        } => {
            sink.write_tag(29);
            encode_expr(sink, cond, ty_params, renamer);
            encode_expr(sink, then_br, ty_params, renamer);
            encode_expr(sink, else_br, ty_params, renamer);
            encode_core_ty(sink, result_ty, ty_params);
        }
        Expr::Match {
            scrutinee,
            arms,
            result_ty,
            site: _,
        } => {
            sink.write_tag(30);
            encode_expr(sink, scrutinee, ty_params, renamer);
            sink.write_usize(arms.len());
            for (pat, body) in arms {
                encode_pat(sink, pat, renamer);
                encode_expr(sink, body, ty_params, renamer);
            }
            encode_core_ty(sink, result_ty, ty_params);
        }
        Expr::TemporalMatch {
            trace,
            s1,
            mid,
            s2,
            clauses,
            then_br,
            else_br,
            result_ty,
        } => {
            sink.write_tag(31);
            encode_expr(sink, trace, ty_params, renamer);
            let c1 = renamer.bind_id(s1.id);
            let cm = renamer.bind_id(mid.id);
            let c2 = renamer.bind_id(s2.id);
            sink.write_u32(c1);
            sink.write_u32(cm);
            sink.write_u32(c2);
            sink.write_usize(clauses.len());
            for c in clauses {
                encode_query_clause(sink, c, ty_params, renamer);
            }
            encode_expr(sink, then_br, ty_params, renamer);
            encode_expr(sink, else_br, ty_params, renamer);
            encode_core_ty(sink, result_ty, ty_params);
        }
        Expr::Unary {
            op,
            expr: inner,
            result_ty,
        } => {
            sink.write_tag(32);
            op.canon_encode(sink);
            encode_expr(sink, inner, ty_params, renamer);
            encode_core_ty(sink, result_ty, ty_params);
        }
        Expr::Binary {
            op,
            mode,
            lhs,
            rhs,
            result_ty,
        } => {
            sink.write_tag(33);
            op.canon_encode(sink);
            encode_binary_mode(sink, *mode);
            encode_expr(sink, lhs, ty_params, renamer);
            encode_expr(sink, rhs, ty_params, renamer);
            encode_core_ty(sink, result_ty, ty_params);
        }
        Expr::IsPat {
            expr: inner,
            pat,
            result_ty,
        } => {
            sink.write_tag(34);
            encode_expr(sink, inner, ty_params, renamer);
            encode_pat(sink, pat, renamer);
            encode_core_ty(sink, result_ty, ty_params);
        }
    }
}

// ---------------------------------------------------------------------------
// Exhaustive dependency collectors
// ---------------------------------------------------------------------------

/// Typed dependency accumulator: every reference to a known World-1 declaration is recorded with
/// the [`EdgeSet`] of the syntactic position it occurs in.
struct DepSink<'k> {
    known: &'k BTreeSet<DeclKey>,
    edge: EdgeSet,
    out: BTreeMap<DeclKey, EdgeSet>,
}

impl<'k> DepSink<'k> {
    fn new(known: &'k BTreeSet<DeclKey>, edge: EdgeSet) -> Self {
        Self {
            known,
            edge,
            out: BTreeMap::new(),
        }
    }

    fn record(&mut self, ns: DeclNamespace, name: &str) {
        self.record_as(ns, name, self.edge);
    }

    fn record_as(&mut self, ns: DeclNamespace, name: &str, edge: EdgeSet) {
        let key = (ns, name.to_owned());
        if self.known.contains(&key) {
            *self.out.entry(key).or_default() |= edge;
        }
    }

    fn with<R>(&mut self, edge: EdgeSet, f: impl FnOnce(&mut Self) -> R) -> R {
        let saved = std::mem::replace(&mut self.edge, edge);
        let result = f(self);
        self.edge = saved;
        result
    }

    fn with_extra<R>(&mut self, extra: EdgeSet, f: impl FnOnce(&mut Self) -> R) -> R {
        self.with(self.edge | extra, f)
    }

    /// Records the constants that type indices name. Only their value matters there, so the edge is
    /// `IFACE` whatever the position of the index.
    fn record_type_refs(&mut self, type_refs: &BTreeSet<String>) {
        for name in type_refs {
            self.record_as(DeclNamespace::Constant, name, EdgeSet::IFACE);
        }
    }

    fn into_keys(self) -> BTreeSet<DeclKey> {
        self.out.into_keys().collect()
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn collect_type_expr_deps(ty: &TypeExpr, deps: &mut DepSink<'_>) {
    match ty {
        TypeExpr::Unit
        | TypeExpr::Bool
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256
        | TypeExpr::F32
        | TypeExpr::F64
        | TypeExpr::Int
        | TypeExpr::Str
        | TypeExpr::Bytes
        | TypeExpr::ConstNat(_) => {}
        TypeExpr::Option(a)
        | TypeExpr::List(a)
        | TypeExpr::Trace(a)
        | TypeExpr::Set(a)
        | TypeExpr::Pool(a)
        | TypeExpr::MachineStates(a, _) => collect_type_expr_deps(a, deps),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            collect_type_expr_deps(a, deps);
            collect_type_expr_deps(b, deps);
        }
        TypeExpr::Named(name, args) => {
            let head = if args.is_empty() {
                deps.edge
            } else {
                deps.edge | EdgeSet::INST_TEMPLATE
            };
            deps.record_as(DeclNamespace::Type, name, head);
            deps.record_as(DeclNamespace::Machine, name, head);
            deps.with_extra(EdgeSet::INST_ARG, |deps| {
                for arg in args {
                    collect_type_expr_deps(arg, deps);
                }
            });
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn collect_core_ty_deps(ty: &CoreTy, deps: &mut DepSink<'_>) {
    match ty {
        CoreTy::Unit
        | CoreTy::Bool
        | CoreTy::Str
        | CoreTy::Bytes
        | CoreTy::Int(_)
        | CoreTy::Float(_)
        | CoreTy::TypeParam(_)
        | CoreTy::Nat(_) => {}
        CoreTy::List(a) | CoreTy::Option(a) | CoreTy::Set(a) => {
            collect_core_ty_deps(a, deps);
        }
        CoreTy::Pair(a, b) | CoreTy::Result(a, b) | CoreTy::Map(a, b) => {
            collect_core_ty_deps(a, deps);
            collect_core_ty_deps(b, deps);
        }
        CoreTy::Struct(name, args) | CoreTy::Enum(name, args) => {
            let head = if args.is_empty() {
                deps.edge
            } else {
                deps.edge | EdgeSet::INST_TEMPLATE
            };
            deps.record_as(DeclNamespace::Type, name, head);
            deps.with_extra(EdgeSet::INST_ARG, |deps| {
                for arg in args {
                    collect_core_ty_deps(arg, deps);
                }
            });
        }
        CoreTy::MachineState(m) | CoreTy::Trace(m) | CoreTy::Step(m) | CoreTy::Tapes(m) => {
            deps.record_as(DeclNamespace::Machine, &m.name, generic_head(&m.args, deps));
            collect_generic_arg_deps(&m.args, deps);
        }
    }
}

/// Edge kind of a reference that applies a declaration to `args`.
fn generic_head(args: &[CoreGenericArg], deps: &DepSink<'_>) -> EdgeSet {
    if args.is_empty() {
        deps.edge
    } else {
        deps.edge | EdgeSet::INST_TEMPLATE
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn collect_generic_arg_deps(args: &[CoreGenericArg], deps: &mut DepSink<'_>) {
    deps.with_extra(EdgeSet::INST_ARG, |deps| {
        for arg in args {
            match arg {
                CoreGenericArg::Type(ty) => collect_core_ty_deps(ty, deps),
                CoreGenericArg::Nat(_) => {}
            }
        }
    });
}

#[deny(clippy::wildcard_enum_match_arm)]
fn collect_variant_deps(v: &VariantDecl, deps: &mut DepSink<'_>) {
    match &v.kind {
        VariantKind::Unit => {}
        VariantKind::Tuple(tys) => {
            for t in tys {
                collect_type_expr_deps(t, deps);
            }
        }
        VariantKind::Struct(fields) => {
            for f in fields {
                collect_type_expr_deps(&f.ty, deps);
            }
        }
    }
}

fn collect_struct_deps(s: &StructDecl, deps: &mut DepSink<'_>) {
    deps.record_type_refs(&s.type_refs);
    collect_generic_param_deps(&s.generic_params, deps);
    for f in &s.fields {
        collect_type_expr_deps(&f.ty, deps);
    }
}

fn collect_enum_deps(e: &EnumDecl, deps: &mut DepSink<'_>) {
    deps.record_type_refs(&e.type_refs);
    collect_generic_param_deps(&e.generic_params, deps);
    for v in &e.variants {
        collect_variant_deps(v, deps);
    }
}

fn collect_const_deps(c: &CoreConst, deps: &mut DepSink<'_>) {
    deps.record_type_refs(&c.type_refs);
    deps.with(EdgeSet::IFACE | EdgeSet::SEM, |deps| {
        collect_type_expr_deps(&c.ty, deps);
    });
    deps.with(EdgeSet::SEM, |deps| collect_expr_deps(&c.value, deps));
}

fn collect_hook_deps(h: &HookDecl, deps: &mut DepSink<'_>) {
    deps.record_type_refs(&h.type_refs);
    collect_generic_param_deps(&h.generic_params, deps);
    for f in &h.fns {
        for p in &f.params {
            collect_type_expr_deps(&p.ty, deps);
        }
        collect_type_expr_deps(&f.ret_ty, deps);
    }
    for r in &h.rules {
        for p in &r.params {
            collect_type_expr_deps(&p.ty, deps);
        }
        if let Some(ty) = &r.ret_ty {
            collect_type_expr_deps(ty, deps);
        }
    }
    deps.with(EdgeSet::PROOF, |deps| {
        for l in &h.laws {
            collect_law_deps(l, deps);
        }
    });
}

fn collect_abi_ref_deps(ty: &TypeExpr, deps: &mut DepSink<'_>) {
    deps.with_extra(EdgeSet::CONFORM, |deps| {
        if let TypeExpr::Named(name, _) = ty {
            deps.record(DeclNamespace::Abi, name);
            deps.record(DeclNamespace::Effect, name);
        }
        collect_type_expr_deps(ty, deps);
    });
}

#[deny(clippy::wildcard_enum_match_arm)]
fn collect_generic_param_deps(params: &[CoreGenericParam], deps: &mut DepSink<'_>) {
    for p in params {
        match p {
            CoreGenericParam::Type { abi_bound, .. } => {
                if let Some(ty) = abi_bound {
                    collect_abi_ref_deps(ty, deps);
                }
            }
            CoreGenericParam::ConstNat { .. } => {}
            CoreGenericParam::RefBound {
                impl_ty, spec_ty, ..
            } => {
                deps.with(EdgeSet::REF_IMPL, |deps| {
                    collect_type_expr_deps(impl_ty, deps);
                });
                deps.with(EdgeSet::REF_SPEC, |deps| {
                    collect_type_expr_deps(spec_ty, deps);
                });
            }
        }
    }
}

fn collect_using_law_group_deps(groups: &[CoreUsingLawGroup], deps: &mut DepSink<'_>) {
    for g in groups {
        deps.record_as(DeclNamespace::LawGroup, &g.group, EdgeSet::LAW_USE);
    }
}

fn collect_law_group_deps(g: &CoreLawGroup, deps: &mut DepSink<'_>) {
    for l in &g.laws {
        collect_law_deps(l, deps);
    }
}

fn collect_relation_deps(r: &CoreRelation, deps: &mut DepSink<'_>) {
    for p in &r.params {
        collect_type_expr_deps(&p.ty, deps);
    }
}

fn collect_refinement_deps(r: &CoreRefinement, deps: &mut DepSink<'_>) {
    deps.record_type_refs(&r.type_refs);
    collect_generic_param_deps(&r.generic_params, deps);
    deps.with(EdgeSet::REF_IMPL, |deps| {
        collect_type_expr_deps(&r.impl_ty, deps);
    });
    deps.with(EdgeSet::REF_SPEC, |deps| {
        collect_type_expr_deps(&r.spec_ty, deps);
    });
    if let Some(e) = &r.map_expr {
        deps.with(EdgeSet::SEM, |deps| {
            if let Expr::Const(name, _) = e {
                deps.record(DeclNamespace::Relation, name);
                deps.record(DeclNamespace::Value, name);
            }
            collect_expr_deps(e, deps);
        });
    }
    collect_using_law_group_deps(&r.using_groups, deps);
}

/// Signature and `requires` references are `IFACE | SEM`; `decreases` is `PROOF`; body references
/// are `SEM`, plus `IFACE` for a `transparent fn` whose body is part of its reviewed interface.
fn collect_fn_deps(f: &FnDecl, deps: &mut DepSink<'_>) {
    deps.record_type_refs(&f.type_refs);
    deps.with(EdgeSet::IFACE | EdgeSet::SEM, |deps| {
        collect_generic_param_deps(&f.generic_params, deps);
        for p in &f.params {
            collect_type_expr_deps(&p.ty, deps);
        }
        collect_type_expr_deps(&f.ret_ty, deps);
        if let Some(r) = &f.requires {
            collect_expr_deps(r, deps);
        }
    });
    if let Some(d) = &f.decreases {
        deps.with(EdgeSet::PROOF, |deps| collect_expr_deps(d, deps));
    }
    let body_edge = if f.is_transparent {
        EdgeSet::IFACE | EdgeSet::SEM
    } else {
        EdgeSet::SEM
    };
    deps.with(body_edge, |deps| collect_expr_deps(&f.body, deps));
    if let crate::lang::core_ir::FnOrigin::Mapping { mapping, .. } = &f.origin {
        deps.record_as(DeclNamespace::Mapping, mapping, EdgeSet::SEM);
    }
}

fn collect_mapping_deps(m: &MappingDecl, deps: &mut DepSink<'_>) {
    collect_type_expr_deps(&m.src_ty, deps);
    collect_type_expr_deps(&m.dst_ty, deps);
    deps.with(EdgeSet::SEM, |deps| {
        for arm in &m.arms {
            collect_pat_deps(&arm.lhs, deps);
            collect_pat_deps(&arm.rhs, deps);
        }
    });
}

#[deny(clippy::wildcard_enum_match_arm)]
fn collect_grammar_deps(g: &CoreGrammar, deps: &mut DepSink<'_>) {
    match &g.source_kind {
        GrammarSourceKind::Str | GrammarSourceKind::Bytes => {}
        GrammarSourceKind::TokensGroup(name) => {
            deps.record(DeclNamespace::Tokens, name);
        }
        GrammarSourceKind::ScannerMachine(name) => {
            deps.record(DeclNamespace::Machine, name);
        }
    }
    deps.record(DeclNamespace::Type, &g.ast_ty);
    for tok in &g.tokens {
        collect_type_expr_deps(&tok.ty, deps);
    }
    for nt in &g.nonterms {
        deps.record(DeclNamespace::Type, &nt.ast_ty);
        for p in &nt.params {
            collect_type_expr_deps(&p.ty, deps);
        }
        for rule in &nt.rules {
            collect_grammar_rule_deps(rule, deps);
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn collect_grammar_rule_deps(rule: &CoreGrammarRule, deps: &mut DepSink<'_>) {
    for item in &rule.items {
        match item {
            GrammarItem::Lit(_) | GrammarItem::TokCap { .. } | GrammarItem::NonTerm(_) => {}
            GrammarItem::TokVariant { enum_name, .. } => {
                deps.record(DeclNamespace::Type, enum_name);
            }
            GrammarItem::ByteRead { len_expr, .. } => {
                if let Some(expr) = len_expr {
                    collect_expr_deps(expr, deps);
                }
            }
            GrammarItem::TypedNonTerm { nonterm, args, .. } => {
                deps.record(DeclNamespace::Mapping, nonterm);
                deps.record(DeclNamespace::Grammar, nonterm);
                for arg in args {
                    collect_expr_deps(arg, deps);
                }
            }
        }
    }
    match &rule.rhs {
        GrammarRhs::Ctor { enum_name, .. } | GrammarRhs::UnitCtor { enum_name, .. } => {
            deps.record(DeclNamespace::Type, enum_name);
        }
        GrammarRhs::BracketVar(_) => {}
    }
    if let Some(guard) = &rule.guard {
        collect_expr_deps(guard, deps);
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn collect_machine_deps(m: &CoreMachine, deps: &mut DepSink<'_>) {
    deps.record_type_refs(&m.type_refs);
    collect_generic_param_deps(&m.generic_params, deps);
    for iface in &m.ifaces {
        collect_abi_ref_deps(iface, deps);
    }
    for h in &m.hooks {
        deps.record_as(DeclNamespace::Effect, h, EdgeSet::HOOK_IFACE);
    }
    if let Some(emits) = &m.emits {
        collect_type_expr_deps(emits, deps);
    }
    for t in &m.tapes {
        collect_type_expr_deps(&t.ty, deps);
    }
    for st in &m.states {
        collect_variant_deps(st, deps);
    }
    for r in &m.rules {
        for (_, ty) in r.input.iter().chain(&r.extra_inputs) {
            collect_type_expr_deps(ty, deps);
        }
        if let Some(ret_ty) = &r.ret_ty {
            collect_type_expr_deps(ret_ty, deps);
        }
        deps.with(EdgeSet::SEM, |deps| collect_rule_body_deps(r, deps));
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn collect_rule_body_deps(r: &RuleDecl, deps: &mut DepSink<'_>) {
    if let Some(st) = &r.state_trans {
        collect_state_pat_deps(&st.from, deps);
        collect_expr_deps(&st.to, deps);
    }
    for d in &r.diffs {
        collect_pat_deps(&d.pat, deps);
        if let Some(after) = &d.after {
            collect_expr_deps(after, deps);
        }
    }
    for w in &r.where_clauses {
        match w {
            WhereClause::Requires(expr) | WhereClause::Emit(expr) => {
                collect_expr_deps(expr, deps);
            }
            WhereClause::Let(pat, expr) => {
                collect_pat_deps(pat, deps);
                collect_expr_deps(expr, deps);
            }
        }
    }
    if let Some(ret) = &r.ret_expr {
        collect_expr_deps(ret, deps);
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn collect_law_deps(l: &LawDecl, deps: &mut DepSink<'_>) {
    deps.record_type_refs(&l.type_refs);
    collect_using_law_group_deps(&l.using_groups, deps);
    match &l.body {
        LawBody::Expr(expr) => collect_expr_deps(expr, deps),
        LawBody::ForallVal { params, body } => {
            deps.with_extra(EdgeSet::IFACE, |deps| {
                for p in params {
                    collect_type_expr_deps(&p.ty, deps);
                }
            });
            collect_expr_deps(body, deps);
        }
        LawBody::Steps { machine, body, .. } | LawBody::Runs { machine, body, .. } => {
            deps.record(DeclNamespace::Machine, machine);
            collect_expr_deps(body, deps);
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn collect_state_pat_deps(sp: &StatePat, deps: &mut DepSink<'_>) {
    match sp {
        StatePat::Unit(_) => {}
        StatePat::Tuple(_, pats) => {
            for p in pats {
                collect_pat_deps(p, deps);
            }
        }
        StatePat::Struct(_, fields) => collect_field_pats_deps(fields, deps),
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn collect_field_pats_deps(fields: &[FieldPat], deps: &mut DepSink<'_>) {
    for fp in fields {
        match fp {
            FieldPat::Named(_, pat) => collect_pat_deps(pat, deps),
            FieldPat::Shorthand(_) | FieldPat::Rest => {}
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn collect_pat_deps(pat: &Pat, deps: &mut DepSink<'_>) {
    match pat {
        Pat::Wild
        | Pat::Int(_)
        | Pat::BigZ(_)
        | Pat::U256(_)
        | Pat::Float(_, _)
        | Pat::Bool(_)
        | Pat::Str(_)
        | Pat::Bind(_)
        | Pat::EqVar(_)
        | Pat::None
        | Pat::Bits(_)
        | Pat::ListEmpty => {}
        Pat::At(_, inner)
        | Pat::Some(inner)
        | Pat::Ok(inner)
        | Pat::Err(inner)
        | Pat::ListSingle(inner) => collect_pat_deps(inner, deps),
        Pat::Or(a, b) | Pat::Tuple(a, b) | Pat::ListCons { head: a, tail: b } => {
            collect_pat_deps(a, deps);
            collect_pat_deps(b, deps);
        }
        Pat::Ctor {
            enum_name,
            owner,
            args,
            ..
        } => {
            let ns = match owner {
                CtorOwner::Enum => DeclNamespace::Type,
                CtorOwner::MachineState => DeclNamespace::Machine,
            };
            deps.record(ns, enum_name);
            for arg in args {
                collect_pat_deps(arg, deps);
            }
        }
        Pat::CtorStruct {
            enum_name,
            owner,
            fields,
            ..
        } => {
            let ns = match owner {
                CtorOwner::Enum => DeclNamespace::Type,
                CtorOwner::MachineState => DeclNamespace::Machine,
            };
            deps.record(ns, enum_name);
            collect_field_pats_deps(fields, deps);
        }
        Pat::Struct { name, fields } => {
            if let Some(struct_name) = name {
                deps.record(DeclNamespace::Type, struct_name);
            }
            collect_field_pats_deps(fields, deps);
        }
    }
}

fn collect_hook_binds_deps(binds: &[HookBind], deps: &mut DepSink<'_>) {
    for hb in binds {
        deps.record_as(DeclNamespace::Effect, &hb.hook, EdgeSet::EFFECT);
        for arg in &hb.args {
            collect_expr_deps(arg, deps);
        }
        collect_expr_deps(&hb.result, deps);
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive CoreExpr declaration dependency collector"
)]
fn collect_expr_deps(expr: &Expr, deps: &mut DepSink<'_>) {
    collect_core_ty_deps(expr.ty(), deps);
    match expr {
        Expr::Unit(_)
        | Expr::Unconstrained(_)
        | Expr::Int(..)
        | Expr::BigInt(..)
        | Expr::Float(..)
        | Expr::Bool(..)
        | Expr::Str(..)
        | Expr::Var(..)
        | Expr::ConstParam { .. }
        | Expr::None(_) => {}
        Expr::Const(name, _) => {
            deps.record(DeclNamespace::Constant, name);
        }
        Expr::Coerce { value, .. }
        | Expr::Quantifier { pred: value, .. }
        | Expr::Some(value, _)
        | Expr::Ok(value, _)
        | Expr::Err(value, _)
        | Expr::Field { base: value, .. }
        | Expr::Try(value, _, _)
        | Expr::Unary { expr: value, .. } => collect_expr_deps(value, deps),
        Expr::Tuple(a, b, _)
        | Expr::ListCons {
            head: a, tail: b, ..
        }
        | Expr::Binary { lhs: a, rhs: b, .. } => {
            collect_expr_deps(a, deps);
            collect_expr_deps(b, deps);
        }
        Expr::MachineInit {
            machine,
            generic_args,
            fields,
            hook_binds,
            ..
        } => {
            deps.record_as(DeclNamespace::Machine, machine, generic_head(generic_args, deps));
            collect_generic_arg_deps(generic_args, deps);
            for (_, v) in fields {
                collect_expr_deps(v, deps);
            }
            collect_hook_binds_deps(hook_binds, deps);
        }
        Expr::MachineRun {
            machine,
            generic_args,
            fields,
            handle_arms,
            hook_binds,
            ..
        } => {
            deps.record_as(DeclNamespace::Machine, machine, generic_head(generic_args, deps));
            collect_generic_arg_deps(generic_args, deps);
            for (_, v) in fields {
                collect_expr_deps(v, deps);
            }
            for arm in handle_arms {
                collect_state_pat_deps(&arm.state_pat, deps);
                collect_expr_deps(&arm.arg, deps);
            }
            collect_hook_binds_deps(hook_binds, deps);
        }
        Expr::ListFold {
            list, init, body, ..
        } => {
            collect_expr_deps(list, deps);
            collect_expr_deps(init, deps);
            collect_expr_deps(body, deps);
        }
        Expr::QualCall { target, .. } if super::resolve::undef_label(target).is_some() => {}
        Expr::QualCall { target, args, .. } => {
            match target {
                QualTarget::Builtin(_) => {}
                QualTarget::Hook { effect, .. } => {
                    deps.record_as(DeclNamespace::Effect, effect, EdgeSet::HOOK_EXEC);
                }
                QualTarget::Ctor {
                    enum_name, owner, ..
                } => {
                    let ns = match owner {
                        CtorOwner::Enum => DeclNamespace::Type,
                        CtorOwner::MachineState => DeclNamespace::Machine,
                    };
                    deps.record(ns, enum_name);
                }
            }
            if let Some(xs) = args {
                for a in xs {
                    collect_expr_deps(a, deps);
                }
            }
        }
        Expr::CtorStruct {
            enum_name,
            owner,
            fields,
            ..
        } => {
            let ns = match owner {
                CtorOwner::Enum => DeclNamespace::Type,
                CtorOwner::MachineState => DeclNamespace::Machine,
            };
            deps.record(ns, enum_name);
            for (_, v) in fields {
                collect_expr_deps(v, deps);
            }
        }
        Expr::StructLit {
            name, base, fields, ..
        } => {
            deps.record(DeclNamespace::Type, name);
            if let Some(b) = base {
                collect_expr_deps(b, deps);
            }
            for (_, v) in fields {
                collect_expr_deps(v, deps);
            }
        }
        Expr::List(items, _) => {
            for item in items {
                collect_expr_deps(item, deps);
            }
        }
        Expr::Call {
            target,
            args,
            ..
        } => {
            match target {
                CalleeTarget::Fn(name) => {
                    deps.record(DeclNamespace::Value, name);
                }
                CalleeTarget::Query(name) => {
                    deps.record(DeclNamespace::Query, name);
                }
                CalleeTarget::Law(name) => {
                    deps.record_as(DeclNamespace::Law, name, deps.edge | EdgeSet::LAW_USE);
                }
                CalleeTarget::Grammar { grammar, .. } => {
                    deps.record(DeclNamespace::Grammar, grammar);
                }
                CalleeTarget::Mapping { mapping, dir } => {
                    let mapping_fn_name = format!("{mapping}{}", dir.suffix());
                    deps.record(DeclNamespace::Mapping, mapping);
                    deps.record(DeclNamespace::Value, &mapping_fn_name);
                }
                CalleeTarget::Builtin(_) => {}
            }
            for a in args {
                collect_expr_deps(a, deps);
            }
        }
        Expr::MethodCall { base, args, .. } => {
            collect_expr_deps(base, deps);
            for a in args {
                collect_expr_deps(a, deps);
            }
        }
        Expr::Assert { cond, rest, .. } => {
            collect_expr_deps(cond, deps);
            if let Some(r) = rest {
                collect_expr_deps(r, deps);
            }
        }
        Expr::Let {
            pat,
            ty,
            value,
            body,
            ..
        } => {
            collect_pat_deps(pat, deps);
            if let Some(t) = ty {
                collect_type_expr_deps(t, deps);
            }
            collect_expr_deps(value, deps);
            collect_expr_deps(body, deps);
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            collect_expr_deps(cond, deps);
            collect_expr_deps(then_br, deps);
            collect_expr_deps(else_br, deps);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_expr_deps(scrutinee, deps);
            for (pat, body) in arms {
                collect_pat_deps(pat, deps);
                collect_expr_deps(body, deps);
            }
        }
        Expr::TemporalMatch {
            trace,
            clauses,
            then_br,
            else_br,
            ..
        } => {
            collect_expr_deps(trace, deps);
            for clause in clauses {
                match clause {
                    QueryClause::Requires(expr) => collect_expr_deps(expr, deps),
                    QueryClause::RequiresForall { pred, .. } => {
                        collect_expr_deps(pred, deps);
                    }
                    QueryClause::Let(pat, expr) => {
                        collect_pat_deps(pat, deps);
                        collect_expr_deps(expr, deps);
                    }
                }
            }
            collect_expr_deps(then_br, deps);
            collect_expr_deps(else_br, deps);
        }
        Expr::IsPat {
            expr: inner, pat, ..
        } => {
            collect_expr_deps(inner, deps);
            collect_pat_deps(pat, deps);
        }
    }
}

/// Canonical digest of a [`CoreProgram`]'s World-2 `query` and `test` declarations, used by
/// mutation caches that must distinguish edits touching World-2 items (which leave `world1_digest`
/// unchanged).
#[must_use]
pub fn canon_world2_digest(program: &CoreProgram) -> ContentDigest {
    let mut h = blake3::Hasher::new();
    h.update(b"kayo-core:world2-digest:v1\0");
    let mut queries: Vec<&QueryDecl> = program.queries.iter().collect();
    queries.sort_by(|a, b| a.name.cmp(&b.name));
    for q in queries {
        h.update(b"q:");
        h.update(q.name.as_bytes());
        h.update(b"=");
        h.update(canon_core_query(q).as_bytes());
        h.update(b"\0");
    }
    let mut tests: Vec<&TestDecl> = program.tests.iter().collect();
    tests.sort_by(|a, b| a.name.cmp(&b.name));
    for t in tests {
        h.update(b"t:");
        h.update(t.name.as_bytes());
        h.update(b"=");
        h.update(canon_core_test(t).as_bytes());
        h.update(b"\0");
    }
    ContentDigest::from_bytes(*h.finalize().as_bytes())
}

fn hub_update_usize(h: &mut blake3::Hasher, value: usize) {
    h.update(&u64::try_from(value).unwrap_or(u64::MAX).to_le_bytes());
}

/// Feeds a length-prefixed `label` followed by a counted list of length-prefixed `parts`.
fn hub_update_framed(h: &mut blake3::Hasher, label: &[u8], parts: &[&str]) {
    hub_update_usize(h, label.len());
    h.update(label);
    hub_update_usize(h, parts.len());
    for part in parts {
        hub_update_usize(h, part.len());
        h.update(part.as_bytes());
    }
}

/// Canonical digest of one production for the `syntax_paths` hub family: its constructor,
/// items, precedence `level`, `assoc` and `guard`, all of which decide reachable syntax paths.
fn syntax_rule_digest(nt: &CoreNonTerm, rule: &CoreGrammarRule) -> ContentDigest {
    let mut sink = CanonSink::with_version(DOMAIN_HUB_SYNTAX_RULE, CANON_CORE_VERSION);
    encode_grammar_rule(&mut sink, &nt.params, rule);
    sink.finish()
}

/// Computes a deterministic 1-hop child-interface BLAKE3 digest for a hub-scoped `[[waiver]]`
/// (`scope = "hub"`), strictly separated from World-1 [`DefDigest`] so hub-waiver tracking never
/// perturbs World-1 cache keys (Invariant I-7).
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "covers all four hub-waiver families in one deterministic pass"
)]
pub fn hub_interface_digest(program: &CoreProgram, family: &str, target: &str) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"kayo-hub-interface-digest:v2\0");
    h.update(family.as_bytes());
    h.update(b"\0");
    h.update(target.as_bytes());
    h.update(b"\0");

    let schema = crate::lang::coverage::CoverageSchema::from_program(program);
    let table = program.digest_table();
    match family {
        "syntax_paths" => {
            // Target may be `"Grammar"`, `"Grammar::NonTerm"`, or `"NonTerm"`.
            let (g_filter, nt_filter) = target
                .split_once("::")
                .map_or((None, target), |(g, nt)| (Some(g), nt));
            for g in &program.grammars {
                if g_filter.is_none() && g.name == target {
                    h.update(canon_core_grammar(g).as_bytes());
                    h.update(b"\0");
                    continue;
                }
                if g_filter.is_some_and(|gf| gf != g.name) {
                    continue;
                }
                let matched_ast_tys: BTreeSet<&str> = g
                    .nonterms
                    .iter()
                    .filter(|nt| nt.name == nt_filter || nt.ast_ty == nt_filter)
                    .map(|nt| nt.ast_ty.as_str())
                    .collect();
                for nt in &g.nonterms {
                    if nt.name != nt_filter && nt.ast_ty != nt_filter {
                        continue;
                    }
                    hub_update_framed(&mut h, b"nt", &[g.name.as_str(), nt.name.as_str()]);
                    hub_update_usize(&mut h, nt.rules.len());
                    for r in &nt.rules {
                        h.update(syntax_rule_digest(nt, r).as_bytes());
                    }
                }
                // Hash every static syntax_path edge touching any matched nonterminal/AST type in
                // this grammar (covers incoming parent edges, per-rule outgoing edges, and
                // transitive BracketVar passthroughs while keeping unrelated nonterminals isolated).
                let g_prefix = format!("{}::", g.name);
                let prod_matches = |prod: &str| -> bool {
                    let Some(rest) = prod.strip_prefix(g_prefix.as_str()) else {
                        return false;
                    };
                    let head = rest.split("::").next().unwrap_or(rest);
                    head == nt_filter || matched_ast_tys.contains(head)
                };
                for (parent, child) in &schema.static_syntax_paths {
                    if prod_matches(parent) || prod_matches(child) {
                        hub_update_framed(&mut h, b"edge", &[parent.as_str(), child.as_str()]);
                    }
                }
            }
        }
        "call_edges" => {
            if let Some(d) = table.defs.get(&(DeclNamespace::Value, target.to_owned())) {
                h.update(d.semantic.as_bytes());
            }
            for &(c1, c2) in &schema.static_call_edges {
                let src_fn = &schema.fns[c1 as usize].name;
                let dst_fn = &schema.fns[c2 as usize].name;
                if src_fn == target || dst_fn == target {
                    h.update(src_fn.as_bytes());
                    h.update(b"->");
                    h.update(dst_fn.as_bytes());
                    h.update(b"\0");
                }
            }
        }
        "rule_windows" => {
            if let Some(d) = table.defs.get(&(DeclNamespace::Machine, target.to_owned())) {
                h.update(d.semantic.as_bytes());
            }
            for &(r1, r2) in &schema.static_rule_windows {
                let a = &schema.rules[r1 as usize];
                if a.machine == target {
                    h.update(schema.rule_window_id(r1, r2).as_bytes());
                    h.update(b"\0");
                }
            }
        }
        "effect_edges" => {
            for &(rid, eid) in &schema.static_effect_edges {
                let r = &schema.rules[rid as usize];
                let e = &schema.effect_ops[eid as usize];
                if r.machine == target || e.effect == target {
                    h.update(schema.effect_edge_id(rid, eid).as_bytes());
                    h.update(b"\0");
                }
            }
        }
        "fmt_2d" => {
            if program.grammars.is_empty() {
                h.update(&crate::lang::fmt::kayo_lang_tables_digest());
                h.update(crate::lang::fmt::fmt_policy_blake3().as_bytes());
            } else {
                for g in &program.grammars {
                    h.update(canon_core_grammar(g).as_bytes());
                    h.update(g.fmt_policy_blake3().as_bytes());
                    h.update(b"\0");
                }
            }
        }
        "fmt_lr" => {
            if target == "kayo-lang" {
                h.update(&crate::lang::fmt::kayo_lang_tables_digest());
            } else if let Some(g) = program.grammars.iter().find(|g| g.name == target) {
                h.update(canon_core_grammar(g).as_bytes());
            }
        }
        "grammar_slots" | "grammar_negatives" | "lexer_boundaries" => {
            let (g_filter, nt_filter) = target
                .split_once("::")
                .map_or((None, target), |(g, nt)| (Some(g), nt));
            for g in &program.grammars {
                if g_filter.is_none() && g.name == target {
                    h.update(canon_core_grammar(g).as_bytes());
                    h.update(b"\0");
                } else if family != "lexer_boundaries"
                    && g_filter.is_none_or(|gf| gf == g.name)
                    && (g.ast_ty == nt_filter
                        || g.nonterms
                            .iter()
                            .any(|nt| nt.name == nt_filter || nt.ast_ty == nt_filter))
                {
                    h.update(g.name.as_bytes());
                    h.update(b"::");
                    h.update(canon_core_grammar(g).as_bytes());
                    h.update(b"\0");
                }
            }
        }
        _ => {}
    }

    format!("blake3:{}", h.finalize().to_hex())
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use crate::lang::check::check_and_elaborate;
    use crate::lang::core_ir::DeclNamespace;
    use crate::lang::{elaborate_spec, load_program_with_imports};

    use super::*;

    fn const_nat_digest(expr: &TypeExpr, params: &[&str]) -> ContentDigest {
        let params: Vec<String> = params.iter().map(|p| (*p).to_owned()).collect();
        let mut sink = CanonSink::new(b"const-nat-test");
        encode_type_expr(&mut sink, expr, &TypeParamRenamer::from_params(&params));
        sink.finish()
    }

    #[test]
    fn const_nat_type_args_hash_alpha_invariantly() {
        let lin = |terms: &[(&str, i64)], c: i64| {
            TypeExpr::ConstNat(ConstNatExpr::from_parts(
                c,
                terms.iter().map(|(n, k)| ((*n).to_owned(), *k)).collect(),
            ))
        };
        // `<const B, const A> => A + 2 * B + 1` vs `<const X, const Y> => 2 * X + Y + 1`.
        let ab = const_nat_digest(&lin(&[("A", 1), ("B", 2)], 1), &["B", "A"]);
        let xy = const_nat_digest(&lin(&[("Y", 1), ("X", 2)], 1), &["X", "Y"]);
        assert_eq!(ab, xy);
        // Swapping which positional parameter carries which coefficient changes the digest.
        let swapped = const_nat_digest(&lin(&[("X", 1), ("Y", 2)], 1), &["X", "Y"]);
        assert_ne!(ab, swapped);
        // Free (non-parameter) names are hashed by name.
        assert_ne!(
            const_nat_digest(&lin(&[("N", 1)], 0), &[]),
            const_nat_digest(&lin(&[("M", 1)], 0), &[])
        );
        // A const literal never collides with a bound parameter.
        assert_ne!(
            const_nat_digest(&lin(&[], 0), &["N"]),
            const_nat_digest(&lin(&[("N", 1)], 0), &["N"])
        );
    }

    #[test]
    fn use_law_group_never_clobbers_a_declared_law_group_digest() {
        let src = r#"
fn inc(x: U8) -> U8 { U8::wrapping_add(x, 1) }
law_group arith@"1.0.0" {
    law inc_ne: forall x: U8. inc(x) != x;
    premise inc_mono: forall x: U8. x < 255 ==> inc(x) > x;
}
"#;
        let declared = elaborate_spec(src)
            .expect("law_group elaborates")
            .into_data();
        let key = (DeclNamespace::LawGroup, "arith".to_owned());
        let alone = compute_digest_table(&declared);
        let want = *alone.defs.get(&key).expect("declared law_group digest");
        assert!(
            alone.typed_deps[&key].contains_key(&fn_key("inc")),
            "declared law_group depends on its member's callee"
        );

        // A merged multi-module program carries both the declaration and its `use` binding under
        // the same `(LawGroup, name)` key, in either order of discovery.
        let mut merged = declared.clone();
        merged.use_law_groups.push(CoreUseLawGroup {
            package: None,
            module: "lib".to_owned(),
            name: "arith".to_owned(),
            version: "1.0.0".to_owned(),
        });
        let table = compute_digest_table(&merged);
        assert_eq!(
            table.defs.get(&key),
            Some(&want),
            "declared digest is authoritative"
        );
        assert_eq!(
            table.typed_deps[&key], alone.typed_deps[&key],
            "deps are not dropped"
        );

        // Without a declaration, the binding still owns the slot, and the first binding wins.
        let mut used_only = merged.clone();
        used_only.law_groups.clear();
        used_only.use_law_groups.push(CoreUseLawGroup {
            package: Some("other".to_owned()),
            module: "m".to_owned(),
            name: "arith".to_owned(),
            version: "9.9.9".to_owned(),
        });
        let first = compute_digest_table(&used_only);
        let mut single = used_only.clone();
        single.use_law_groups.truncate(1);
        let only = compute_digest_table(&single);
        let got = first.defs.get(&key).expect("binding digest");
        assert_ne!(got.semantic, want.semantic);
        assert_eq!(Some(got), only.defs.get(&key));
    }

    fn fn_key(name: &str) -> DeclKey {
        (DeclNamespace::Value, name.to_owned())
    }

    #[test]
    fn alpha_renaming_locals_and_params_preserves_all_def_digests() {
        let a = elaborate_spec(
            r"
            struct Pair { x: Int, y: Int }
            fn sum_pair(p: Pair, bias: Int) -> Int {
                let Pair { x, y: second } = p;
                let acc = x + second;
                acc + bias
            }
            test t { sum_pair(new Pair { x: 1, y: 2 }, 3) }
            ",
        )
        .expect("elaborate a");

        let b = elaborate_spec(
            r"
            struct Pair { x: Int, y: Int }
            fn sum_pair(item: Pair, delta: Int) -> Int {
                let Pair { x: first, y: rhs } = item;
                let total = first + rhs;
                total + delta
            }
            test t { sum_pair(new Pair { x: 1, y: 2 }, 3) }
            ",
        )
        .expect("elaborate b");

        let ta = compute_digest_table(&a);
        let tb = compute_digest_table(&b);
        assert_eq!(ta.defs[&fn_key("sum_pair")], tb.defs[&fn_key("sum_pair")]);
        assert_eq!(ta.world1_digest, tb.world1_digest);
        assert_eq!(a.semantic_digest, b.semantic_digest);
    }

    fn core_ty_digest(ty: &CoreTy, params: &[&str]) -> ContentDigest {
        let params: Vec<String> = params.iter().map(|p| (*p).to_owned()).collect();
        let mut sink = CanonSink::with_version(b"test\0", CANON_CORE_VERSION);
        encode_core_ty(&mut sink, ty, &TypeParamRenamer::from_params(&params));
        sink.finish()
    }

    fn succ(name: &str) -> ConstNatExpr {
        ConstNatExpr::from_parts(1, BTreeMap::from([(name.to_owned(), 1)]))
    }

    #[test]
    fn core_nat_arguments_hash_alpha_invariantly() {
        let word = |n: &str| CoreTy::Struct("Word".to_owned(), vec![CoreTy::Nat(succ(n))]);
        assert_eq!(core_ty_digest(&word("N"), &["N"]), core_ty_digest(&word("M"), &["M"]));
        assert_ne!(
            core_ty_digest(&word("N"), &["N", "M"]),
            core_ty_digest(&word("M"), &["N", "M"])
        );
    }

    #[test]
    fn machine_ref_arguments_and_states_are_hashed() {
        let plain = MachineRef::plain("M".to_owned());
        let with_args = |args| MachineRef {
            args,
            ..plain.clone()
        };
        let with_states = |states: &[&str]| MachineRef {
            states: Some(states.iter().map(|s| (*s).to_owned()).collect()),
            ..plain.clone()
        };
        let lit = |n| CoreGenericArg::Nat(ConstNatExpr::lit(n).expect("literal"));
        let refs = [
            plain.clone(),
            with_args(vec![lit(2)]),
            with_args(vec![lit(4)]),
            with_args(vec![CoreGenericArg::Type(CoreTy::Bool)]),
            with_states(&[]),
            with_states(&["Open"]),
            with_states(&["Closed", "Open"]),
        ];
        let digests: BTreeSet<ContentDigest> = refs
            .iter()
            .flat_map(|m| {
                [CoreTy::MachineState, CoreTy::Trace, CoreTy::Step, CoreTy::Tapes]
                    .map(|ty| core_ty_digest(&ty(m.clone()), &[]))
            })
            .collect();
        assert_eq!(digests.len(), refs.len() * 4);
    }

    #[test]
    fn generic_parameter_kind_and_minimum_are_hashed() {
        let base = elaborate_spec("struct Tag<N> { b: Bool }\n").expect("elaborates");
        let with = |param: CoreGenericParam| {
            let mut decl = base.structs[0].clone();
            decl.generic_params = vec![param];
            let mut sink = CanonSink::with_version(b"test\0", CANON_CORE_VERSION);
            encode_struct_decl(&mut sink, &decl);
            sink.finish()
        };
        let nat = |name: &str, min| CoreGenericParam::ConstNat {
            name: name.to_owned(),
            min,
        };
        let ty = with(CoreGenericParam::unbounded("N".to_owned()));
        assert_ne!(ty, with(nat("N", 0)));
        assert_ne!(with(nat("N", 0)), with(nat("N", 1)));
        assert_eq!(with(nat("N", 1)), with(nat("M", 1)));
    }

    #[test]
    fn call_generic_arguments_are_hashed() {
        let base = elaborate_spec("fn id<T>(x: T) -> T { x }\nfn f() -> Int { id(1) }\n")
            .expect("elaborates");
        let body = &base.fns.iter().find(|f| f.name == "f").expect("fn f").body;
        let digest = |args: Vec<CoreGenericArg>| {
            let mut call = body.clone();
            let Expr::Call { generic_args, .. } = &mut call else {
                panic!("call body: {body:?}");
            };
            *generic_args = args;
            let mut sink = CanonSink::with_version(b"test\0", CANON_CORE_VERSION);
            let renamer = &mut AlphaRenamer::default();
            encode_expr(&mut sink, &call, &TypeParamRenamer::default(), renamer);
            sink.finish()
        };
        let int = CoreGenericArg::Type(CoreTy::Int(IntWidth::Int));
        assert_ne!(digest(Vec::new()), digest(vec![int.clone()]));
        assert_ne!(digest(vec![int]), digest(vec![CoreGenericArg::Type(CoreTy::Bool)]));
    }

    #[test]
    fn alpha_renaming_generic_type_params_preserves_def_digests() {
        let a = elaborate_spec(
            r"
            struct Boxed<T> { inner: T }
            fn id<T>(x: T) -> T { x }
            test t { id(1) }
            ",
        )
        .expect("elaborate a");

        let b = elaborate_spec(
            r"
            struct Boxed<Elem> { inner: Elem }
            fn id<U>(val: U) -> U { val }
            test t { id(1) }
            ",
        )
        .expect("elaborate b");

        let ta = compute_digest_table(&a);
        let tb = compute_digest_table(&b);
        assert_eq!(ta.defs, tb.defs);
        assert_eq!(ta.world1_digest, tb.world1_digest);
    }

    #[test]
    fn const_param_reads_hash_by_position() {
        let digest = |src: &str| {
            let core = elaborate_spec(src).expect(src);
            let key = (DeclNamespace::Value, "width".to_owned());
            (core.digest_table().defs[&key], core.semantic_digest.clone())
        };
        let n = digest("fn width<const N: Nat>() -> Int { N }");
        assert_eq!(n, digest("fn width<const M: Nat>() -> Int { M }"));
        assert_ne!(n.0.semantic, digest("fn width<const N: Nat>() -> Int { 0 }").0.semantic);
        let first = digest("fn width<const A: Nat, const B: Nat>() -> Int { A }");
        assert_eq!(first, digest("fn width<const B: Nat, const A: Nat>() -> Int { B }"));
        assert_ne!(
            first.0.semantic,
            digest("fn width<const A: Nat, const B: Nat>() -> Int { B }").0.semantic
        );
    }

    #[test]
    fn body_only_edit_preserves_interface_and_isolates_unrelated_fns() {
        let base = elaborate_spec(
            r"
            fn leaf(x: Int) -> Int { x + 1 }
            fn caller(y: Int) -> Int { leaf(y) * 2 }
            fn unrelated(z: Int) -> Int { z + 10 }
            test t { caller(5) }
            ",
        )
        .expect("base");

        let edited = elaborate_spec(
            r"
            fn leaf(x: Int) -> Int { x + 2 }
            fn caller(y: Int) -> Int { leaf(y) * 2 }
            fn unrelated(z: Int) -> Int { z + 10 }
            test t { caller(5) }
            ",
        )
        .expect("edited");

        let tb = compute_digest_table(&base);
        let te = compute_digest_table(&edited);

        // `leaf`: interface preserved, semantic and transitive rotated.
        assert_eq!(
            tb.defs[&fn_key("leaf")].interface,
            te.defs[&fn_key("leaf")].interface
        );
        assert_ne!(
            tb.defs[&fn_key("leaf")].semantic,
            te.defs[&fn_key("leaf")].semantic
        );
        assert_ne!(
            tb.defs[&fn_key("leaf")].transitive,
            te.defs[&fn_key("leaf")].transitive
        );

        // `caller`: interface and local semantic preserved, transitive rotated via `leaf`.
        assert_eq!(
            tb.defs[&fn_key("caller")].interface,
            te.defs[&fn_key("caller")].interface
        );
        assert_eq!(
            tb.defs[&fn_key("caller")].semantic,
            te.defs[&fn_key("caller")].semantic
        );
        assert_ne!(
            tb.defs[&fn_key("caller")].transitive,
            te.defs[&fn_key("caller")].transitive
        );

        // `unrelated`: zero blast-radius leak across all three strata!
        assert_eq!(tb.defs[&fn_key("unrelated")], te.defs[&fn_key("unrelated")]);
    }

    #[test]
    fn mutual_recursion_scc_is_order_independent_and_couples_members() {
        let base = elaborate_spec(
            r"
            partial fn is_even(n: Int) -> Bool {
                if (n == 0) { true } else { is_odd(n - 1) }
            }
            partial fn is_odd(n: Int) -> Bool {
                if (n == 0) { false } else { is_even(n - 1) }
            }
            test t { is_even(4) }
            ",
        )
        .expect("base");

        let swapped = elaborate_spec(
            r"
            partial fn is_odd(k: Int) -> Bool {
                if (k == 0) { false } else { is_even(k - 1) }
            }
            partial fn is_even(m: Int) -> Bool {
                if (m == 0) { true } else { is_odd(m - 1) }
            }
            test t { is_even(4) }
            ",
        )
        .expect("swapped");

        let mutated = elaborate_spec(
            r"
            partial fn is_even(n: Int) -> Bool {
                if (n == 0) { true } else { is_odd(n - 1) }
            }
            partial fn is_odd(n: Int) -> Bool {
                if (n == 1) { true } else { if (n == 0) { false } else { is_even(n - 1) } }
            }
            test t { is_even(4) }
            ",
        )
        .expect("mutated");

        let t_base = compute_digest_table(&base);
        let t_swapped = compute_digest_table(&swapped);
        let t_mut = compute_digest_table(&mutated);

        assert_eq!(t_base.defs, t_swapped.defs);
        assert_eq!(t_base.world1_digest, t_swapped.world1_digest);
        assert_ne!(
            t_base.defs[&fn_key("is_even")].transitive,
            t_base.defs[&fn_key("is_odd")].transitive
        );
        // Mutating `is_odd` rotates `is_even`'s transitive digest (same SCC) while leaving
        // `is_even`'s local semantic digest untouched.
        assert_eq!(
            t_base.defs[&fn_key("is_even")].semantic,
            t_mut.defs[&fn_key("is_even")].semantic
        );
        assert_ne!(
            t_base.defs[&fn_key("is_even")].transitive,
            t_mut.defs[&fn_key("is_even")].transitive
        );
    }

    #[test]
    fn world2_tests_and_queries_never_change_world1_digests() {
        let a = elaborate_spec(
            r"
            fn double(x: Int) -> Int { x + x }
            test t1 { double(2) }
            ",
        )
        .expect("a");

        let b = elaborate_spec(
            r"
            fn double(x: Int) -> Int { x + x }
            test t0 { double(99) }
            test t1 { double(2) }
            ",
        )
        .expect("b");

        let ta = compute_digest_table(&a);
        let tb = compute_digest_table(&b);
        assert_eq!(ta, tb);
        assert_eq!(a.semantic_digest, b.semantic_digest);
    }

    #[test]
    fn computes_digest_table_for_self_hosted_kayo_lang_spec() {
        let entry = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics/kayo-lang/spec/main.kayo");
        let prog = load_program_with_imports(&entry).expect("load kayo-lang/spec");
        let core = check_and_elaborate(&prog).expect("elaborate kayo-lang/spec");
        let table = compute_digest_table(&core);
        assert!(!table.defs.is_empty());
        assert_eq!(core.semantic_digest, table.world1_digest.to_string());
        assert!(
            table
                .defs
                .contains_key(&(DeclNamespace::Type, "KProgram".to_owned()))
        );
    }

    #[test]
    fn transparent_fn_body_is_interface_while_opaque_fn_interface_is_body_invariant() {
        let src = |opaque: &str, clear: &str| {
            format!(
                "pub fn opaque(x: U64) -> U64 {{ {opaque} }}\n\
                 pub transparent fn clear(x: U64) -> U64 {{ {clear} }}\n\
                 fn user(x: U64) -> U64 {{ clear(x) }}\n"
            )
        };
        let table = |opaque: &str, clear: &str| {
            compute_digest_table(&elaborate_spec(&src(opaque, clear)).expect("elaborate"))
        };
        let base = table("x + 1", "x + 1");
        let opaque_edit = table("x + 2", "x + 1");
        let clear_edit = table("x + 1", "x + 2");
        let (opaque, clear) = (fn_key("opaque"), fn_key("clear"));

        assert_eq!(
            base.defs[&opaque].interface,
            opaque_edit.defs[&opaque].interface
        );
        assert_ne!(
            base.defs[&opaque].semantic,
            opaque_edit.defs[&opaque].semantic
        );
        assert_ne!(
            base.defs[&clear].interface,
            clear_edit.defs[&clear].interface
        );
        assert_ne!(base.defs[&clear].semantic, clear_edit.defs[&clear].semantic);
        assert_eq!(
            base.defs[&clear].interface,
            opaque_edit.defs[&clear].interface
        );

        // `clear` is transparent, so its callers see its body as `IFACE | SEM`.
        assert_eq!(base.edge(&fn_key("user"), &clear), EdgeSet::SEM);
        assert!(!base.edge(&fn_key("user"), &clear).contains(EdgeSet::IFACE));
    }

    #[test]
    fn hook_signature_mentions_are_hook_iface_and_only_calls_are_hook_exec() {
        let core = elaborate_spec(
            r"
            effect Crypto { fn hash(x: U64) -> U64; }
            machine Cpu [Crypto] {
                tapes { x: U64, }
                rule step() { x: v => v + 1, }
            }
            fn hashed(x: U64) -> U64 { Crypto::hash(x) }
            fn pure_user(x: U64) -> U64 { x + 1 }
            ",
        )
        .expect("elaborate");
        let table = compute_digest_table(&core);
        let crypto = (DeclNamespace::Effect, "Crypto".to_owned());
        let cpu = (DeclNamespace::Machine, "Cpu".to_owned());

        assert_eq!(table.edge(&cpu, &crypto), EdgeSet::HOOK_IFACE);
        assert_eq!(table.edge(&fn_key("hashed"), &crypto), EdgeSet::HOOK_EXEC);
        assert!(table.edge(&fn_key("pure_user"), &crypto).is_empty());
        for (key, deps) in &table.typed_deps {
            let untyped: BTreeSet<DeclKey> = deps.keys().cloned().collect();
            assert_eq!(
                table.direct_deps[key], untyped,
                "direct_deps mirrors typed_deps"
            );
            assert!(
                deps.values().all(|e| !e.is_empty()),
                "{key:?} has an empty edge"
            );
        }

        let exec_reach = EdgeSet::SEM | EdgeSet::HOOK_EXEC;
        assert!(
            !table
                .reach(std::slice::from_ref(&cpu), exec_reach)
                .contains_key(&crypto)
        );
        assert_eq!(
            table.reach(&[fn_key("hashed")], exec_reach).get(&crypto),
            Some(&EdgeSet::HOOK_EXEC)
        );

        let pins = table.import_pins_for(std::slice::from_ref(&cpu), QualKey::ROOT_PKG);
        assert!(
            pins.is_empty(),
            "the root package is never pinned: {pins:?}"
        );
    }

    #[test]
    fn typed_deps_survive_delta_rehash() {
        let src = |body: &str| {
            format!("fn helper(x: U64) -> U64 {{ x + 1 }}\nfn caller(x: U64) -> U64 {{ {body} }}\n")
        };
        let old = elaborate_spec(&src("helper(x)")).expect("old");
        let new = elaborate_spec(&src("x + 2")).expect("new");
        let old_table = compute_digest_table(&old);
        assert_eq!(
            old_table.edge(&fn_key("caller"), &fn_key("helper")),
            EdgeSet::SEM
        );
        let changed = changed_decl_keys(&old, &new);
        let delta = compute_digest_table_delta(&new, &old_table, &changed).expect("delta");
        assert_eq!(delta, compute_digest_table(&new));
        assert!(delta.edge(&fn_key("caller"), &fn_key("helper")).is_empty());
    }

    fn digest_with(encode: impl FnOnce(&mut CanonSink)) -> ContentDigest {
        let mut sink = CanonSink::new(b"kayo-test:core-hash\0");
        encode(&mut sink);
        sink.finish()
    }

    fn fn_semantic(f: &FnDecl) -> ContentDigest {
        digest_with(|s| encode_fn_semantic(s, f))
    }

    fn edit_exprs(e: &mut Expr, edit: &mut dyn FnMut(&mut Expr) -> bool) -> usize {
        let mut n = usize::from(edit(e));
        crate::lang::core_ir::for_each_child_mut(e, &mut |c| n += edit_exprs(c, &mut *edit));
        n
    }

    #[test]
    fn resolved_call_target_and_fn_origin_are_hashed() {
        let core = elaborate_spec(
            r"
            fn inc(x: Int) -> Int { x + 1 }
            fn dbl(x: Int) -> Int { x * 2 }
            fn caller(y: Int) -> Int { inc(y) }
            test t { caller(1) }
            ",
        )
        .expect("elaborate");
        let f = core.fns.iter().find(|f| f.name == "caller").expect("caller");
        let base = fn_semantic(f);

        let mut retargeted = f.clone();
        let edited = edit_exprs(&mut retargeted.body, &mut |e| {
            if let Expr::Call { target, .. } = e {
                *target = CalleeTarget::Fn("dbl".to_owned());
                true
            } else {
                false
            }
        });
        assert_eq!(edited, 1);
        assert_ne!(fn_semantic(&retargeted), base, "Call.target must be hashed");
        let known = known_decl_keys(&core);
        let mut sink = DepSink::new(&known, EdgeSet::SEM);
        collect_fn_deps(&retargeted, &mut sink);
        let deps = sink.into_keys();
        assert!(deps.contains(&fn_key("dbl")), "{deps:?}");
        assert!(!deps.contains(&fn_key("inc")), "{deps:?}");

        let mut synthesized = f.clone();
        synthesized.origin = FnOrigin::Synthesized;
        assert_ne!(fn_semantic(&synthesized), base, "FnDecl.origin must be hashed");
        assert_ne!(
            digest_with(|s| encode_fn_interface(s, &synthesized)),
            digest_with(|s| encode_fn_interface(s, f)),
        );
    }

    #[test]
    fn resolved_qual_call_target_is_hashed_and_drives_deps() {
        let core = elaborate_spec(
            r"
            enum E { A(Int) }
            enum F { B(Int) }
            fn mk(x: Int) -> E { E::A(x) }
            fn mk_f(x: Int) -> F { F::B(x) }
            ",
        )
        .expect("elaborate");
        let f = core.fns.iter().find(|f| f.name == "mk").expect("mk");
        let base = fn_semantic(f);
        let mut retargeted = f.clone();
        let edited = edit_exprs(&mut retargeted.body, &mut |e| {
            if let Expr::QualCall { target, .. } = e {
                *target = QualTarget::Ctor {
                    enum_name: "F".to_owned(),
                    owner: CtorOwner::Enum,
                    variant: "B".to_owned(),
                };
                true
            } else {
                false
            }
        });
        assert_eq!(edited, 1);
        assert_ne!(fn_semantic(&retargeted), base, "QualCall.target must be hashed");
        let known = known_decl_keys(&core);
        let mut sink = DepSink::new(&known, EdgeSet::SEM);
        collect_fn_deps(&retargeted, &mut sink);
        let deps = sink.into_keys();
        assert!(
            deps.contains(&(DeclNamespace::Type, "F".to_owned())),
            "QualCall deps come from the executed target: {deps:?}"
        );
    }

    #[test]
    fn big_int_and_u256_patterns_have_distinct_tags() {
        let big = Pat::BigZ(kayo_native_rt::KayoInt::from(7_i128));
        let wide = Pat::U256(crate::lang::u256::KayoU256::from_u64(7));
        let by_id = |p: &Pat| digest_with(|s| encode_pat(s, p, &mut AlphaRenamer::default()));
        let by_name =
            |p: &Pat| digest_with(|s| encode_pat_by_name(s, p, &mut NameRenamer::default()));
        assert_ne!(by_id(&big), by_id(&wide));
        assert_ne!(by_name(&big), by_name(&wide));
    }

    #[test]
    fn syntax_rule_digest_covers_level_assoc_and_guard() {
        let core = elaborate_spec(
            r#"
enum Expr { Num(Int), Add(Expr, Expr) }
tokens GLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar G: GLex <-> Expr {
    Expr {
        a:Atom <-> a;
        a:Expr "+" b:Expr <-> Expr::Add(a, b);
    }
    Atom -> Expr {
        Num(n) <-> Expr::Num(n);
    }
}
"#,
        )
        .expect("grammar");
        let g = core.grammars.iter().find(|g| g.name == "G").expect("G");
        let nt = g.nonterms.iter().find(|nt| nt.name == "Expr").expect("Expr");
        let rule = nt
            .rules
            .iter()
            .find(|r| r.items.len() == 3)
            .expect("infix production");
        let base = syntax_rule_digest(nt, rule);
        assert_eq!(syntax_rule_digest(nt, rule), base);

        let mut leveled = rule.clone();
        leveled.level += 1;
        let mut reassociated = rule.clone();
        reassociated.assoc = if rule.assoc == crate::lang::ast::Assoc::Left {
            crate::lang::ast::Assoc::Right
        } else {
            crate::lang::ast::Assoc::Left
        };
        let mut guarded = rule.clone();
        guarded.guard = Some(Expr::Bool(true, CoreTy::Bool));
        for (field, edited) in [
            ("level", leveled),
            ("assoc", reassociated),
            ("guard", guarded),
        ] {
            assert_ne!(syntax_rule_digest(nt, &edited), base, "{field}");
        }
        assert!(hub_interface_digest(&core, "syntax_paths", "G::Expr").starts_with("blake3:"));
    }

    #[test]
    fn non_generic_effect_digest_is_backward_compatible_and_generic_differs() {
        use crate::lang::hash::{CanonEncode, CanonSink as AstSink};

        let plain_src = "effect Plain { fn op(x: U64) -> U64; }";
        let plain_ast = crate::lang::parser::parse_program(plain_src).expect("parse plain");
        let crate::lang::ast::TopItem::Effect(plain_decl) = &plain_ast.items[0] else {
            panic!("expected effect");
        };
        let mut actual_ast = AstSink::new(b"test");
        plain_decl.canon_encode(&mut actual_ast);
        let mut legacy_ast = AstSink::new(b"test");
        legacy_ast.write_str(&plain_decl.name);
        legacy_ast.write_slice(&plain_decl.fns);
        legacy_ast.write_slice(&plain_decl.laws);
        assert_eq!(
            actual_ast.finish(),
            legacy_ast.finish(),
            "non-generic effect AST digest must be byte-identical to legacy encoding"
        );

        let plain_core = elaborate_spec(plain_src).expect("elaborate plain");
        let plain_hook = &plain_core.hooks[0];
        let mut actual_core = CanonSink::new(b"test");
        encode_hook_interface(&mut actual_core, plain_hook);
        let mut legacy_core = CanonSink::new(b"test");
        legacy_core.write_tag(4);
        legacy_core.write_decl(&plain_hook.name);
        legacy_core.write_usize(plain_hook.fns.len());
        let empty_renamer = generic_param_renamer(&[]);
        for f in &plain_hook.fns {
            encode_hook_fn_sig(&mut legacy_core, f, &empty_renamer);
        }
        assert_eq!(
            actual_core.finish(),
            legacy_core.finish(),
            "non-generic effect Core interface digest must be byte-identical to legacy encoding"
        );

        let non_generic = elaborate_spec("effect Formatter { fn fmt(s: Str) -> Str; }")
            .expect("elaborate non-generic");
        let generic_a = elaborate_spec(
            "effect Formatter<Ast> { fn parse(s: Str) -> Option<Ast>; fn fmt(s: Str) -> Str; }",
        )
        .expect("elaborate generic Ast");
        let generic_b = elaborate_spec(
            "effect Formatter<Doc> { fn parse(s: Str) -> Option<Doc>; fn fmt(s: Str) -> Str; }",
        )
        .expect("elaborate generic Doc");
        let generic_same_sig =
            elaborate_spec("effect Formatter<Ast> { fn fmt(s: Str) -> Str; }")
                .expect("elaborate generic same sig");

        assert_ne!(
            non_generic.semantic_digest,
            generic_same_sig.semantic_digest,
            "generic effect<T> must produce a distinct digest from non-generic effect"
        );
        assert_eq!(
            generic_a.semantic_digest,
            generic_b.semantic_digest,
            "generic effect Core digest must be alpha-equivalent and deterministic"
        );
    }

    #[test]
    fn synthesized_tool_fns_are_excluded_from_world1_digest_and_defs() {
        let core = elaborate_spec(
            r"
pub effect Echo {
    fn ping(x: U64) -> U64;
}
fn do_ping(x: U64) -> U64 { x + 1 }
pub machine EchoTool : Echo {
    rule ping = do_ping;
}
",
        )
        .expect("elaborate stateless tool machine");
        assert!(
            core.fns
                .iter()
                .any(|f| f.name == "__tool__EchoTool__ping" && f.origin == FnOrigin::Synthesized),
            "CoreProgram.fns must retain __tool__EchoTool__ping for evaluators and prove.rs"
        );

        let table = core.digest_table();
        assert!(
            !table
                .defs
                .contains_key(&(DeclNamespace::Value, "__tool__EchoTool__ping".to_owned())),
            "__tool__EchoTool__ping must not appear in CoreDigestTable.defs"
        );

        let mut stripped = (*core).clone();
        stripped.fns.retain(|f| !is_synthesized_tool_fn(f));
        let stripped_table = compute_digest_table(&stripped);
        assert_eq!(
            table.world1_digest, stripped_table.world1_digest,
            "world1_digest must be invariant to synthesized __tool__ functions"
        );
        assert_eq!(table.defs, stripped_table.defs);
    }
}
