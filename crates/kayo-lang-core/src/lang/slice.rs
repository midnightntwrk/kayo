#![forbid(unsafe_code)]
//! Verification-side tree-shaking: [`CoreProgram::slice`] keeps exactly the World-1 declarations
//! a backend profile can observe from a set of roots, following the typed
//! [`EdgeSet`] dependency graph of the [`CoreDigestTable`].
//!
//! Selection is per [`SliceProfile`]; the sliced program is then closed under every
//! well-formedness edge so it reseals as a self-contained [`CoreProgram`]. Each reachable
//! `machine`, `grammar`, `struct` and `enum` is one declaration and is therefore kept atomically;
//! a reachable `mapping` keeps its synthesized `*_encode` / `*_decode` functions with it.
//! Declarations are emitted in transitive-digest order, so the slice never depends on source order.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use kayo_cas_core::v2::EdgeSet;

use crate::lang::core_hash::CoreDigestTable;
use crate::lang::core_ir::{
    CoreLawGroup, CoreProgram, CoreProgramData, DeclKey, DeclNamespace, FnOrigin, StructOrigin,
};
use crate::lang::span::LangError;

/// Backend profile selecting which typed edges [`CoreProgram::slice`] follows.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SliceProfile {
    /// Reference evaluator (`CoreEval`).
    Eval,
    /// Native code generation.
    Native,
    /// Z3 lowering: only activated `law_group`s, honouring `using .. except { .. }` exclusions.
    Z3,
    /// Lean emission.
    Lean,
    /// `trust-ledger.toml`: only executed hooks and assumed `premise`s.
    TrustLedger,
}

const TRUST_LEDGER_TRAVERSAL: EdgeSet = EdgeSet::IFACE
    .union(EdgeSet::SEM)
    .union(EdgeSet::CONFORM)
    .union(EdgeSet::EFFECT)
    .union(EdgeSet::HOOK_EXEC)
    .union(EdgeSet::INST_TEMPLATE)
    .union(EdgeSet::INST_ARG)
    .union(EdgeSet::LAW_USE)
    .union(EdgeSet::PROOF)
    .union(EdgeSet::REF_IMPL)
    .union(EdgeSet::REF_SPEC);

/// Edges whose targets a kept declaration must see to reseal.
const WELL_FORMED: EdgeSet = EdgeSet::from_bits_truncate(
    EdgeSet::DEFINED_MASK & !(EdgeSet::TEST.bits() | EdgeSet::IMPORT_ALL.bits()),
);

/// Well-formedness edges for the trust-ledger program, which never pulls a hook in as support.
const TRUST_LEDGER_SUPPORT: EdgeSet = EdgeSet::from_bits_truncate(
    WELL_FORMED.bits()
        & !(EdgeSet::HOOK_IFACE.bits() | EdgeSet::HOOK_EXEC.bits() | EdgeSet::EFFECT.bits()),
);

impl SliceProfile {
    /// Typed edges this profile follows from its roots.
    #[must_use]
    pub const fn follows(self) -> EdgeSet {
        match self {
            Self::Eval | Self::Native => EdgeSet::SEM
                .union(EdgeSet::CONFORM)
                .union(EdgeSet::EFFECT)
                .union(EdgeSet::HOOK_EXEC)
                .union(EdgeSet::INST_TEMPLATE)
                .union(EdgeSet::INST_ARG),
            Self::Z3 => EdgeSet::SEM
                .union(EdgeSet::CONFORM)
                .union(EdgeSet::LAW_USE)
                .union(EdgeSet::PROOF)
                .union(EdgeSet::REF_IMPL)
                .union(EdgeSet::REF_SPEC),
            Self::Lean => EdgeSet::IFACE
                .union(EdgeSet::SEM)
                .union(EdgeSet::CONFORM)
                .union(EdgeSet::EFFECT)
                .union(EdgeSet::HOOK_IFACE)
                .union(EdgeSet::LAW_USE)
                .union(EdgeSet::PROOF)
                .union(EdgeSet::REF_IMPL)
                .union(EdgeSet::REF_SPEC)
                .union(EdgeSet::IMPORT_ALL),
            Self::TrustLedger => TRUST_LEDGER_TRAVERSAL,
        }
    }

    const fn honours_except(self) -> bool {
        matches!(self, Self::Z3 | Self::TrustLedger)
    }
}

/// Exact profile selection plus the member laws each kept `law_group` drops.
struct Selection {
    keys: BTreeSet<DeclKey>,
    dropped_members: BTreeMap<String, BTreeSet<String>>,
    /// Hooks kept for their signatures only: no proof edge activates their laws.
    lawless_hooks: BTreeSet<String>,
}

impl CoreProgram {
    /// Declarations `profile` selects from `roots` (before well-formedness support is added).
    ///
    /// For [`SliceProfile::TrustLedger`] this is exactly the ledger: hooks reached through an
    /// executable [`EdgeSet::HOOK_EXEC`] call, `premise` laws, and `law_group`s that still contain a
    /// `premise` after `using .. except { .. }` exclusions. A hook only named in a header or
    /// `abi` row ([`EdgeSet::HOOK_IFACE`]) is never selected.
    #[must_use]
    pub fn slice_keys(&self, roots: &[DeclKey], profile: SliceProfile) -> BTreeSet<DeclKey> {
        let table = self.table();
        select(self, &table, roots, profile).keys
    }

    /// Tree-shakes this program to the declarations `profile` observes from `roots` and reseals
    /// it as a self-contained, digest-ordered [`CoreProgram`] without World-2 tests or queries.
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] if the sliced program fails to reseal.
    pub fn try_slice(&self, roots: &[DeclKey], profile: SliceProfile) -> Result<Self, LangError> {
        let table = self.table();
        let selection = select(self, &table, roots, profile);
        if profile == SliceProfile::TrustLedger {
            let minimal = materialize(self, &table, &selection, TRUST_LEDGER_SUPPORT);
            if minimal.is_ok() {
                return minimal;
            }
        }
        materialize(self, &table, &selection, WELL_FORMED)
    }

    /// Infallible [`CoreProgram::try_slice`].
    ///
    /// A slice is closed under every well-formedness edge of a sealed program, so resealing only
    /// fails on an internal dependency-collection defect; in that case this returns the program
    /// unsliced (and fails a debug assertion).
    #[must_use]
    pub fn slice(&self, roots: &[DeclKey], profile: SliceProfile) -> Self {
        let sliced = self.try_slice(roots, profile);
        debug_assert!(sliced.is_ok(), "slice failed to reseal: {sliced:?}");
        sliced.unwrap_or_else(|_| self.clone())
    }

    fn table(&self) -> Cow<'_, CoreDigestTable> {
        self.digest_table_cached()
            .map_or_else(|| Cow::Owned(self.digest_table()), Cow::Borrowed)
    }
}

fn select(
    program: &CoreProgramData,
    table: &CoreDigestTable,
    roots: &[DeclKey],
    profile: SliceProfile,
) -> Selection {
    let reached = table.reach(roots, profile.follows());
    let root_set: BTreeSet<&DeclKey> = roots.iter().collect();
    let dropped_members = if profile.honours_except() {
        excluded_members(program, &reached.keys().cloned().collect(), &root_set)
    } else {
        BTreeMap::new()
    };
    let lawless_hooks = if profile == SliceProfile::Z3 {
        let activates = EdgeSet::LAW_USE.union(EdgeSet::PROOF);
        program
            .hooks
            .iter()
            .map(|h| (DeclNamespace::Effect, h.name.clone()))
            .filter(|key| {
                !root_set.contains(key) && reached.get(key).is_none_or(|e| !e.intersects(activates))
            })
            .map(|(_, name)| name)
            .collect()
    } else {
        BTreeSet::new()
    };
    let keys = if profile == SliceProfile::TrustLedger {
        reached
            .iter()
            .filter(|(key, edges)| match key.0 {
                DeclNamespace::Effect => {
                    edges.contains(EdgeSet::HOOK_EXEC) || root_set.contains(key)
                }
                DeclNamespace::Law => program.laws.iter().any(|l| l.name == key.1 && l.is_premise),
                DeclNamespace::LawGroup => program.law_groups.iter().any(|g| {
                    g.name == key.1
                        && g.laws.iter().any(|l| {
                            l.is_premise
                                && !dropped_members
                                    .get(&g.name)
                                    .is_some_and(|d| d.contains(&l.name))
                        })
                }),
                DeclNamespace::Constant
                | DeclNamespace::Value
                | DeclNamespace::Query
                | DeclNamespace::Type
                | DeclNamespace::Machine
                | DeclNamespace::Grammar
                | DeclNamespace::Mapping
                | DeclNamespace::Tapes
                | DeclNamespace::Tokens
                | DeclNamespace::Abi
                | DeclNamespace::Refinement
                | DeclNamespace::Relation => false,
            })
            .map(|(key, _)| key.clone())
            .collect()
    } else {
        reached.into_keys().collect()
    };
    Selection {
        keys,
        dropped_members,
        lawless_hooks,
    }
}

/// Member laws of each reached `law_group` excluded by every reached activation. A group that is
/// itself a root, or is reached without any `using` activation, keeps all of its members.
fn excluded_members(
    program: &CoreProgramData,
    reached: &BTreeSet<DeclKey>,
    roots: &BTreeSet<&DeclKey>,
) -> BTreeMap<String, BTreeSet<String>> {
    let is_reached = |ns: DeclNamespace, name: &str| reached.contains(&(ns, name.to_owned()));
    let laws = program
        .laws
        .iter()
        .filter(|l| is_reached(DeclNamespace::Law, &l.name))
        .flat_map(|l| &l.using_groups);
    let members = program
        .law_groups
        .iter()
        .filter(|g| is_reached(DeclNamespace::LawGroup, &g.name))
        .flat_map(|g| &g.laws)
        .flat_map(|l| &l.using_groups);
    let refinements = program
        .refinements
        .iter()
        .filter(|r| is_reached(DeclNamespace::Refinement, &r.name))
        .flat_map(|r| &r.using_groups);
    let mut activations: BTreeMap<&str, Vec<&[String]>> = BTreeMap::new();
    for using in laws.chain(members).chain(refinements) {
        activations
            .entry(using.group.as_str())
            .or_default()
            .push(&using.except);
    }
    let mut out = BTreeMap::new();
    for group in &program.law_groups {
        let key = (DeclNamespace::LawGroup, group.name.clone());
        if !reached.contains(&key) || roots.contains(&key) {
            continue;
        }
        let Some(acts) = activations.get(group.name.as_str()) else {
            continue;
        };
        let dropped: BTreeSet<String> = group
            .laws
            .iter()
            .filter(|l| acts.iter().all(|except| except.contains(&l.name)))
            .map(|l| l.name.clone())
            .collect();
        if !dropped.is_empty() {
            out.insert(group.name.clone(), dropped);
        }
    }
    out
}

/// Closes `keys` under `support` edges and atomic `mapping` units until a fixpoint. A machine that
/// is the argument of a generic declaration keeps its representation, which instantiation puts in
/// place of the parameter.
fn close(
    program: &CoreProgramData,
    table: &CoreDigestTable,
    keys: &BTreeSet<DeclKey>,
    support: EdgeSet,
) -> BTreeSet<DeclKey> {
    let mut kept = keys.clone();
    loop {
        let roots: Vec<DeclKey> = kept.iter().cloned().collect();
        let reached = table.reach(&roots, support);
        let is_arg = |machine: &str| {
            let key = (DeclNamespace::Machine, machine.to_owned());
            let edges = |k| table.typed_deps.get(k).and_then(|deps| deps.get(&key));
            reached
                .keys()
                .filter_map(edges)
                .any(|e| e.intersects(EdgeSet::INST_ARG))
        };
        let reprs: Vec<_> = (program.origins.structs.iter())
            .filter(|(_, o)| matches!(o, StructOrigin::MachineInst(i) if is_arg(&i.source)))
            .map(|(repr, _)| (DeclNamespace::Type, repr.clone()))
            .collect();
        let mut next: BTreeSet<DeclKey> = reached.into_keys().chain(reprs).collect();
        for f in &program.fns {
            if let FnOrigin::Mapping { mapping, .. } = &f.origin
                && next.contains(&(DeclNamespace::Mapping, mapping.clone()))
            {
                next.insert((DeclNamespace::Value, f.name.clone()));
            }
        }
        if next == kept {
            return kept;
        }
        kept = next;
    }
}

fn drop_unselected_laws(d: &mut CoreProgramData, selection: &Selection) {
    for hook in &mut d.hooks {
        if selection.lawless_hooks.contains(&hook.name) {
            hook.laws.clear();
        }
    }
    for group in &mut d.law_groups {
        trim_group(group, selection.dropped_members.get(&group.name));
    }
}

fn materialize(
    program: &CoreProgram,
    table: &CoreDigestTable,
    selection: &Selection,
    support: EdgeSet,
) -> Result<CoreProgram, LangError> {
    let kept = close(program, table, &selection.keys, support);
    let order = |key: &DeclKey| (table.defs.get(key).map(|d| d.transitive), key.1.clone());
    program.try_reseal(|d| {
        fn keep<T>(
            items: &mut Vec<T>,
            ns: DeclNamespace,
            name: fn(&T) -> &str,
            kept: &BTreeSet<DeclKey>,
            order: &impl Fn(&DeclKey) -> (Option<kayo_cas_core::ContentDigest>, String),
        ) {
            items.retain(|item| kept.contains(&(ns, name(item).to_owned())));
            items.sort_by_cached_key(|item| order(&(ns, name(item).to_owned())));
        }
        keep(
            &mut d.structs,
            DeclNamespace::Type,
            |x| &x.name,
            &kept,
            &order,
        );
        keep(
            &mut d.enums,
            DeclNamespace::Type,
            |x| &x.name,
            &kept,
            &order,
        );
        keep(
            &mut d.consts,
            DeclNamespace::Constant,
            |x| &x.name,
            &kept,
            &order,
        );
        keep(
            &mut d.hooks,
            DeclNamespace::Effect,
            |x| &x.name,
            &kept,
            &order,
        );
        keep(&mut d.abis, DeclNamespace::Abi, |x| &x.name, &kept, &order);
        keep(&mut d.fns, DeclNamespace::Value, |x| &x.name, &kept, &order);
        keep(
            &mut d.mappings,
            DeclNamespace::Mapping,
            |x| &x.name,
            &kept,
            &order,
        );
        keep(
            &mut d.grammars,
            DeclNamespace::Grammar,
            |x| &x.name,
            &kept,
            &order,
        );
        keep(
            &mut d.machines,
            DeclNamespace::Machine,
            |x| &x.name,
            &kept,
            &order,
        );
        keep(&mut d.laws, DeclNamespace::Law, |x| &x.name, &kept, &order);
        keep(
            &mut d.law_groups,
            DeclNamespace::LawGroup,
            |x| &x.name,
            &kept,
            &order,
        );
        keep(
            &mut d.use_law_groups,
            DeclNamespace::LawGroup,
            |x| &x.name,
            &kept,
            &order,
        );
        keep(
            &mut d.relations,
            DeclNamespace::Relation,
            |x| &x.name,
            &kept,
            &order,
        );
        keep(
            &mut d.refinements,
            DeclNamespace::Refinement,
            |x| &x.name,
            &kept,
            &order,
        );
        drop_unselected_laws(d, selection);
        d.tests.clear();
        d.queries.clear();
        d.pub_decls.retain(|k| kept.contains(k));
    })
}

fn trim_group(group: &mut CoreLawGroup, dropped: Option<&BTreeSet<String>>) {
    if let Some(dropped) = dropped {
        group.laws.retain(|l| !dropped.contains(&l.name));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::core_ir::CoreUsingLawGroup;
    use crate::lang::elaborate_spec;
    use crate::lang::load_and_elaborate_with_overrides;
    use crate::lang::resolve::fixtures::{
        APP_MAIN, TempWorkspace, default_math, stdlib_math, two_package,
    };

    fn key(ns: DeclNamespace, name: &str) -> DeclKey {
        (ns, name.to_owned())
    }

    fn names<T>(items: &[T], name: fn(&T) -> &str) -> Vec<String> {
        let mut out: Vec<String> = items.iter().map(|i| name(i).to_owned()).collect();
        out.sort();
        out
    }

    const PROFILES: [SliceProfile; 5] = [
        SliceProfile::Eval,
        SliceProfile::Native,
        SliceProfile::Z3,
        SliceProfile::Lean,
        SliceProfile::TrustLedger,
    ];

    struct Snapshot {
        pins: Vec<kayo_cas_core::v2::ImportPin>,
        slices: Vec<CoreProgram>,
    }

    fn snapshot(entry: &std::path::Path) -> Snapshot {
        let (_, core) =
            load_and_elaborate_with_overrides(entry, &BTreeMap::new()).expect("workspace loads");
        let roots = [key(DeclNamespace::Value, "bump")];
        Snapshot {
            pins: core.digest_table().import_pins_for(&roots, "stdlib"),
            slices: PROFILES
                .iter()
                .map(|p| core.try_slice(&roots, *p).expect("slice reseals"))
                .collect(),
        }
    }

    #[test]
    fn z3_slice_keeps_hook_laws_only_through_proof_edges() {
        let core = elaborate_spec(
            "effect H { fn get(x: U8) -> U8; law bounded: forall x: U8. get(x) <= 9; }\n\
             fn f(x: U8) -> U8 { H::get(x) }\n\
             law l: forall x: U8. f(x) == f(x);\n",
        )
        .expect("elaborates");
        let hook_laws = |root: DeclKey, profile| {
            let sliced = core.try_slice(&[root], profile).expect("slice");
            sliced
                .hooks
                .iter()
                .map(|h| h.laws.len())
                .collect::<Vec<_>>()
        };
        let law = || key(DeclNamespace::Law, "l");
        assert_eq!(hook_laws(law(), SliceProfile::Z3), [0]);
        assert_eq!(hook_laws(law(), SliceProfile::Lean), [1]);
        assert_eq!(
            hook_laws(key(DeclNamespace::Effect, "H"), SliceProfile::Z3),
            [1]
        );
    }

    #[test]
    fn editing_unused_dependency_decls_changes_no_consumer_pin_or_slice() {
        let ws = TempWorkspace::new("shake");
        let entry = two_package(&ws, &default_math(), APP_MAIN);
        let base = snapshot(&entry);

        assert_eq!(base.pins.len(), 1, "{:?}", base.pins);
        let pin = &base.pins[0];
        assert_eq!(pin.decl_path, "math::add_wrapping#fn");
        assert_eq!(pin.edges, EdgeSet::SEM);
        assert!(pin.def_semantic.is_some());
        pin.validate().expect("valid pin");

        for (profile, sliced) in PROFILES.iter().zip(&base.slices) {
            let expected: &[&str] = if *profile == SliceProfile::TrustLedger {
                &[]
            } else {
                &["add_wrapping", "bump"]
            };
            assert_eq!(names(&sliced.fns, |f| &f.name), expected, "{profile:?}");
            assert!(
                sliced.hooks.is_empty(),
                "{profile:?} must not contain Keccak"
            );
            assert!(
                sliced.laws.is_empty(),
                "{profile:?} must not contain ambient laws"
            );
            assert!(sliced.tests.is_empty() && sliced.queries.is_empty());
        }
        let entry_core = load_and_elaborate_with_overrides(&entry, &BTreeMap::new())
            .expect("load")
            .1;
        let roots = [key(DeclNamespace::Value, "bump")];
        assert!(
            entry_core.hooks.iter().any(|h| h.name == "Keccak"),
            "Keccak is loaded"
        );
        assert!(entry_core.laws.iter().any(|l| l.name == "sqrt_bounded"));
        assert!(
            entry_core
                .slice_keys(&roots, SliceProfile::TrustLedger)
                .is_empty()
        );

        for (what, math) in [
            ("sqrt body", stdlib_math("a + b", "x / 3", "x: U64", "x")),
            (
                "keccak256 signature",
                stdlib_math("a + b", "x / 2", "x: U64, salt: U64", "x, x"),
            ),
        ] {
            ws.write("stdlib/src/math.kayo", &math);
            let edited = snapshot(&entry);
            assert_eq!(edited.pins, base.pins, "editing {what} moved an import pin");
            for (i, profile) in PROFILES.iter().enumerate() {
                assert_eq!(
                    edited.slices[i], base.slices[i],
                    "editing {what} changed the {profile:?} slice"
                );
                assert_eq!(
                    edited.slices[i].semantic_digest, base.slices[i].semantic_digest,
                    "{what} / {profile:?}"
                );
            }
        }

        ws.write(
            "stdlib/src/math.kayo",
            &stdlib_math("b + a", "x / 2", "x: U64", "x"),
        );
        let used_edit = snapshot(&entry);
        assert_eq!(used_edit.pins[0].def_interface, base.pins[0].def_interface);
        assert_ne!(used_edit.pins[0].def_semantic, base.pins[0].def_semantic);
        assert_ne!(
            used_edit.slices[0].semantic_digest,
            base.slices[0].semantic_digest
        );
    }

    const HOOKS: &str = r"
        effect Crypto { fn hash(x: U64) -> U64; }
        machine Cpu [Crypto] {
            tapes { x: U64, }
            rule step() { x: v => v + 1, }
        }
        fn hashed(x: U64) -> U64 { Crypto::hash(x) }
        fn unused(x: U64) -> U64 { x * 2 }
        test t { hashed(1) }
    ";

    #[test]
    fn hook_signature_mention_never_reaches_trust_ledger_but_calls_do() {
        let core = elaborate_spec(HOOKS).expect("elaborate");
        let cpu = [key(DeclNamespace::Machine, "Cpu")];
        let crypto = key(DeclNamespace::Effect, "Crypto");

        assert!(
            !core
                .slice_keys(&cpu, SliceProfile::TrustLedger)
                .contains(&crypto)
        );
        assert!(!core.slice_keys(&cpu, SliceProfile::Eval).contains(&crypto));
        assert!(!core.slice_keys(&cpu, SliceProfile::Z3).contains(&crypto));
        assert!(core.slice_keys(&cpu, SliceProfile::Lean).contains(&crypto));
        let ledger = core
            .try_slice(&cpu, SliceProfile::TrustLedger)
            .expect("ledger");
        assert!(ledger.hooks.is_empty(), "{:?}", ledger.hooks);

        let hashed = [key(DeclNamespace::Value, "hashed")];
        assert_eq!(
            core.slice_keys(&hashed, SliceProfile::TrustLedger),
            BTreeSet::from([crypto.clone()])
        );
        let ledger = core
            .try_slice(&hashed, SliceProfile::TrustLedger)
            .expect("ledger");
        assert_eq!(names(&ledger.hooks, |h| &h.name), ["Crypto"]);
        let eval = core.try_slice(&hashed, SliceProfile::Eval).expect("eval");
        assert_eq!(names(&eval.fns, |f| &f.name), ["hashed"]);
        assert_eq!(names(&eval.hooks, |h| &h.name), ["Crypto"]);
        assert!(eval.machines.is_empty());

        let machine = core
            .try_slice(&cpu, SliceProfile::Eval)
            .expect("machine slice");
        assert_eq!(names(&machine.machines, |m| &m.name), ["Cpu"]);
        assert_eq!(
            machine.machines[0].rules.len(),
            1,
            "machines are kept atomically"
        );
        assert!(machine.fns.is_empty());
    }

    #[test]
    fn slices_are_digest_ordered_and_independent_of_source_order() {
        let a = elaborate_spec(
            "fn a(x: U64) -> U64 { b(x) + c(x) }\nfn b(x: U64) -> U64 { x }\nfn c(x: U64) -> U64 { x + 1 }\n",
        )
        .expect("a");
        let b = elaborate_spec(
            "fn c(x: U64) -> U64 { x + 1 }\nfn b(x: U64) -> U64 { x }\nfn a(x: U64) -> U64 { b(x) + c(x) }\n",
        )
        .expect("b");
        let roots = [key(DeclNamespace::Value, "a")];
        let sa = a.slice(&roots, SliceProfile::Native);
        let sb = b.slice(&roots, SliceProfile::Native);
        assert_eq!(
            sa.fns.iter().map(|f| &f.name).collect::<Vec<_>>(),
            sb.fns.iter().map(|f| &f.name).collect::<Vec<_>>()
        );
        assert_eq!(sa.semantic_digest, sb.semantic_digest);
    }

    #[test]
    fn z3_slice_keeps_proof_only_relation_named_by_refinement_map() {
        let core = elaborate_spec(
            "machine A { tapes { acc: U64, } rule step { acc: a => a + 1, } }\n\
             machine B { tapes { acc: U64, } rule step { acc: a => a + 2, } }\n\
             #[proof_only] relation r(a: A, b: B);\n\
             refinement R : A => B { map = r; }\n",
        )
        .expect("elaborates");
        let root = [key(DeclNamespace::Refinement, "R")];
        assert!(
            core.digest_table()
                .edge(&root[0], &key(DeclNamespace::Relation, "r"))
                .contains(EdgeSet::SEM)
        );
        for profile in [SliceProfile::Z3, SliceProfile::Lean, SliceProfile::Eval] {
            let sliced = core.try_slice(&root, profile).expect("slice reseals");
            assert_eq!(names(&sliced.relations, |r| &r.name), ["r"], "{profile:?}");
            assert_eq!(
                names(&sliced.refinements, |r| &r.name),
                ["R"],
                "{profile:?}"
            );
            assert_eq!(sliced, core.slice(&root, profile));
        }
    }

    /// `law_group` is not lowered from source yet, so the group is attached to Core-IR directly.
    fn law_group_program(except: &[&str]) -> CoreProgram {
        let base = elaborate_spec(
            r"
            fn add(a: U64, b: U64) -> U64 { a + b }
            law add_comm: forall a: U64. add(a, 1) == add(1, a);
            law add_zero: forall a: U64. add(a, 0) == a;
            law lonely: forall a: U64. add(a, a) == add(a, a);
            law user: forall x: U64. add(x, 0) == x;
            law ambient: forall x: U64. add(x, 2) == add(2, x);
            ",
        )
        .expect("elaborate");
        let except: Vec<String> = except.iter().map(|s| (*s).to_owned()).collect();
        base.try_reseal(|d| {
            let mut take = |name: &str| {
                let pos = d.laws.iter().position(|l| l.name == name).expect("law");
                d.laws.remove(pos)
            };
            let comm = take("add_comm");
            let mut zero = take("add_zero");
            zero.is_premise = true;
            let mut lonely = take("lonely");
            lonely.is_premise = true;
            d.law_groups.push(CoreLawGroup {
                name: "arith".to_owned(),
                version: "1.0.0".to_owned(),
                laws: vec![comm, zero],
            });
            d.law_groups.push(CoreLawGroup {
                name: "unused".to_owned(),
                version: "1.0.0".to_owned(),
                laws: vec![lonely],
            });
            let user = d.laws.iter_mut().find(|l| l.name == "user").expect("user");
            user.using_groups = vec![CoreUsingLawGroup {
                group: "arith".to_owned(),
                version: "1.0.0".to_owned(),
                except,
            }];
            let ambient = d
                .laws
                .iter_mut()
                .find(|l| l.name == "ambient")
                .expect("ambient");
            ambient.is_premise = true;
        })
        .expect("reseal with law groups")
    }

    #[test]
    fn z3_and_trust_ledger_follow_only_activated_groups_and_honour_except() {
        let user = [key(DeclNamespace::Law, "user")];
        let arith = key(DeclNamespace::LawGroup, "arith");

        let core = law_group_program(&["add_zero"]);
        let table = core.digest_table();
        assert_eq!(table.edge(&user[0], &arith), EdgeSet::LAW_USE);

        let z3 = core.slice_keys(&user, SliceProfile::Z3);
        assert!(z3.contains(&arith));
        assert!(!z3.contains(&key(DeclNamespace::LawGroup, "unused")));
        assert!(!z3.contains(&key(DeclNamespace::Law, "ambient")));
        assert!(!core.slice_keys(&user, SliceProfile::Eval).contains(&arith));

        let sliced = core.try_slice(&user, SliceProfile::Z3).expect("z3 slice");
        assert_eq!(names(&sliced.law_groups, |g| &g.name), ["arith"]);
        assert_eq!(names(&sliced.law_groups[0].laws, |l| &l.name), ["add_comm"]);
        assert_eq!(names(&sliced.laws, |l| &l.name), ["user"]);
        let lean = core
            .try_slice(&user, SliceProfile::Lean)
            .expect("lean slice");
        assert_eq!(
            lean.law_groups[0].laws.len(),
            2,
            "Lean keeps the group as written"
        );

        assert!(core.slice_keys(&user, SliceProfile::TrustLedger).is_empty());

        let core = law_group_program(&[]);
        assert_eq!(
            core.slice_keys(&user, SliceProfile::TrustLedger),
            BTreeSet::from([arith])
        );
        let ambient = [key(DeclNamespace::Law, "ambient")];
        assert_eq!(
            core.slice_keys(&ambient, SliceProfile::TrustLedger),
            BTreeSet::from([ambient[0].clone()])
        );
    }
}
