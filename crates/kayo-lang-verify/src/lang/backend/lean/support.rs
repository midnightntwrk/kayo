//! The one gate that decides whether the Lean backends lower a program.
//!
//! Every construct that the Lean backends refuse is a variant of [`LeanUnsupported`], and
//! [`check_lean_support`] finds it before any Lean is emitted. The refusals that depend on the
//! `Sem` configuration of a machine are found by the same traversal that lowers it, in
//! [`super::v2`].

use super::functions::{TypeCtx, refuse_const_generic_fuel};
use super::wf::law_premises;
use super::{machine, reserved};
use crate::lang::analyze::BounceReason;
use crate::lang::core_ir::CoreProgram;
use crate::lang::instantiate::InstantiationSpec;
use crate::lang::span::LangError;
use std::borrow::Cow;
use std::fmt;

/// What the emitted Lean is for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeanProfile {
    /// Lean v1: definitions that `lean --run` executes, with a fuel dispatcher.
    Exec,
    /// `kayo2lean v2`: a refinement package, without fuel, grammars or mappings.
    Refine,
}

/// Which closed instances a Lean emission lowers instead of the generic declarations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeanClosingPolicy {
    /// The program as written, with its generic declarations.
    Open,
    /// The program and the closed instances that it names.
    ClosedUses,
    /// Only the closed instances that evaluation reaches.
    Executable,
}

impl LeanClosingPolicy {
    /// Name of the policy in `manifest.json`.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Open => "open",
            Self::ClosedUses => "closed-uses",
            Self::Executable => "executable",
        }
    }

    /// The program that an emission of `core` under this policy lowers.
    ///
    /// # Errors
    /// Returns the [`LangError`] of [`CoreProgram::instantiate`] or [`CoreProgram::executable`].
    pub fn close(self, core: &CoreProgram) -> Result<Cow<'_, CoreProgram>, LangError> {
        match self {
            Self::Open => Ok(Cow::Borrowed(core)),
            Self::ClosedUses => {
                let uses = InstantiationSpec::closed_uses(core);
                if uses.is_empty() {
                    Ok(Cow::Borrowed(core))
                } else {
                    core.instantiate(&uses).map(Cow::Owned)
                }
            }
            Self::Executable => core.executable().map(Cow::Borrowed),
        }
    }
}

/// What of a machine mentions a const `Nat` parameter of the machine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstGenericUse {
    /// A tape, state, event type or rule, with its kind.
    Member(String),
    /// A law over the steps or runs of the machine.
    Law(String),
}

/// A construct that a Lean backend does not lower.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LeanUnsupported {
    /// A const-generic function in a fuel group.
    ConstGenericFuelFn {
        /// The function.
        function: String,
        /// Tag of its fuel group.
        group: String,
    },
    /// A machine or law that mentions a const `Nat` parameter of the machine.
    ConstGenericMachine {
        /// The machine.
        machine: String,
        /// Where the parameter is mentioned.
        mention: ConstGenericUse,
    },
    /// Functions that need fuel.
    FuelBounded {
        /// The recursive functions that need it.
        functions: Vec<String>,
        /// The rule that keeps a Core-structural function among them from Lean's structural
        /// recursion.
        bounce: Option<BounceReason>,
    },
    /// Data types that refer to a machine.
    MachineDataTypes(Vec<String>),
    /// A grammar.
    Grammar(String),
    /// A mapping.
    Mapping(String),
    /// A law statement that needs fuel.
    LawNeedsFuel(String),
    /// A refinement with a crash clause.
    CrashRefinement(String),
    /// A refinement over a const `Nat` parameter.
    ConstGenericRefinement {
        /// The refinement.
        refinement: String,
        /// The parameter.
        parameter: String,
    },
    /// A machine of a refinement that declares extern hooks.
    MachineHooks(String),
    /// A machine of a refinement whose rules reach an extern hook or a machine run.
    MachineReachesHook {
        /// The machine.
        machine: String,
        /// What the rules reach.
        hook: String,
    },
    /// A `Pool` tape of machines, given by its Lean element type.
    MachinePoolTape(String),
    /// A state set of a machine, given in Lean, that no Lean predicate states.
    StateSet(String),
    /// A side of a refinement with a state set of its own.
    RestrictedSide {
        /// The refinement.
        refinement: String,
        /// The machine.
        machine: String,
    },
    /// Two sides of a refinement that restrict the arguments of one machine differently.
    ConflictingSides {
        /// The refinement.
        refinement: String,
        /// The machine.
        machine: String,
    },
    /// A recursive type, given in Lean, that reaches a `Map` or `Set` of a configuration or a
    /// machine state set.
    RecursiveCollection(String),
    /// A refusal of a check that is shared with other backends or that reports source names.
    Shared(LangError),
}

impl fmt::Display for LeanUnsupported {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ConstGenericFuelFn { function, group } => write!(
                f,
                "const-generic-fuel-fn: const-generic fn `{function}` is in fuel group `{group}`, which Lean v1 does not lower for an open const `Nat` parameter"
            ),
            Self::ConstGenericMachine { machine, mention } => match mention {
                ConstGenericUse::Member(what) => write!(
                    f,
                    "const-generic-machine: {what} of machine `{machine}` mentions a const `Nat` parameter of the machine, which Lean v1 does not lower"
                ),
                ConstGenericUse::Law(law) => write!(
                    f,
                    "const-generic-machine: law `{law}` over machine `{machine}` mentions a const `Nat` parameter of the machine, which Lean does not lower"
                ),
            },
            Self::FuelBounded { functions, bounce } => {
                write!(
                    f,
                    "kayo2lean v2 does not lower fuel-bounded functions yet: `{}`",
                    functions.join("`, `")
                )?;
                bounce.iter().try_for_each(|b| write!(f, " ({b})"))
            }
            Self::MachineDataTypes(types) => write!(
                f,
                "kayo2lean v2 does not lower data types that refer to machines yet: `{}`",
                types.join("`, `")
            ),
            Self::Grammar(name) => write!(f, "kayo2lean v2 does not lower grammar `{name}` yet"),
            Self::Mapping(name) => write!(f, "kayo2lean v2 does not lower mapping `{name}` yet"),
            Self::LawNeedsFuel(law) => write!(
                f,
                "law `{law}` needs fuel, which kayo2lean v2 statements do not support"
            ),
            Self::CrashRefinement(name) => {
                write!(
                    f,
                    "kayo2lean v2 does not lower crash refinement `{name}` yet"
                )
            }
            Self::ConstGenericRefinement {
                refinement,
                parameter,
            } => write!(
                f,
                "kayo2lean v2 does not lower const-generic refinement `{refinement}<{parameter}>` yet"
            ),
            Self::MachineHooks(machine) => write!(
                f,
                "kayo2lean v2 does not lower machine `{machine}` with extern hooks into a Sem yet"
            ),
            Self::MachineReachesHook { machine, hook } => write!(
                f,
                "kayo2lean v2 does not lower machine `{machine}` into a Sem: its rules reach {hook}"
            ),
            Self::MachinePoolTape(element) => write!(
                f,
                "kayo2lean v2 does not lower a `Pool<{element}>` tape into a Sem configuration"
            ),
            Self::StateSet(machine) => write!(
                f,
                "Lean cannot state which states of machine `{machine}` a type admits"
            ),
            Self::RestrictedSide {
                refinement,
                machine,
            } => write!(
                f,
                "kayo2lean v2 does not lower refinement `{refinement}`: a side restricts the states of machine `{machine}` itself, and a `Sem` starts in the first state"
            ),
            Self::ConflictingSides {
                refinement,
                machine,
            } => write!(
                f,
                "kayo2lean v2 does not lower refinement `{refinement}`: its sides have different state sets in the arguments of machine `{machine}`"
            ),
            Self::RecursiveCollection(ty) => write!(
                f,
                "Lean cannot state the predicate of the recursive type `{ty}`: it reaches a `Map` or `Set` that must be well-formed, or a machine state set"
            ),
            Self::Shared(e) => e.fmt(f),
        }
    }
}

impl LeanUnsupported {
    /// The backend error that reports this refusal.
    #[must_use]
    pub fn into_error(self) -> LangError {
        match self {
            Self::Shared(e) => e,
            other => LangError::Backend {
                backend: "lean",
                detail: other.to_string(),
            },
        }
    }
}

/// The emission plan of a program that passed [`check_lean_support`].
pub(super) struct LeanSupport {
    pub types: TypeCtx,
    /// `types` with the fuel that queries and laws need.
    pub planned: TypeCtx,
    /// Queries and laws in dependency order.
    pub order: Vec<String>,
}

/// Checks that Lean lowers every construct of `core`, already closed, for `profile`.
///
/// # Errors
/// Returns the first construct that the profile does not lower.
pub(super) fn check_lean_support(
    core: &CoreProgram,
    profile: LeanProfile,
) -> Result<Box<LeanSupport>, LeanUnsupported> {
    let types = TypeCtx::from_core(core);
    let order = crate::lang::analyze::world2_order(core).map_err(LeanUnsupported::Shared)?;
    let mut planned = types.clone();
    planned.plan_entry_fuel(core, &order);
    match profile {
        LeanProfile::Exec => {
            refuse_const_generic_fuel(core, &planned)?;
            machine::refuse_const_generic(core)?;
            reserved::refuse_reserved_binders(core).map_err(LeanUnsupported::Shared)?;
            for law in &core.laws {
                law_premises(core, law)?;
            }
        }
        LeanProfile::Refine => {
            machine::refuse_const_generic_laws(core)?;
            reserved::refuse_reserved_binders(core).map_err(LeanUnsupported::Shared)?;
            check_refine(core, &planned)?;
        }
    }
    Ok(Box::new(LeanSupport {
        types,
        planned,
        order,
    }))
}

fn check_refine(core: &CoreProgram, planned: &TypeCtx) -> Result<(), LeanUnsupported> {
    if let Some(g) = core.grammars.first() {
        return Err(LeanUnsupported::Grammar(g.name.clone()));
    }
    if let Some(m) = core.mappings.first() {
        return Err(LeanUnsupported::Mapping(m.name.clone()));
    }
    crate::lang::backend::check_backend_call_targets(core, "lean", false)
        .map_err(LeanUnsupported::Shared)?;
    if !planned.timeout.is_empty() {
        return Err(LeanUnsupported::FuelBounded {
            functions: planned.fuel.keys().cloned().collect(),
            bounce: planned.bounced.values().next().cloned(),
        });
    }
    let machine_types = super::machine_data_types(core);
    if !machine_types.is_empty() {
        return Err(LeanUnsupported::MachineDataTypes(
            machine_types.into_iter().map(str::to_owned).collect(),
        ));
    }
    let laws = core
        .laws
        .iter()
        .chain(core.law_groups.iter().flat_map(|g| &g.laws));
    for law in laws {
        if planned.world_fuel.contains(&law.name) {
            return Err(LeanUnsupported::LawNeedsFuel(law.name.clone()));
        }
        law_premises(core, law)?;
    }
    super::v2::check_sem_support(core)
}

#[cfg(test)]
mod tests {
    use super::super::{LeanBackend, v2::V2Package};
    use super::*;

    fn core(source: &str) -> CoreProgram {
        crate::lang::elaborate_spec(source).expect("fixture")
    }

    fn unsupported(source: &str, profile: LeanProfile) -> LeanUnsupported {
        let core = core(source);
        let refusal = check_lean_support(&core, profile).err().expect("refused");
        let lowered = match profile {
            LeanProfile::Exec => super::super::emit_lean_spec(&core).err(),
            LeanProfile::Refine => V2Package::from_core(&core, "Pkg").err(),
        };
        assert_eq!(lowered, Some(refusal.clone().into_error()), "{source}");
        refusal
    }

    #[test]
    fn each_refusal_is_a_typed_variant_that_the_emitter_reports() {
        use LeanProfile::{Exec, Refine};
        assert_eq!(
            unsupported(
                "partial fn down<const N: Nat>(n: Int) -> Int { if n > 0 { down::<N>(n - 1) } else { 0 } }",
                Exec
            ),
            LeanUnsupported::ConstGenericFuelFn {
                function: "down".to_owned(),
                group: "kayo_down".to_owned()
            }
        );
        let counter = "machine Counter<const N: Nat> { tapes { x: Int } rule add { x: v => v + 1 } where { requires v < N; } }";
        assert_eq!(
            unsupported(counter, Exec),
            LeanUnsupported::ConstGenericMachine {
                machine: "Counter".to_owned(),
                mention: ConstGenericUse::Member("rule `add`".to_owned())
            }
        );
        assert_eq!(
            unsupported(
                "partial fn a(n: Int) -> Int { b(n) }\npartial fn b(n: Int) -> Int { a(n) }",
                Refine
            ),
            LeanUnsupported::FuelBounded {
                functions: vec!["a".to_owned(), "b".to_owned()],
                bounce: None
            }
        );
        let bounced = unsupported(
            "enum T { L, N(List<T>) }\nfn size(t: T) -> Int { match t { T::N(xs) => List::fold(xs, 1, |a, x| a + size(x)), _ => 1 } }",
            Refine,
        );
        assert!(
            matches!(
                &bounced,
                LeanUnsupported::FuelBounded {
                    bounce: Some(BounceReason::NotBelow { .. }),
                    ..
                }
            ),
            "{bounced:?}"
        );
        assert!(
            bounced
                .to_string()
                .contains("rules 5 and 6: `size` calls `size`"),
            "{bounced}"
        );
    }

    #[test]
    fn manifest_records_the_closing_policy_beside_the_source_digests() {
        let manifest = |source: &str| {
            let core = core(source);
            let out = LeanBackend::emit_compiled(&core).expect("emit");
            let file = out
                .files
                .iter()
                .find(|f| f.path == "manifest.json")
                .expect("manifest");
            let json: serde_json::Value = serde_json::from_str(&file.contents).expect("JSON");
            assert_eq!(json["semantic_digest"], core.semantic_digest.as_str());
            (core, json)
        };
        let (open, json) =
            manifest("fn id<const N: Nat>(n: Int) -> Int { n }\ntest t { id::<3>(1) }");
        assert_eq!(json["closing_policy"], "open");
        assert_eq!(
            json["emitted_semantic_digest"],
            open.semantic_digest.as_str()
        );
        let (source, json) = manifest(
            "partial fn down<const N: Nat>(n: Int) -> Int { if n > 0 { down::<N>(n - 1) } else { 0 } }\ntest t { down::<3>(1) }",
        );
        let closed = LeanClosingPolicy::Executable
            .close(&source)
            .expect("closes");
        assert_eq!(json["closing_policy"], "executable");
        assert_eq!(
            json["emitted_semantic_digest"],
            closed.semantic_digest.as_str()
        );
        assert_ne!(json["emitted_semantic_digest"], json["semantic_digest"]);
    }
}
