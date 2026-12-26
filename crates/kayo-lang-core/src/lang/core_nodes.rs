//! Typed executable nodes. Binder identities are local to a declaration.
pub use super::ast::{
    Assoc, BinOp, ByteReadKind, ConstNatExpr, DeclKey, DeclModules, DeclNamespace, GrammarRepeat,
    GrammarRhs, IfaceKind, Linearity, ObservationSelection, TypeExpr, UnOp,
};
pub use super::builtin::BuiltinOp;
use super::core_ir::{FloatWidth, IntWidth};
use super::u256::KayoU256;
use kayo_native_rt::KayoInt;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

fn ser_dec_z<S: serde::Serializer>(n: &KayoInt, s: S) -> Result<S::Ok, S::Error> {
    s.collect_str(n)
}

fn ser_dec_u256<S: serde::Serializer>(n: &KayoU256, s: S) -> Result<S::Ok, S::Error> {
    s.serialize_str(&n.to_dec_string())
}

/// Struct field declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct FieldDecl {
    /// Field name.
    pub name: String,
    /// Field type.
    pub ty: TypeExpr,
}

/// `[linear | affine] struct` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StructDecl {
    /// Struct name.
    pub name: String,
    /// Linearity qualifier (`Copyable`, `Affine`, or `Linear`).
    pub linearity: Linearity,
    /// Generic parameters.
    pub generic_params: Vec<CoreGenericParam>,
    /// Struct fields.
    pub fields: Vec<FieldDecl>,
    /// Constants named by the type indices of this declaration, which hold their literal values.
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub type_refs: BTreeSet<String>,
}

impl StructDecl {
    /// Names of the generic parameters, in declaration order.
    #[must_use]
    pub fn generic_param_names(&self) -> Vec<String> {
        CoreGenericParam::names(&self.generic_params)
    }

    /// Whether `name` is one of the generic parameters.
    #[must_use]
    pub fn has_generic_param(&self, name: &str) -> bool {
        self.generic_params.iter().any(|p| p.name() == name)
    }
}

/// Enum / machine-state variant payload shape.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum VariantKind {
    /// Unit variant: `Halted`
    Unit,
    /// Tuple variant: `Add(Arith, Arith)`
    Tuple(Vec<TypeExpr>),
    /// Struct variant: `Ld { dst: U8, src: U8 }`
    Struct(Vec<FieldDecl>),
}

/// Variant declaration inside an `enum` or `states { ... }`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct VariantDecl {
    /// Variant name.
    pub name: String,
    /// Whether marked `terminal` inside `states { ... }` (auto-pruned by `Pool<M>`).
    pub is_terminal: bool,
    /// Variant payload kind.
    pub kind: VariantKind,
}

/// `enum` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EnumDecl {
    /// Enum name.
    pub name: String,
    /// Generic parameters.
    pub generic_params: Vec<CoreGenericParam>,
    /// Variants.
    pub variants: Vec<VariantDecl>,
    /// Constants named by the type indices of this declaration, which hold their literal values.
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub type_refs: BTreeSet<String>,
}

impl EnumDecl {
    /// Names of the generic parameters, in declaration order.
    #[must_use]
    pub fn generic_param_names(&self) -> Vec<String> {
        CoreGenericParam::names(&self.generic_params)
    }

    /// Whether `name` is one of the generic parameters.
    #[must_use]
    pub fn has_generic_param(&self, name: &str) -> bool {
        self.generic_params.iter().any(|p| p.name() == name)
    }
}

/// Function / query / law parameter.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Param {
    /// Parameter name.
    pub name: String,
    /// Zero-based binder identity in the enclosing declaration.
    pub id: u32,
    /// Parameter type.
    pub ty: TypeExpr,
}

/// Synthesized grammar operation targeted by a call expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum GrammarOp {
    /// `<G>_parse`
    Parse,
    /// `<G>_parse_str`
    ParseStr,
    /// `<G>_parse_bytes`
    ParseBytes,
    /// `<G>_parse_cst`
    ParseCst,
    /// `<G>_parse_arena`
    ParseArena,
    /// `<G>_unparse`
    Unparse,
    /// `<G>_unparse_bytes`
    UnparseBytes,
    /// `<G>_unparse_cst`
    UnparseCst,
    /// `<G>_lex`
    Lex,
    /// `<G>_highlight`
    Highlight,
}

impl GrammarOp {
    /// Canonical synthesized function suffix for this grammar operation.
    #[must_use]
    pub const fn suffix(self) -> &'static str {
        match self {
            Self::Parse => "_parse",
            Self::ParseStr => "_parse_str",
            Self::ParseBytes => "_parse_bytes",
            Self::ParseCst => "_parse_cst",
            Self::ParseArena => "_parse_arena",
            Self::Unparse => "_unparse",
            Self::UnparseBytes => "_unparse_bytes",
            Self::UnparseCst => "_unparse_cst",
            Self::Lex => "_lex",
            Self::Highlight => "_highlight",
        }
    }

    /// Parse a grammar operation suffix.
    #[must_use]
    pub fn from_suffix(suffix: &str) -> Option<Self> {
        match suffix {
            "_parse" => Some(Self::Parse),
            "_parse_str" => Some(Self::ParseStr),
            "_parse_bytes" => Some(Self::ParseBytes),
            "_parse_cst" => Some(Self::ParseCst),
            "_parse_arena" => Some(Self::ParseArena),
            "_unparse" => Some(Self::Unparse),
            "_unparse_bytes" => Some(Self::UnparseBytes),
            "_unparse_cst" => Some(Self::UnparseCst),
            "_lex" => Some(Self::Lex),
            "_highlight" => Some(Self::Highlight),
            _ => None,
        }
    }
}

/// Direction of a synthesized bidirectional `mapping` helper.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum MappingDir {
    /// `<M>_encode`
    Encode,
    /// `<M>_decode`
    Decode,
}

impl MappingDir {
    /// Canonical synthesized function suffix for this mapping direction.
    #[must_use]
    pub const fn suffix(self) -> &'static str {
        match self {
            Self::Encode => "_encode",
            Self::Decode => "_decode",
        }
    }
}

/// Typed declaration target of an unqualified [`CoreExpr::Call`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum CalleeTarget {
    /// Source or synthesized function declaration.
    Fn(String),
    /// World-2 `query` declaration.
    Query(String),
    /// Named `law` obligation called in World-2.
    Law(String),
    /// Synthesized grammar operation (`<G>_parse`, `<G>_lex`, ...).
    Grammar {
        /// Grammar declaration name.
        grammar: String,
        /// Operation kind.
        op: GrammarOp,
    },
    /// Synthesized bidirectional mapping helper (`<M>_encode`, `<M>_decode`).
    Mapping {
        /// Mapping declaration name.
        mapping: String,
        /// Direction.
        dir: MappingDir,
    },
    /// Unqualified compiler intrinsic (e.g. `span_of`).
    Builtin(BuiltinOp),
}

impl CalleeTarget {
    /// `true` when `callee` is the surface spelling of this resolved target.
    #[must_use]
    pub fn is_spelled(&self, callee: &str) -> bool {
        match self {
            Self::Fn(n) | Self::Query(n) | Self::Law(n) => callee == n,
            Self::Grammar { grammar, op } => callee
                .strip_prefix(grammar.as_str())
                .is_some_and(|s| s == op.suffix()),
            Self::Mapping { mapping, dir } => callee
                .strip_prefix(mapping.as_str())
                .is_some_and(|s| s == dir.suffix()),
            Self::Builtin(BuiltinOp::SpanOf) => callee == super::resolve::SPAN_OF,
            Self::Builtin(_) => false,
        }
    }
}

impl QualTarget {
    /// `true` when the `ns::op` spelling, constructor owner and primitive of a
    /// [`CoreExpr::QualCall`] all agree with this resolved target.
    #[must_use]
    pub fn is_spelled(
        &self,
        ns: &str,
        op: &str,
        owner: Option<CtorOwner>,
        builtin: Option<BuiltinOp>,
    ) -> bool {
        match self {
            Self::Builtin(b) => {
                owner.is_none()
                    && builtin == Some(*b)
                    && BuiltinOp::resolve(ns, op) == Some(*b)
            }
            Self::Hook { effect, op: hop } => {
                owner.is_none() && builtin.is_none() && ns == effect && op == hop
            }
            Self::Ctor {
                enum_name,
                owner: co,
                variant,
            } => builtin.is_none() && owner == Some(*co) && ns == enum_name && op == variant,
        }
    }
}

/// Typed declaration target of a qualified [`CoreExpr::QualCall`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum QualTarget {
    /// Standard library primitive operation.
    Builtin(BuiltinOp),
    /// Declared foreign effect / hook operation.
    Hook {
        /// Effect namespace name.
        effect: String,
        /// Operation name.
        op: String,
    },
    /// Declared enum variant or machine typestate constructor.
    Ctor {
        /// Owning enum or machine name.
        enum_name: String,
        /// Constructor namespace kind.
        owner: CtorOwner,
        /// Variant name.
        variant: String,
    },
}

/// Provenance of a [`CoreFn`] declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum FnOrigin {
    /// User-written `fn` declaration.
    Source,
    /// Synthesized from a bidirectional `mapping` declaration.
    Mapping {
        /// Source `mapping` name.
        mapping: String,
        /// Synthesis direction.
        dir: MappingDir,
    },
    /// Synthesized by machine composition / pool elaboration; [`CoreOrigins::fns`] has the machine
    /// and the operation.
    Synthesized,
}

/// What a `struct` that machine composition synthesizes stands for.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StructOrigin {
    /// A value of a machine.
    MachineInst(Box<MachineInst>),
    /// A pool of machine values.
    MachinePool {
        /// Name of the member machine instance.
        machine: String,
    },
}

/// The machine that a representation `struct` stands for.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineInst {
    /// Name of the machine instance.
    pub machine: String,
    /// The declared machine: `machine` itself, or the generic machine that it is an instance of.
    pub source: String,
    /// Generic arguments of `source`, in source types.
    pub args: Vec<TypeExpr>,
    /// Generic parameters of `source`, when `tapes` is not empty.
    pub params: Vec<String>,
    /// The tapes of a generic `source` in a program with machine state sets. An argument with a
    /// state set restricts the tapes whose types mention its parameter.
    pub tapes: Vec<FieldDecl>,
    /// The states of a generic `source`, with payloads that an argument restricts as it does the
    /// tapes.
    pub states: Vec<VariantDecl>,
    /// The rules of `source` whose signatures have a machine state set. The digest of the `struct`
    /// covers these sets, so it is the same in a slice without the machine.
    pub restricted_rules: Vec<RuleSignature>,
}

impl MachineInst {
    /// Records the parts of the declared machine `source` that state sets depend on.
    pub(crate) fn record_state_sets(&mut self, source: &super::core_ir::CoreMachine) {
        if !self.args.is_empty() {
            self.params = CoreGenericParam::names(&source.generic_params);
            let tape = |t: &super::core_ir::CoreTape| FieldDecl {
                name: t.name.clone(),
                ty: t.ty.clone(),
            };
            self.tapes = source.tapes.iter().map(tape).collect();
            self.states.clone_from(&source.states);
        }
        let restricted = |s: &RuleSignature| s.types.iter().any(TypeExpr::has_state_sets);
        self.restricted_rules =
            source.rules.iter().map(RuleSignature::of).filter(restricted).collect();
    }
}

/// The types in the signature of a rule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuleSignature {
    /// Rule name.
    pub name: String,
    /// The type of each parameter, then the return type.
    pub types: Vec<TypeExpr>,
}

impl RuleSignature {
    pub(crate) fn of(r: &CoreRule) -> Self {
        Self {
            name: r.name.clone(),
            types: (r.input.iter().chain(&r.extra_inputs).map(|(_, t)| t))
                .chain(&r.ret_ty)
                .cloned()
                .collect(),
        }
    }
}

/// What an `enum` that machine composition synthesizes stands for.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EnumOrigin {
    /// The states of a machine.
    MachineState {
        /// Name of the machine instance.
        machine: String,
    },
}

/// What a function that machine composition synthesizes stands for. Its [`CoreFn::origin`] is
/// [`FnOrigin::Synthesized`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineFn {
    /// Name of the machine instance that the function operates on.
    pub machine: String,
    /// What the function does.
    pub role: MachineFnRole,
}

/// Operation of a [`MachineFn`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MachineFnRole {
    /// Tests whether an instance is in a terminal state.
    IsTerminal,
    /// Fires one rule.
    Rule {
        /// Rule name.
        rule: String,
    },
    /// Fires one rule whose effects handler machines perform.
    HandledRule {
        /// Rule name.
        rule: String,
        /// Each handled effect with the name of its handler machine instance.
        handlers: Vec<(String, String)>,
    },
    /// Fires the first enabled autonomous rule.
    StepOnce,
    /// Fires autonomous rules until none is enabled.
    Quiesce,
    /// Makes an empty pool.
    PoolEmpty,
    /// Adds an instance to a pool.
    PoolSpawn,
    /// Removes the terminal instances of a pool.
    PoolPrune,
}

/// What each declaration that machine composition synthesizes stands for, by its name.
///
/// The names of these declarations are for display: consumers look up the machine and the rule
/// here. Before instantiation, the name of a declaration determines its origin, so digests cover
/// only [`MachineInst::restricted_rules`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CoreOrigins {
    /// Representations of machines and pools.
    pub structs: BTreeMap<String, StructOrigin>,
    /// State enums.
    pub enums: BTreeMap<String, EnumOrigin>,
    /// Rule, step and pool helpers.
    pub fns: BTreeMap<String, MachineFn>,
}

impl CoreOrigins {
    /// The machine that the `struct` `name` represents.
    #[must_use]
    pub fn machine_inst(&self, name: &str) -> Option<&MachineInst> {
        match self.structs.get(name)? {
            StructOrigin::MachineInst(inst) => Some(inst),
            StructOrigin::MachinePool { .. } => None,
        }
    }

    /// The machine instance whose states the `enum` `name` has.
    #[must_use]
    pub fn machine_of_states(&self, name: &str) -> Option<&str> {
        let EnumOrigin::MachineState { machine } = self.enums.get(name)?;
        Some(machine)
    }

    /// The machine instance and the rule that the function `name` fires with unhandled effects.
    #[must_use]
    pub fn rule_helper(&self, name: &str) -> Option<(&str, &str)> {
        match self.fns.get(name)? {
            MachineFn { machine, role: MachineFnRole::Rule { rule } } => Some((machine, rule)),
            _ => None,
        }
    }

    /// The machine instance and the rule that the function `name` fires.
    #[must_use]
    pub fn fired_rule(&self, name: &str) -> Option<(&str, &str)> {
        match self.fns.get(name)? {
            MachineFn {
                machine,
                role: MachineFnRole::Rule { rule } | MachineFnRole::HandledRule { rule, .. },
            } => Some((machine, rule)),
            _ => None,
        }
    }

    /// Drops the origins of declarations that the program does not have.
    pub(crate) fn retain_declared(
        &mut self,
        structs: &[StructDecl],
        enums: &[EnumDecl],
        fns: &[CoreFn],
    ) {
        fn keep<T>(origins: &mut BTreeMap<String, T>, names: &BTreeSet<&str>) {
            origins.retain(|name, _| names.contains(name.as_str()));
        }
        if *self == Self::default() {
            return;
        }
        keep(&mut self.structs, &structs.iter().map(|d| d.name.as_str()).collect());
        keep(&mut self.enums, &enums.iter().map(|d| d.name.as_str()).collect());
        keep(&mut self.fns, &fns.iter().map(|d| d.name.as_str()).collect());
    }
}

/// Pure or partial function declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreFn {
    /// Function name.
    pub name: String,
    /// Provenance (source `fn`, mapping codec, or composition helper).
    pub origin: FnOrigin,
    /// Generic parameters.
    pub generic_params: Vec<CoreGenericParam>,
    /// Whether marked `transparent fn` (body is part of the reviewed interface).
    pub is_transparent: bool,
    /// Whether marked `partial fn`.
    pub is_partial: bool,
    /// Optional termination measure from `#[decreases(expr)]`.
    pub decreases: Option<Expr>,
    /// Source function whose calls share one measure with this one, when it differs from `name`.
    ///
    /// Monomorphization sets it on an instance of a function that declares no const parameter: the
    /// measures of `f<A, B>` and `f<B, A>` are compared, as they are for the polymorphic `f`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub decreases_owner: Option<String>,
    /// Optional refinement precondition (`requires expr`).
    pub requires: Option<Expr>,
    /// Parameters.
    pub params: Vec<Param>,
    /// Return type.
    pub ret_ty: TypeExpr,
    /// Body expression.
    pub body: Expr,
    /// Constants named by the type indices of this declaration, which hold their literal values.
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub type_refs: BTreeSet<String>,
}

impl CoreFn {
    /// Function whose calls must decrease the measure of this one.
    #[must_use]
    pub fn measure_owner(&self) -> &str {
        self.decreases_owner.as_deref().unwrap_or(&self.name)
    }

    /// Names of the generic parameters, in declaration order.
    #[must_use]
    pub fn generic_param_names(&self) -> Vec<String> {
        CoreGenericParam::names(&self.generic_params)
    }

    /// Whether `name` is one of the generic parameters.
    #[must_use]
    pub fn has_generic_param(&self, name: &str) -> bool {
        self.generic_params.iter().any(|p| p.name() == name)
    }
}

/// Generic parameter on a Core-IR declaration header.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum CoreGenericParam {
    /// `T` or `S: StepAbi`
    Type {
        /// Parameter name.
        name: String,
        /// Optional `abi` bound.
        abi_bound: Option<TypeExpr>,
    },
    /// `const N: Nat` or `const N: Nat >= min`
    ConstNat {
        /// Parameter name.
        name: String,
        /// Least accepted value (`0` when unbounded).
        min: u64,
    },
    /// `R: Impl => Spec`
    RefBound {
        /// Parameter name.
        name: String,
        /// Implementation side of the bound.
        impl_ty: TypeExpr,
        /// Specification side of the bound.
        spec_ty: TypeExpr,
    },
}

impl CoreGenericParam {
    /// Unbounded type parameter `name`.
    #[must_use]
    pub const fn unbounded(name: String) -> Self {
        Self::Type {
            name,
            abi_bound: None,
        }
    }

    /// `true` for a `const N: Nat` parameter.
    #[must_use]
    pub const fn is_const_nat(&self) -> bool {
        matches!(self, Self::ConstNat { .. })
    }

    /// Names of `params`, in declaration order.
    #[must_use]
    pub fn names(params: &[Self]) -> Vec<String> {
        params.iter().map(|p| p.name().to_owned()).collect()
    }

    /// Erases source spans from a surface generic parameter.
    #[must_use]
    pub fn from_ast(p: &super::ast::GenericParam) -> Self {
        match p {
            super::ast::GenericParam::Type {
                name, abi_bound, ..
            } => Self::Type {
                name: name.clone(),
                abi_bound: abi_bound.clone(),
            },
            super::ast::GenericParam::ConstNat { name, min, .. } => Self::ConstNat {
                name: name.clone(),
                min: *min,
            },
            super::ast::GenericParam::RefBound {
                name,
                impl_ty,
                spec_ty,
                ..
            } => Self::RefBound {
                name: name.clone(),
                impl_ty: impl_ty.clone(),
                spec_ty: spec_ty.clone(),
            },
        }
    }

    /// Parameter name.
    #[must_use]
    pub fn name(&self) -> &str {
        match self {
            Self::Type { name, .. } | Self::ConstNat { name, .. } | Self::RefBound { name, .. } => {
                name
            }
        }
    }
}

/// Argument for one [`CoreGenericParam`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum CoreGenericArg {
    /// Argument of a type parameter.
    Type(CoreTy),
    /// Argument of a const `Nat` parameter.
    Nat(ConstNatExpr),
}

/// Reference to a machine with its generic arguments and admitted states.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MachineRef {
    /// Machine name.
    pub name: String,
    /// Generic arguments, in declaration order.
    pub args: Vec<CoreGenericArg>,
    /// Admitted states; `None` admits every state and differs from the full explicit set.
    pub states: Option<BTreeSet<String>>,
}

impl MachineRef {
    /// Reference to `name` without generic arguments or a state restriction.
    #[must_use]
    pub const fn plain(name: String) -> Self {
        Self {
            name,
            args: Vec::new(),
            states: None,
        }
    }
}

/// Unified `effect` / `abi` interface.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreIface {
    /// Interface name.
    pub name: String,
    /// Declaration spelling.
    pub kind: IfaceKind,
    /// Generic parameters.
    pub generic_params: Vec<CoreGenericParam>,
    /// Operations.
    pub fns: Vec<HookFnSig>,
    /// `rule` signatures (always empty for [`IfaceKind::Effect`]).
    pub rules: Vec<CoreAbiRuleSig>,
    /// Algebraic laws.
    pub laws: Vec<LawDecl>,
    /// Constants named by the type indices of this declaration, which hold their literal values.
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub type_refs: BTreeSet<String>,
}

/// `rule name(params) [-> Ret];` signature inside an `abi`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreAbiRuleSig {
    /// Rule name.
    pub name: String,
    /// Parameters.
    pub params: Vec<Param>,
    /// Optional return type.
    pub ret_ty: Option<TypeExpr>,
}

/// Signature of a foreign hook function.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct HookFnSig {
    /// Operation name.
    pub name: String,
    /// Parameters.
    pub params: Vec<Param>,
    /// Return type.
    pub ret_ty: TypeExpr,
}

/// `law` or `premise` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreLaw {
    /// Law name.
    pub name: String,
    /// Whether spelled `premise` (an unproved assumption).
    pub is_premise: bool,
    /// Names and binder identities available on entry.
    pub inputs: std::collections::BTreeMap<String, u32>,
    /// Law body.
    pub body: LawBody,
    /// `using G@"ver" [except { L }]` activations.
    pub using_groups: Vec<CoreUsingLawGroup>,
    /// Constants named by the type indices of this declaration, which hold their literal values.
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub type_refs: BTreeSet<String>,
}

/// `using G@"ver" [except { L, ... }]` activation of a law group.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreUsingLawGroup {
    /// Law group name bound in scope.
    pub group: String,
    /// Pinned law group version.
    pub version: String,
    /// Excluded member laws.
    pub except: Vec<String>,
}

impl CoreUsingLawGroup {
    /// Erases source spans from a surface `using` activation.
    #[must_use]
    pub fn from_ast(u: &super::ast::UsingLawGroup) -> Self {
        Self {
            group: u.group.clone(),
            version: u.version.clone(),
            except: u.except.clone(),
        }
    }
}

/// `law_group name@"ver" { laws and premises }`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreLawGroup {
    /// Law group name.
    pub name: String,
    /// Law group version.
    pub version: String,
    /// Member laws and premises.
    pub laws: Vec<LawDecl>,
}

/// `use law_group [pkg::]mod::name@"ver";` binding of `name` in the [`DeclNamespace::LawGroup`]
/// namespace.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreUseLawGroup {
    /// Dependency package name (`None` for a module of the current package).
    pub package: Option<String>,
    /// Module name.
    pub module: String,
    /// Law group name.
    pub name: String,
    /// Pinned law group version.
    pub version: String,
}

/// `[#[proof_only]] relation name(params);`
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreRelation {
    /// Relation name.
    pub name: String,
    /// Relation parameters.
    pub params: Vec<Param>,
    /// Whether marked `#[proof_only]` (an existential witness, never executable).
    pub proof_only: bool,
}

/// Tape-qualified rule reference `tape.rule` of a [`CoreCrashClause`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct CoreCrashRuleRef {
    /// Tape of the implementation machine.
    pub tape: String,
    /// Rule of the tape's machine.
    pub rule: String,
}

/// `crash = { ... };` crash-recovery specification of a [`CoreRefinement`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreCrashClause {
    /// Crash rule of each persistent medium.
    pub persist: Vec<CoreCrashRuleRef>,
    /// Fault-enumerator rules of persistent media.
    pub faults: Vec<CoreCrashRuleRef>,
    /// Flush-barrier rules of persistent media.
    pub barrier: Vec<CoreCrashRuleRef>,
    /// Reboot typestate (`None` is the initial state of the implementation).
    pub reboot: Option<String>,
}

impl CoreCrashClause {
    /// Erases source spans from a surface `crash` clause.
    #[must_use]
    pub fn from_ast(c: &super::ast::CrashClause) -> Self {
        let refs = |rs: &[super::ast::CrashRuleRef]| {
            rs.iter()
                .map(|r| CoreCrashRuleRef {
                    tape: r.tape.clone(),
                    rule: r.rule.clone(),
                })
                .collect()
        };
        Self {
            persist: refs(&c.persist),
            faults: refs(&c.faults),
            barrier: refs(&c.barrier),
            reboot: c.reboot.clone(),
        }
    }
}

/// Standalone `refinement Name<Generics> : Impl => Spec { ... }`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreRefinement {
    /// Refinement name.
    pub name: String,
    /// Generic parameters.
    pub generic_params: Vec<CoreGenericParam>,
    /// Implementation machine type.
    pub impl_ty: TypeExpr,
    /// Specification machine type.
    pub spec_ty: TypeExpr,
    /// Optional `map = expr;` state abstraction.
    pub map_expr: Option<Expr>,
    /// Observed interface members.
    pub observes: ObservationSelection,
    /// Permitted undefined-behavior labels.
    pub allow_undef: Vec<String>,
    /// Crash-recovery specification.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub crash: Option<CoreCrashClause>,
    /// `using G@"ver" [except { L }]` activations.
    pub using_groups: Vec<CoreUsingLawGroup>,
    /// Constants named by the type indices of this declaration, which hold their literal values.
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub type_refs: BTreeSet<String>,
}

/// Uniform `forall` + `==>` law body.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum LawBody {
    /// Plain boolean expression.
    Expr(Expr),
    /// `forall a: T, ... . expr`
    ForallVal {
        /// Quantified parameters.
        params: Vec<Param>,
        /// Predicate body.
        body: Expr,
    },
    /// `forall [s1, s2] in M::steps. expr`
    Steps {
        /// Pre-step binding name.
        s1: String,
        /// Post-step binding name.
        s2: String,
        /// Machine name.
        machine: String,
        /// Domain kind (`"steps"`).
        kind: String,
        /// Predicate body.
        body: Expr,
    },
    /// `forall [first, [mid @] .., last] in M::runs. expr`
    Runs {
        /// Initial step binding.
        first: String,
        /// Optional intermediate slice binding (`mid @ ..`).
        mid: Option<String>,
        /// Final step binding.
        last: String,
        /// Machine name.
        machine: String,
        /// Domain kind (`"runs"` or `"traces"`).
        kind: String,
        /// Predicate body.
        body: Expr,
    },
}

/// Bit-field element inside `bits![...]`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum BitField {
    /// Constant bit tag `val:width`.
    Lit {
        /// Required bits.
        value: i128,
        /// Number of bits.
        width: u32,
    },
    /// Reference to a local binder.
    Var {
        /// Identity of the captured value.
        name: VarId,
        /// Number of bits.
        width: u32,
    },
}

/// Bidirectional `mapping` arm `lhs <-> rhs`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MappingArm {
    /// Encoded / wire pattern.
    pub lhs: Pat,
    /// Structured / AST pattern.
    pub rhs: Pat,
}

/// Bidirectional `mapping name : Src <-> Dst { arms }`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MappingDecl {
    /// Mapping base name (generates `*_decode` and `*_encode`).
    pub name: String,
    /// Encoded wire type.
    pub src_ty: TypeExpr,
    /// Decoded AST type.
    pub dst_ty: TypeExpr,
    /// Bidirectional arms.
    pub arms: Vec<MappingArm>,
}

/// Item on the LHS of a `syntax <-> AST;` grammar production.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum GrammarItem {
    /// Literal keyword/operator/delimiter string (e.g. `"+"`, `"("`, `"rule"`).
    Lit(String),
    /// Named lexical token capture `TokName(var)`.
    TokCap {
        /// Token name.
        tok_name: String,
        /// Captured variable name.
        var: String,
    },
    /// Enum-variant terminal matched from a World-1 scanner `machine` (`PyTok::Indent`, `PyTok::Ident(x)`).
    TokVariant {
        /// Token enum type name.
        enum_name: String,
        /// Token variant name.
        variant: String,
        /// Optional captured payload variable names.
        vars: Vec<String>,
    },
    /// Built-in binary stream primitive in `grammar G : Bytes <-> Ast` (`len:Bytes::u16_be`, `payload:Bytes::take(len)`).
    ByteRead {
        /// Captured variable name.
        var: String,
        /// Stream read primitive kind.
        kind: ByteReadKind,
        /// Length expression for `ByteReadKind::Take`.
        len_expr: Option<Box<Expr>>,
    },
    /// Recursive nonterminal variable binding `a` (refers to the enclosing nonterminal).
    NonTerm(String),
    /// Typed nonterminal, token, or `mapping` reference with optional call arguments and EBNF repetition
    /// (`x:Expr`, `ps:{Param ","}*`, `body:RawBody(n)`, `tag:tlv_tag`).
    TypedNonTerm {
        /// Captured variable name.
        var: String,
        /// Target nonterminal, token, or mapping name.
        nonterm: String,
        /// Optional arguments passed to a parameterized nonterminal (`Nt(arg1, ...)`).
        args: Vec<Expr>,
        /// Repetition qualifier.
        repeat: GrammarRepeat,
    },
}

/// Typestate pattern on the left of `From -> To` in a rule header.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum StatePat {
    /// Unit state `Running`.
    Unit(String),
    /// Tuple state `Waiting(x)`.
    Tuple(String, Vec<Pat>),
    /// Struct state `WaitingJoypad { dst_reg }`.
    Struct(String, Vec<FieldPat>),
}

/// Explicit rule state transition `: From -> To`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StateTrans {
    /// Source state pattern.
    pub from: StatePat,
    /// Target state expression.
    pub to: Expr,
}

/// Tape match / update inside a `rule`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TapeDiff {
    /// Tape name.
    pub tape: String,
    /// Pre-step pattern.
    pub pat: Pat,
    /// Optional post-step expression (`None` for read-only match).
    pub after: Option<Expr>,
}

/// Clause inside a rule's `where { ... }` block.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum WhereClause {
    /// `requires expr;`
    Requires(Expr),
    /// `let pat = expr;`
    Let(Pat, Expr),
    /// `emit expr;`
    Emit(Expr),
}

/// Rule declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreRule {
    /// Rule name.
    pub name: String,
    /// Names and binder identities available on entry.
    pub inputs: std::collections::BTreeMap<String, u32>,
    /// Whether declared with explicit `(...)` parameter list (even if 0-arg `rule poll() -> U8`).
    pub has_input_parens: bool,
    /// Primary host input parameter `(arg: Ty)` (for 1-arg compatibility).
    pub input: Option<(String, TypeExpr)>,
    /// Additional input parameters (2nd, 3rd, ... parameters on multi-arg callable rules).
    pub extra_inputs: Vec<(String, TypeExpr)>,
    /// Optional typestate transition `: From -> To`.
    pub state_trans: Option<StateTrans>,
    /// Optional return type `-> RetTy` (used when invoked as a callable rule from `compose`).
    pub ret_ty: Option<TypeExpr>,
    /// Simultaneous tape diffs.
    pub diffs: Vec<TapeDiff>,
    /// Atomic `where` clauses.
    pub where_clauses: Vec<WhereClause>,
    /// Optional trailing return expression in `where { .... ret_expr }`.
    pub ret_expr: Option<Expr>,
    /// For a twin generated from a rule-local `requires … else` / `let … else` clause: the
    /// source rule and the clause index. `None` for source rules.
    pub else_of: Option<ElseOrigin>,
}

/// Provenance of a generated else twin.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ElseOrigin {
    /// Name of the source rule whose clause produced this twin.
    pub rule: String,
    /// Zero-based index of the clause in the source rule's `where` block.
    pub index: u32,
}

impl CoreRule {
    /// Rule family: the source rule of an else twin, or the rule itself.
    #[must_use]
    pub fn family(&self) -> &str {
        self.else_of.as_ref().map_or(self.name.as_str(), |o| o.rule.as_str())
    }

    /// Whether the machine takes this rule on its own, without a host input.
    #[must_use]
    pub const fn is_autonomous(&self) -> bool {
        !self.has_input_parens && self.input.is_none()
    }

    /// Visits every expression in the tape updates, `where` clauses, state target and result.
    pub fn for_each_expr<'a>(&'a self, mut f: impl FnMut(&'a Expr)) {
        for d in &self.diffs {
            if let Some(after) = &d.after {
                f(after);
            }
        }
        for clause in &self.where_clauses {
            match clause {
                WhereClause::Requires(e) | WhereClause::Let(_, e) | WhereClause::Emit(e) => f(e),
            }
        }
        if let Some(st) = &self.state_trans {
            f(&st.to);
        }
        if let Some(out) = &self.ret_expr {
            f(out);
        }
    }
}

/// Downstream World-2 `query` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreQuery {
    /// Query name.
    pub name: String,
    /// Parameters (typically `trace: Trace<M>`).
    pub params: Vec<Param>,
    /// Return type.
    pub ret_ty: TypeExpr,
    /// Body expression.
    pub body: Expr,
    /// Constants named by the type indices of this declaration, which hold their literal values.
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub type_refs: BTreeSet<String>,
}

/// Mock hook binding `Hook::op(arg1, ...) => res` inside `with { ... }`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct HookBind {
    /// Hook namespace.
    pub hook: String,
    /// Hook operation name.
    pub op: String,
    /// Mock input argument expressions.
    pub args: Vec<Expr>,
    /// Mock result expression.
    pub result: Expr,
}

/// Named World-2 `test` block.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreTest {
    /// Test name.
    pub name: String,
    /// Optional `with { ... }` hook bindings.
    pub hook_binds: Vec<HookBind>,
    /// Body expression.
    pub body: Expr,
}

/// Field pattern inside struct or struct-variant patterns.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum CoreFieldPat {
    /// `field: pat`
    Named(String, Pat),
    /// Shorthand `field`
    Shorthand(VarId),
    /// Rest wildcard `..`
    Rest,
}

/// Pattern with explicit binding and equality operations.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum CorePat {
    /// `_`
    Wild,
    /// Integer literal (possibly negated).
    Int(i128),
    /// Unbounded `Int` literal outside the inline `i128` range; matches only `Val::Z`.
    BigZ(#[serde(serialize_with = "ser_dec_z")] KayoInt),
    /// `U256` literal outside the inline `i128` range; matches only `Val::U256`.
    U256(#[serde(serialize_with = "ser_dec_u256")] KayoU256),
    /// Canonical IEEE-754 floating-point bit pattern.
    Float(FloatWidth, u64),
    /// Boolean literal.
    Bool(bool),
    /// String literal.
    Str(String),
    /// Introduce a new pattern binding.
    Bind(VarId),
    /// Compare against an existing binding.
    EqVar(VarId),
    /// At-pattern `x @ pat`.
    At(VarId, Box<Pat>),
    /// Or-pattern `p1 | p2`.
    Or(Box<Pat>, Box<Pat>),
    /// `Option::Some(p)`
    Some(Box<Pat>),
    /// `Option::None`
    None,
    /// `Result::Ok(p)`
    Ok(Box<Pat>),
    /// `Result::Err(p)`
    Err(Box<Pat>),
    /// Tuple `(p1, p2)`
    Tuple(Box<Pat>, Box<Pat>),
    /// Enum unit / tuple constructor `E::V` or `E::V(ps...)`
    Ctor {
        /// Enum name.
        enum_name: String,
        /// Namespace that declares the constructor.
        owner: CtorOwner,
        /// Variant name.
        variant: String,
        /// Tuple subpatterns (empty for unit).
        args: Vec<Pat>,
    },
    /// Enum struct constructor `E::V { fields }`
    CtorStruct {
        /// Enum name.
        enum_name: String,
        /// Namespace that declares the constructor.
        owner: CtorOwner,
        /// Variant name.
        variant: String,
        /// Field patterns.
        fields: Vec<FieldPat>,
    },
    /// Named or anonymous struct pattern `[S] { fields }`
    Struct {
        /// Optional struct name (`None` for anonymous `{ f, .. }`).
        name: Option<String>,
        /// Field patterns.
        fields: Vec<FieldPat>,
    },
    /// Bit-field pattern `bits![...]`.
    Bits(Vec<BitField>),
    /// Empty list `[]`.
    ListEmpty,
    /// Singleton list `[p]`.
    ListSingle(Box<Pat>),
    /// Head + tail list `[p, tl @ ..]`, `[p, ..]`, `[p1, p2, tl @ ..]`, or `[p1, p2]`.
    ListCons {
        /// Head pattern.
        head: Box<Pat>,
        /// Tail pattern (`Pat::Wild` for `..`, `Pat::Var(rest)` for `rest @ ..`, or nested `ListCons`/`ListSingle`).
        tail: Box<Pat>,
    },
}

impl CorePat {
    /// Canonical decimal text of a [`CorePat::BigZ`] or [`CorePat::U256`] literal.
    #[must_use]
    pub fn big_decimal(&self) -> Option<String> {
        match self {
            Self::BigZ(n) => Some(n.to_string()),
            Self::U256(n) => Some(n.to_dec_string()),
            _ => None,
        }
    }
}

/// Clause inside a temporal trace `match (trace) { [.., s1, mid @ .., s2, ..] where { ... } => ... }`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum QueryClause {
    /// `requires expr;`
    Requires(Expr),
    /// `requires forall m in mid. pred;`
    RequiresForall {
        /// Element variable name.
        var: VarId,
        /// Mid-slice identifier.
        list_id: VarId,
        /// Predicate.
        pred: Expr,
    },
    /// `let pat = expr;`
    Let(Pat, Expr),
}

/// Arm in `handle { StatePat => input_rule(arg), ... }`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct HandleArm {
    /// Matched machine state pattern.
    pub state_pat: StatePat,
    /// Input rule name to invoke.
    pub rule_name: String,
    /// Argument expression passed to the input rule.
    pub arg: Expr,
    /// Enclosing-scope variables that `arg` reads, sorted by id without duplicates; excludes the
    /// binders of `state_pat` and of `arg` itself.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub captures: Vec<VarId>,
}

/// Dense coverage site of an `if` or `match` inside a World-1 function.
///
/// Sealing numbers sites in coverage pre-order over `CoreProgramData::fns`,
/// so a coverage schema indexes them without pointer identity.
/// The site is derived data:
/// it compares equal to every other site and is excluded from serialization and `core_hash`.
#[derive(Debug, Clone, Copy)]
pub struct CovSite(pub(crate) u32);

impl Default for CovSite {
    fn default() -> Self {
        Self::UNASSIGNED
    }
}

impl CovSite {
    /// A site that no coverage schema tracks.
    pub const UNASSIGNED: Self = Self(u32::MAX);

    /// The dense index, if assigned.
    #[must_use]
    pub fn index(self) -> Option<usize> {
        (self.0 != u32::MAX).then_some(self.0 as usize)
    }
}

impl PartialEq for CovSite {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for CovSite {}

/// Executable expression with its checked type.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum CoreExpr {
    /// Symbolic choice with an explicit result type.
    Unconstrained(CoreTy),
    /// `()`
    Unit(CoreTy),
    /// Integer literal.
    Int(i128, CoreTy),
    /// Canonical decimal integer outside the inline `i128` range.
    BigInt(String, CoreTy),
    /// Canonical IEEE-754 floating-point bit pattern.
    Float(FloatWidth, u64, CoreTy),
    /// Boolean literal.
    Bool(bool, CoreTy),
    /// String literal.
    Str(String, CoreTy),
    /// Reference to a local binder.
    Var(VarId, CoreTy),
    /// Reference to a top-level constant.
    Const(String, CoreTy),
    /// Value of an in-scope [`CoreGenericParam::ConstNat`], read as a mathematical integer.
    ConstParam {
        /// Name of the declared const parameter.
        name: String,
        /// Always [`CoreTy::Int`] at [`IntWidth::Int`].
        ty: CoreTy,
    },
    /// Width conversion of a nonliteral value.
    Coerce {
        /// Input value at the source width.
        value: Box<Expr>,
        /// Width before conversion.
        src: IntWidth,
        /// Source namespace, retained for KORE wire symbols.
        ns: String,
        /// Operation spelling for the KORE wire symbol.
        op: String,
        /// Destination integer type.
        result_ty: CoreTy,
    },
    /// Tuple `(a, b)`.
    Tuple(Box<Expr>, Box<Expr>, CoreTy),
    /// Quantification over a list.
    Quantifier {
        /// True for universal and false for existential quantification.
        universal: bool,
        /// Bound element name.
        var: VarId,
        /// List variable name.
        list_id: VarId,
        /// Predicate body.
        pred: Box<Expr>,
        /// Checked result type.
        result_ty: CoreTy,
    },
    /// `Option::Some(e)`
    Some(Box<Expr>, CoreTy),
    /// `Option::None`
    None(CoreTy),
    /// `Result::Ok(e)`
    Ok(Box<Expr>, CoreTy),
    /// `Result::Err(e)`
    Err(Box<Expr>, CoreTy),
    /// `Machine::init({ fields }) [with { hooks }]`
    MachineInit {
        /// Machine name.
        machine: String,
        /// Solved generic arguments, in declaration order (empty when none are recorded).
        generic_args: Vec<CoreGenericArg>,
        /// Initial tape values.
        fields: Vec<(String, Expr)>,
        /// Optional hook overrides.
        hook_binds: Vec<HookBind>,
        /// Checked result type.
        result_ty: CoreTy,
    },
    /// `Machine::run({ fields }) [handle { arms }] [with { hooks }]`
    MachineRun {
        /// Machine name.
        machine: String,
        /// Solved generic arguments, in declaration order (empty when none are recorded).
        generic_args: Vec<CoreGenericArg>,
        /// Initial tape values.
        fields: Vec<(String, Expr)>,
        /// Optional mid-run effect handler arms.
        handle_arms: Vec<HandleArm>,
        /// Optional hook overrides.
        hook_binds: Vec<HookBind>,
        /// Checked result type.
        result_ty: CoreTy,
    },
    /// `List::fold(list, init, |acc, elem| body)`
    ListFold {
        /// List or `Trace<M>` expression.
        list: Box<Expr>,
        /// Initial accumulator expression.
        init: Box<Expr>,
        /// Accumulator variable name.
        acc_var: VarId,
        /// Element variable name.
        elem_var: VarId,
        /// Step expression.
        body: Box<Expr>,
        /// Checked result type.
        result_ty: CoreTy,
    },
    /// Qualified call `Ns::op(args...)` (builtins, hooks, enum tuple ctors) or unit ctor `Ns::Variant`
    QualCall {
        /// Namespace / enum / width type name.
        ns: String,
        /// Namespace that declares the constructor.
        owner: Option<CtorOwner>,
        /// Operation or variant name.
        op: String,
        /// Resolved standard operation, if this is a primitive call.
        builtin: Option<BuiltinOp>,
        /// Typed resolution target (builtin, declared hook, or declared constructor).
        target: QualTarget,
        /// Arguments (`None` for unit `E::V`, `Some(args)` for `Ns::op(...)`).
        args: Option<Vec<Expr>>,
        /// Checked result type.
        result_ty: CoreTy,
    },
    /// Enum struct constructor `E::V { f: e, ... }`
    CtorStruct {
        /// Enum name.
        enum_name: String,
        /// Namespace that declares the constructor.
        owner: CtorOwner,
        /// Variant name.
        variant: String,
        /// Field initializers.
        fields: Vec<(String, Expr)>,
        /// Checked result type.
        result_ty: CoreTy,
    },
    /// Struct literal `new S { [..base,] f: e, ... }`
    StructLit {
        /// Struct name.
        name: String,
        /// Optional update base `..base`.
        base: Option<Box<Expr>>,
        /// Field initializers.
        fields: Vec<(String, Expr)>,
        /// Checked result type.
        result_ty: CoreTy,
    },
    /// List literal `[e1, e2, ...]`
    List(Vec<Expr>, CoreTy),
    /// List cons `[hd, tl @ ..]`
    ListCons {
        /// Head expression.
        head: Box<Expr>,
        /// Tail list expression.
        tail: Box<Expr>,
        /// Checked result type.
        result_ty: CoreTy,
    },
    /// Plain function / query / law call `f(args...)`
    Call {
        /// Resolved intrinsic for unqualified primitive calls.
        builtin: Option<BuiltinOp>,
        /// Typed resolution target (`Fn`, `Query`, `Law`, `Grammar`, `Mapping`, or `Builtin`).
        target: CalleeTarget,
        /// Callee name.
        callee: String,
        /// Solved generic arguments, in declaration order (empty when none are recorded).
        generic_args: Vec<CoreGenericArg>,
        /// Arguments.
        args: Vec<Expr>,
        /// Checked result type.
        result_ty: CoreTy,
    },
    /// Method call on trace `base.method(args...)` (`.resume()`, `.<input_rule>(arg)`)
    MethodCall {
        /// Receiver expression.
        base: Box<Expr>,
        /// Method / input rule name.
        method: String,
        /// Arguments.
        args: Vec<Expr>,
        /// Checked result type.
        result_ty: CoreTy,
    },
    /// Field or trace projection `base.field` (`.tapes`, `.state`, `.event`, `.last`, `.first`, struct field)
    Field {
        /// Receiver expression.
        base: Box<Expr>,
        /// Field name.
        field: String,
        /// Checked result type.
        result_ty: CoreTy,
    },
    /// `?` propagation.
    Try(Box<Expr>, TryKind, CoreTy),
    /// `assert(cond)` or `assert(cond). rest`
    Assert {
        /// Condition expression.
        cond: Box<Expr>,
        /// Optional continuation expression.
        rest: Option<Box<Expr>>,
        /// Checked result type.
        result_ty: CoreTy,
    },
    /// `let pat [: Type] = value. body`
    Let {
        /// Pattern.
        pat: Pat,
        /// Optional explicit type annotation.
        ty: Option<Box<TypeExpr>>,
        /// Bound expression.
        value: Box<Expr>,
        /// Body expression.
        body: Box<Expr>,
        /// Checked result type.
        result_ty: CoreTy,
    },
    /// `if (cond) { then_br } else { else_br }`
    If {
        /// Condition.
        cond: Box<Expr>,
        /// Then branch.
        then_br: Box<Expr>,
        /// Else branch.
        else_br: Box<Expr>,
        /// Checked result type.
        result_ty: CoreTy,
        /// Coverage site assigned at seal.
        #[serde(skip)]
        site: CovSite,
    },
    /// `match (scrutinee) { pat => body, ... }`
    Match {
        /// Scrutinee expression.
        scrutinee: Box<Expr>,
        /// Match arms.
        arms: Vec<(Pat, Expr)>,
        /// Checked result type.
        result_ty: CoreTy,
        /// Coverage site assigned at seal.
        #[serde(skip)]
        site: CovSite,
    },
    /// Temporal slice match `match (trace) { [.., s1, mid @ .., s2, ..] where { ... } => t, _ => f }`
    TemporalMatch {
        /// Trace expression.
        trace: Box<Expr>,
        /// First step variable.
        s1: VarId,
        /// Intermediate slice variable.
        mid: VarId,
        /// Second step variable.
        s2: VarId,
        /// Temporal `where` clauses.
        clauses: Vec<QueryClause>,
        /// Expression when pattern matches.
        then_br: Box<Expr>,
        /// Fallback expression (`_ => ...`).
        else_br: Box<Expr>,
        /// Checked result type.
        result_ty: CoreTy,
    },
    /// Unary operation.
    Unary {
        /// Operator.
        op: UnOp,
        /// Operand.
        expr: Box<Expr>,
        /// Checked result type.
        result_ty: CoreTy,
    },
    /// Binary operation.
    Binary {
        /// Operator.
        op: BinOp,
        /// Operand domain chosen by the type checker.
        mode: BinaryMode,
        /// Left operand.
        lhs: Box<Expr>,
        /// Right operand.
        rhs: Box<Expr>,
        /// Checked result type.
        result_ty: CoreTy,
    },
    /// Pattern test `expr is pat`.
    IsPat {
        /// Subject expression.
        expr: Box<Expr>,
        /// Pattern to test.
        pat: Pat,
        /// Checked result type.
        result_ty: CoreTy,
    },
}

/// Stable identity of a local variable.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, PartialOrd, Ord)]
pub struct VarId {
    /// Zero-based binder identity in the enclosing declaration.
    pub id: u32,
    /// Source spelling for diagnostics and readable output.
    pub name_hint: String,
}
impl std::ops::Deref for VarId {
    type Target = String;
    fn deref(&self) -> &String {
        &self.name_hint
    }
}
impl std::fmt::Display for VarId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.name_hint.fmt(f)
    }
}

/// Domain of a binary operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum BinaryMode {
    /// Short-circuit Boolean operation.
    Logical,
    /// Equality or ordering.
    Comparison,
    /// Arithmetic or bitwise operation at the given width.
    Numeric(IntWidth),
    /// Deterministic IEEE-754 floating-point arithmetic at the given width.
    Float(FloatWidth),
    /// Sequence concatenation.
    Concat,
}
/// Failure channel propagated by the try operator.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum TryKind {
    /// Propagate absence.
    Option,
    /// Propagate an error payload.
    Result,
}
/// Kind of declaration owning a constructor.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum CtorOwner {
    /// An ordinary enumeration.
    Enum,
    /// Typestate of a named machine.
    MachineState,
}
/// Type expression.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum CoreTy {
    /// `Unit`
    Unit,
    /// `Bool`
    Bool,
    /// `Str`
    Str,
    /// `Bytes`
    Bytes,
    /// `Int`
    Int(IntWidth),
    /// `F32` or `F64`
    Float(FloatWidth),
    /// Binary product, with longer tuples nested on the right.
    Pair(Box<Self>, Box<Self>),
    /// `List<T>`
    List(Box<Self>),
    /// `Option<T>`
    Option(Box<Self>),
    /// `Result<T, E>`
    Result(Box<Self>, Box<Self>),
    /// `Map<K, V>`
    Map(Box<Self>, Box<Self>),
    /// `Set<T>`
    Set(Box<Self>),
    /// Record with its type arguments.
    Struct(String, Vec<Self>),
    /// Enumeration with its type arguments.
    Enum(String, Vec<Self>),
    /// Typestate of a named machine.
    MachineState(MachineRef),
    /// `Trace<M>`
    Trace(MachineRef),
    /// One transition of a machine.
    Step(MachineRef),
    /// Snapshot of machine storage.
    Tapes(MachineRef),
    /// Generic type parameter.
    TypeParam(String),
    /// Const `Nat` index in argument position.
    Nat(ConstNatExpr),
}

impl CoreTy {
    /// Machine of a [`Self::MachineState`], [`Self::Trace`], [`Self::Step`] or [`Self::Tapes`].
    #[must_use]
    pub const fn machine_ref(&self) -> Option<&MachineRef> {
        match self {
            Self::MachineState(m) | Self::Trace(m) | Self::Step(m) | Self::Tapes(m) => Some(m),
            Self::Unit
            | Self::Bool
            | Self::Str
            | Self::Bytes
            | Self::Int(_)
            | Self::Float(_)
            | Self::Pair(..)
            | Self::List(_)
            | Self::Option(_)
            | Self::Result(..)
            | Self::Map(..)
            | Self::Set(_)
            | Self::Struct(..)
            | Self::Enum(..)
            | Self::TypeParam(_)
            | Self::Nat(_) => None,
        }
    }

    /// Machine name of [`Self::machine_ref`].
    #[must_use]
    pub fn machine_name(&self) -> Option<&str> {
        self.machine_ref().map(|m| m.name.as_str())
    }
}
pub use CoreExpr as Expr;
pub use CoreFieldPat as FieldPat;
pub use CoreFn as FnDecl;
pub use CoreIface as HookDecl;
pub use CoreLaw as LawDecl;
pub use CorePat as Pat;
pub use CoreQuery as QueryDecl;
pub use CoreRule as RuleDecl;
pub use CoreTest as TestDecl;
impl CoreExpr {
    #[doc(hidden)]
    #[must_use]
    pub fn reference(&self) -> Option<&str> {
        match self {
            Self::Var(v, _) => Some(&v.name_hint),
            Self::Const(c, _) => Some(c),
            Self::ConstParam { name, .. } => Some(name),
            _ => None,
        }
    }

    /// Coverage site of an `if` / `match`, or [`CovSite::UNASSIGNED`] for any other node.
    #[must_use]
    pub fn cov_site(&self) -> CovSite {
        match self {
            Self::If { site, .. } | Self::Match { site, .. } => *site,
            _ => CovSite::UNASSIGNED,
        }
    }

    /// Checked result type of this node.
    #[must_use]
    pub fn ty(&self) -> &CoreTy {
        match self {
            Self::Unconstrained(result_ty)
            | Self::Unit(.., result_ty)
            | Self::Int(.., result_ty)
            | Self::BigInt(.., result_ty)
            | Self::Float(.., result_ty)
            | Self::Bool(.., result_ty)
            | Self::Str(.., result_ty)
            | Self::Var(.., result_ty)
            | Self::Const(.., result_ty)
            | Self::ConstParam { ty: result_ty, .. }
            | Self::Coerce { result_ty, .. }
            | Self::Tuple(.., result_ty)
            | Self::Quantifier { result_ty, .. }
            | Self::Some(.., result_ty)
            | Self::None(.., result_ty)
            | Self::Ok(.., result_ty)
            | Self::Err(.., result_ty)
            | Self::MachineInit { result_ty, .. }
            | Self::MachineRun { result_ty, .. }
            | Self::ListFold { result_ty, .. }
            | Self::QualCall { result_ty, .. }
            | Self::CtorStruct { result_ty, .. }
            | Self::StructLit { result_ty, .. }
            | Self::List(.., result_ty)
            | Self::ListCons { result_ty, .. }
            | Self::Call { result_ty, .. }
            | Self::MethodCall { result_ty, .. }
            | Self::Field { result_ty, .. }
            | Self::Try(.., result_ty)
            | Self::Assert { result_ty, .. }
            | Self::Let { result_ty, .. }
            | Self::If { result_ty, .. }
            | Self::Match { result_ty, .. }
            | Self::TemporalMatch { result_ty, .. }
            | Self::Unary { result_ty, .. }
            | Self::Binary { result_ty, .. }
            | Self::IsPat { result_ty, .. } => result_ty,
        }
    }
}
/// Extract state name from a [`StatePat`].
#[must_use]
pub fn state_pat_name(sp: &StatePat) -> &str {
    match sp {
        StatePat::Unit(s) | StatePat::Tuple(s, _) | StatePat::Struct(s, _) => s,
    }
}

pub(crate) fn rules_provably_disjoint(a: &RuleDecl, b: &RuleDecl) -> bool {
    // 0. A rule and its else twins (and sibling twins) are disjoint by construction: they share
    //    a functional prefix and split on `C` / `!C` (guarded by `else-condition-not-functional`).
    if a.name != b.name && a.family() == b.family() {
        return true;
    }
    // 1. Different typestate `From` states => disjoint
    if let (Some(sa), Some(sb)) = (&a.state_trans, &b.state_trans)
        && state_pat_name(&sa.from) != state_pat_name(&sb.from)
    {
        return true;
    }
    // 2. Shared tape with disjoint head patterns (bool, int, str, ctor, empty vs cons list)
    for da in &a.diffs {
        if let Some(db) = b.diffs.iter().find(|d| d.tape == da.tape)
            && pats_disjoint(&da.pat, &db.pat)
        {
            return true;
        }
    }
    false
}

fn struct_fields_disjoint(f1: &[FieldPat], f2: &[FieldPat]) -> bool {
    for a in f1 {
        let FieldPat::Named(k1, p1) = a else {
            continue;
        };
        if f2
            .iter()
            .any(|b| matches!(b, FieldPat::Named(k2, p2) if k2 == k1 && pats_disjoint(p1, p2)))
        {
            return true;
        }
    }
    false
}

#[expect(clippy::too_many_lines, reason = "exhaustive structural pattern disjointness check")]
fn pats_disjoint(lhs: &Pat, rhs: &Pat) -> bool {
    match (lhs, rhs) {
        (Pat::At(_, inner), other) | (other, Pat::At(_, inner)) => pats_disjoint(inner, other),
        (Pat::Or(left, right), other) => {
            pats_disjoint(left, other) && pats_disjoint(right, other)
        }
        (other, Pat::Or(left, right)) => {
            pats_disjoint(other, left) && pats_disjoint(other, right)
        }
        (Pat::Int(x), Pat::Int(y)) => x != y,
        (Pat::Str(x), Pat::Str(y)) => x != y,
        (Pat::BigZ(x), Pat::BigZ(y)) => x != y,
        (Pat::U256(x), Pat::U256(y)) => x != y,
        (Pat::Int(x), Pat::BigZ(y)) | (Pat::BigZ(y), Pat::Int(x)) => KayoInt::from(*x) != *y,
        (Pat::Int(x), Pat::U256(y)) | (Pat::U256(y), Pat::Int(x)) => {
            KayoU256::from_i128(*x) != Some(*y)
        }
        (Pat::Float(w1, b1), Pat::Float(w2, b2)) => w1 == w2 && b1 != b2,
        (Pat::Bool(x), Pat::Bool(y)) => x != y,
        (Pat::Some(_), Pat::None)
        | (Pat::None, Pat::Some(_))
        | (Pat::Ok(_), Pat::Err(_))
        | (Pat::Err(_), Pat::Ok(_))
        | (Pat::ListEmpty, Pat::ListSingle(_) | Pat::ListCons { .. })
        | (Pat::ListSingle(_) | Pat::ListCons { .. }, Pat::ListEmpty) => true,
        (Pat::Some(x), Pat::Some(y))
        | (Pat::Ok(x), Pat::Ok(y))
        | (Pat::Err(x), Pat::Err(y))
        | (Pat::ListSingle(x), Pat::ListSingle(y)) => pats_disjoint(x, y),
        (Pat::Tuple(a1, b1), Pat::Tuple(a2, b2)) => pats_disjoint(a1, a2) || pats_disjoint(b1, b2),
        (
            Pat::Ctor {
                enum_name: e1,
                variant: v1,
                args: a1,
                ..
            },
            Pat::Ctor {
                enum_name: e2,
                variant: v2,
                args: a2,
                ..
            },
        ) => {
            e1 == e2
                && (v1 != v2
                    || a1.len() != a2.len()
                    || a1.iter().zip(a2).any(|(x, y)| pats_disjoint(x, y)))
        }
        (
            Pat::CtorStruct {
                enum_name: e1,
                variant: v1,
                fields: f1,
                ..
            },
            Pat::CtorStruct {
                enum_name: e2,
                variant: v2,
                fields: f2,
                ..
            },
        ) => e1 == e2 && (v1 != v2 || struct_fields_disjoint(f1, f2)),
        (
            Pat::Ctor {
                enum_name: e1,
                variant: v1,
                ..
            },
            Pat::CtorStruct {
                enum_name: e2,
                variant: v2,
                ..
            },
        )
        | (
            Pat::CtorStruct {
                enum_name: e1,
                variant: v1,
                ..
            },
            Pat::Ctor {
                enum_name: e2,
                variant: v2,
                ..
            },
        ) => e1 == e2 && v1 != v2,
        (
            Pat::Struct {
                name: n1,
                fields: f1,
            },
            Pat::Struct {
                name: n2,
                fields: f2,
            },
        ) => (n1.is_none() || n2.is_none() || n1 == n2) && struct_fields_disjoint(f1, f2),
        (Pat::ListSingle(x), Pat::ListCons { head, tail })
        | (Pat::ListCons { head, tail }, Pat::ListSingle(x)) => {
            pats_disjoint(x, head) || pats_disjoint(tail, &Pat::ListEmpty)
        }
        (
            Pat::ListCons {
                head: h1,
                tail: t1,
            },
            Pat::ListCons {
                head: h2,
                tail: t2,
            },
        ) => pats_disjoint(h1, h2) || pats_disjoint(t1, t2),
        _ => false,
    }
}

/// Split every `|` alternative (at any depth) into separate `|`-free patterns.
#[must_use]
pub fn expand_or(p: &Pat) -> Vec<Pat> {
    match p {
        Pat::Or(a, b) => {
            let mut out = expand_or(a);
            out.extend(expand_or(b));
            out
        }
        Pat::At(x, inner) => expand_or(inner)
            .into_iter()
            .map(|q| Pat::At(x.clone(), Box::new(q)))
            .collect(),
        Pat::Some(inner) => expand_or(inner)
            .into_iter()
            .map(|q| Pat::Some(Box::new(q)))
            .collect(),
        Pat::Ok(inner) => expand_or(inner)
            .into_iter()
            .map(|q| Pat::Ok(Box::new(q)))
            .collect(),
        Pat::Err(inner) => expand_or(inner)
            .into_iter()
            .map(|q| Pat::Err(Box::new(q)))
            .collect(),
        Pat::ListSingle(inner) => expand_or(inner)
            .into_iter()
            .map(|q| Pat::ListSingle(Box::new(q)))
            .collect(),
        Pat::Tuple(a, b) => {
            let bs = expand_or(b);
            expand_or(a)
                .into_iter()
                .flat_map(|a2| {
                    bs.iter()
                        .map(move |b2| Pat::Tuple(Box::new(a2.clone()), Box::new(b2.clone())))
                })
                .collect()
        }
        Pat::ListCons { head, tail } => {
            let ts = expand_or(tail);
            expand_or(head)
                .into_iter()
                .flat_map(|h2| {
                    ts.iter().map(move |t2| Pat::ListCons {
                        head: Box::new(h2.clone()),
                        tail: Box::new(t2.clone()),
                    })
                })
                .collect()
        }
        Pat::Ctor {
            enum_name,
            variant,
            args,
            owner,
        } => product(&args.iter().map(expand_or).collect::<Vec<_>>())
            .into_iter()
            .map(|args| Pat::Ctor {
                enum_name: enum_name.clone(),
                variant: variant.clone(),
                args,
                owner: *owner,
            })
            .collect(),
        Pat::CtorStruct {
            enum_name,
            variant,
            fields,
            owner,
        } => expand_field_pats(fields)
            .into_iter()
            .map(|fields| Pat::CtorStruct {
                enum_name: enum_name.clone(),
                variant: variant.clone(),
                fields,
                owner: *owner,
            })
            .collect(),
        Pat::Struct { name, fields } => expand_field_pats(fields)
            .into_iter()
            .map(|fields| Pat::Struct {
                name: name.clone(),
                fields,
            })
            .collect(),
        _ => vec![p.clone()],
    }
}

fn expand_field_pats(fields: &[FieldPat]) -> Vec<Vec<FieldPat>> {
    let parts: Vec<Vec<FieldPat>> = fields
        .iter()
        .map(|fp| match fp {
            FieldPat::Named(f, p) => expand_or(p)
                .into_iter()
                .map(|q| FieldPat::Named(f.clone(), q))
                .collect(),
            FieldPat::Shorthand(_) | FieldPat::Rest => vec![fp.clone()],
        })
        .collect();
    product(&parts)
}

fn product<T: Clone>(parts: &[Vec<T>]) -> Vec<Vec<T>> {
    let mut acc: Vec<Vec<T>> = vec![Vec::new()];
    for part in parts {
        let mut next = Vec::with_capacity(acc.len() * part.len());
        for prefix in &acc {
            for item in part {
                let mut v = prefix.clone();
                v.push(item.clone());
                next.push(v);
            }
        }
        acc = next;
    }
    acc
}
#[doc(hidden)]
#[must_use]
pub fn state_expr_name(e: &Expr) -> &str {
    match e {
        Expr::QualCall { op, .. } => op,
        Expr::CtorStruct { variant, .. } => variant,
        Expr::If { then_br, .. } => state_expr_name(then_br),
        Expr::Match { arms, .. } => arms.first().map_or("", |(_, x)| state_expr_name(x)),
        _ => unreachable!("invalid state expression"),
    }
}

macro_rules! define_for_each_child {
    ($(#[$doc:meta])* $name:ident $(, $m:tt)?) => {
$(#[$doc])*
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive child traversal shared by all consumers"
)]
pub fn $name(e: &$($m)? Expr, f: &mut dyn FnMut(&$($m)? Expr)) {
    match e {
        Expr::Unit(_)
        | Expr::Unconstrained(_)
        | Expr::Int(..)
        | Expr::BigInt(..)
        | Expr::Float(..)
        | Expr::Bool(..)
        | Expr::Str(..)
        | Expr::None(_)
        | Expr::Var(..)
        | Expr::Const(..)
        | Expr::ConstParam { .. } => {}
        Expr::Coerce { value, .. } => f(value),
        Expr::Tuple(a, b, _) => {
            f(a);
            f(b);
        }
        Expr::Quantifier { pred, .. } => f(pred),
        Expr::Some(a, _) | Expr::Ok(a, _) | Expr::Err(a, _) | Expr::Try(a, _, _) => f(a),
        Expr::MachineInit {
            fields, hook_binds, ..
        } => {
            for (_, x) in fields {
                f(x);
            }
            for hb in hook_binds {
                for a in &$($m)? hb.args {
                    f(a);
                }
                f(&$($m)? hb.result);
            }
        }
        Expr::MachineRun {
            fields,
            handle_arms,
            hook_binds,
            ..
        } => {
            for (_, x) in fields {
                f(x);
            }
            for a in handle_arms {
                f(&$($m)? a.arg);
            }
            for hb in hook_binds {
                for a in &$($m)? hb.args {
                    f(a);
                }
                f(&$($m)? hb.result);
            }
        }
        Expr::ListFold {
            list, init, body, ..
        } => {
            f(list);
            f(init);
            f(body);
        }
        Expr::QualCall { args, .. } => {
            if let Some(es) = args {
                for a in es {
                    f(a);
                }
            }
        }
        Expr::CtorStruct { fields, .. } => {
            for (_, x) in fields {
                f(x);
            }
        }
        Expr::StructLit { base, fields, .. } => {
            if let Some(b) = base {
                f(b);
            }
            for (_, x) in fields {
                f(x);
            }
        }
        Expr::List(es, _) | Expr::Call { args: es, .. } => {
            for a in es {
                f(a);
            }
        }
        Expr::ListCons { head, tail, .. } => {
            f(head);
            f(tail);
        }
        Expr::MethodCall { base, args, .. } => {
            f(base);
            for a in args {
                f(a);
            }
        }
        Expr::Field { base, .. } => f(base),
        Expr::Assert { cond, rest, .. } => {
            f(cond);
            if let Some(r) = rest {
                f(r);
            }
        }
        Expr::Let { value, body, .. } => {
            f(value);
            f(body);
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            f(cond);
            f(then_br);
            f(else_br);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            f(scrutinee);
            for (_, b) in arms {
                f(b);
            }
        }
        Expr::TemporalMatch {
            trace,
            clauses,
            then_br,
            else_br,
            ..
        } => {
            f(trace);
            for c in clauses {
                match c {
                    QueryClause::Requires(x) | QueryClause::Let(_, x) => f(x),
                    QueryClause::RequiresForall { pred, .. } => f(pred),
                }
            }
            f(then_br);
            f(else_br);
        }
        Expr::Unary { expr, .. } | Expr::IsPat { expr, .. } => f(expr),
        Expr::Binary { lhs, rhs, .. } => {
            f(lhs);
            f(rhs);
        }
    }
}
    };
}

define_for_each_child!(
    /// Visit the direct sub-expressions of `e`.
    for_each_child
);
define_for_each_child!(
    /// Visit the direct sub-expressions of `e` mutably.
    for_each_child_mut, mut
);

#[cfg(test)]
mod spelling_tests {
    use super::{CalleeTarget, QualTarget};

    #[test]
    fn resolved_targets_must_match_their_spelling() {
        let f = CalleeTarget::Fn("f".into());
        assert!(f.is_spelled("f"));
        assert!(!f.is_spelled("g"));
        let hook = QualTarget::Hook {
            effect: "Mem".into(),
            op: "read".into(),
        };
        assert!(hook.is_spelled("Mem", "read", None, None));
        assert!(!hook.is_spelled("Mem", "write", None, None));
        assert!(!hook.is_spelled("Io", "read", None, None));
    }
}
