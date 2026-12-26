#![forbid(unsafe_code)]
//! Monomorphization of generic and const-`Nat` machines and functions.
//!
//! [`CoreProgram::instantiate`] copies each requested template `Decl<args>` into a concrete
//! declaration named by [`InstantiationSpec::mangled_name`], substitutes the arguments for the
//! template's generic parameters, rewrites every closed reference `Decl<args>` to the instance,
//! drops instantiated machine templates, and reseals the result for the Native and Z3 backends.
//! The polymorphic [`CoreProgram`] itself is left untouched for Lean.
//!
//! [`CoreProgram::executable`] needs no request: it closes the whole program from its non-generic
//! declarations, and specializes every function that depends on a const argument.

mod executable;

use super::ast::{AdmittedStates, BinOp, ConstNatExpr, DeclNamespace, TypeExpr};
use super::core_ir::{
    BinaryMode, CalleeTarget, CoreFieldPat, CoreGenericArg, CoreGenericParam, CoreLaw, CoreMachine,
    CoreOrigins, CoreProgram, CoreProgramData, CoreTy, CtorOwner, Expr, FnDecl, GrammarItem,
    IntWidth, LawBody, EnumOrigin, MachineFn, MachineFnRole, MachineInst, MachineRef, MachineTemplate,
    Pat, QualTarget, QueryClause, RuleSignature, StructOrigin, VariantKind, WhereClause,
};
use super::resolve::{CONST_NAT_OUT_OF_RANGE, const_nat_refusal};
use super::span::{LangError, Span};
use super::typed_ir::{machine_of_repr, machine_repr_name, pool_repr_name};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

/// Upper bound on the machine and function instances one [`CoreProgram::instantiate`] call may
/// create.
///
/// The `polymorphic-recursion` check makes the reachable instance set finite; the bound turns any
/// residual unbounded chain into an `instantiation-limit` refusal instead of a hang.
pub const MAX_INSTANCES: usize = 4096;

/// One requested instantiation `name<args>` of a generic declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstantiationSpec {
    /// Namespace of the template: [`DeclNamespace::Machine`] or [`DeclNamespace::Value`].
    pub ns: DeclNamespace,
    /// Template name.
    pub name: String,
    /// Closed generic arguments, one per template parameter, without machine state sets.
    pub args: Vec<TypeExpr>,
}

impl InstantiationSpec {
    /// `name<args>` in `ns`, with every machine state set in `args` replaced by its machine.
    ///
    /// A state set restricts the values at one use of a type and is not part of the instance:
    /// `Sw<Conn::Open>` and `Sw<Conn>` are the same machine.
    #[must_use]
    pub fn new(ns: DeclNamespace, name: impl Into<String>, mut args: Vec<TypeExpr>) -> Self {
        args.iter_mut().for_each(TypeExpr::erase_states);
        Self {
            ns,
            name: name.into(),
            args,
        }
    }

    /// `machine name<args>`.
    #[must_use]
    pub fn machine(name: impl Into<String>, args: Vec<TypeExpr>) -> Self {
        Self::new(DeclNamespace::Machine, name, args)
    }

    /// `fn name<args>`.
    #[must_use]
    pub fn function(name: impl Into<String>, args: Vec<TypeExpr>) -> Self {
        Self::new(DeclNamespace::Value, name, args)
    }

    /// Identifier of the concrete instance: `ZkBatchedGb<2>` becomes `ZkBatchedGb__2`.
    ///
    /// Every `_` of an applied name is written `_u`, as in its arguments, so `f__1<2>` becomes
    /// `f_u_u1__2` and never meets `f<1, 2>`, which becomes `f__1__2`.
    #[must_use]
    pub fn mangled_name(&self) -> String {
        if self.args.is_empty() {
            return self.name.clone();
        }
        escape(&self.name) + &self.mangled_args()
    }

    /// What [`Self::mangled_name`] appends to the name of the template.
    fn mangled_args(&self) -> String {
        let mut out = String::new();
        for a in &self.args {
            out.push_str("__");
            mangle_ty(a, &mut out);
        }
        out
    }

    /// Every closed instantiation of a generic machine named by a type in `program` outside the
    /// generic templates themselves, in declaration order, then every one held as a sub-machine.
    #[must_use]
    pub fn closed_uses(program: &CoreProgramData) -> Vec<Self> {
        let generic: BTreeSet<&str> = program
            .machines
            .iter()
            .filter(|m| !m.generic_params.is_empty())
            .map(|m| m.name.as_str())
            .collect();
        if generic.is_empty() {
            return Vec::new();
        }
        let mut out: Vec<Self> = Vec::new();
        let mut discover = |t: &TypeExpr, params: &[String]| {
            visit_named(t, &mut |n, args| {
                let spec = Self::machine(n, args.to_vec());
                if generic.contains(n)
                    && !args.is_empty()
                    && args.iter().all(|a| is_closed(a, params))
                    && !out.contains(&spec)
                {
                    out.push(spec);
                }
            });
        };
        for (t, params) in declared_types_mut(&mut program.clone()) {
            discover(t, &CoreGenericParam::names(params));
        }
        for r in program
            .refinements
            .iter()
            .filter(|r| !r.generic_params.is_empty())
        {
            let scope = CoreGenericParam::names(&r.generic_params);
            discover(&r.impl_ty, &scope);
            discover(&r.spec_ty, &scope);
            for g in &r.generic_params {
                match g {
                    CoreGenericParam::RefBound {
                        impl_ty, spec_ty, ..
                    } => {
                        discover(impl_ty, &scope);
                        discover(spec_ty, &scope);
                    }
                    CoreGenericParam::Type {
                        abi_bound: Some(abi),
                        ..
                    } => discover(abi, &scope),
                    _ => {}
                }
            }
        }
        for spec in Self::held(program, &generic) {
            if !out.contains(&spec) {
                out.push(spec);
            }
        }
        out
    }

    /// The instances of `generic` machines held as sub-machines, which elaboration replaces by
    /// their lowered `struct`.
    fn held(program: &CoreProgramData, generic: &BTreeSet<&str>) -> Vec<Self> {
        program
            .structs
            .iter()
            .filter(|s| s.generic_params.is_empty())
            .filter_map(|s| program.origins.machine_inst(&s.name))
            .filter(|inst| generic.contains(inst.source.as_str()))
            .map(|inst| Self::machine(inst.source.clone(), inst.args.clone()))
            .collect()
    }

    /// The instance of the machine `name` whose [`Self::mangled_name`] is `mangled`.
    fn demangled(name: &str, mangled: &str) -> Option<Self> {
        let args = mangled
            .strip_prefix(escape(name).as_str())?
            .strip_prefix("__")?;
        let args = args
            .split("__")
            .map(|a| demangle_ty(a).and_then(|(t, rest)| rest.is_empty().then_some(t)))
            .collect::<Option<_>>()?;
        let spec = Self::machine(name, args);
        (spec.mangled_name() == mangled).then_some(spec)
    }
}

/// Names of the instances in a program whose source may declare the name of an instance.
///
/// An instance keeps its [`InstantiationSpec::mangled_name`] unless a declaration that shares a
/// backend namespace has it. A free name appends `_f1`, `_m1` or `_l1` (then `2`, ...) for a
/// function, a machine or a law: a mangled name has `_` only in `__`, `_u`, `_o`, `_c`, `_e`, `_p`,
/// `_n` and `_t`, so no two instances share a name.
#[derive(Default)]
struct Naming {
    /// Names of every declaration except machines.
    taken: BTreeSet<String>,
    /// Names of every machine.
    machines: BTreeSet<String>,
    /// Generic machines.
    templates: BTreeSet<String>,
}

impl Naming {
    fn of(data: &CoreProgramData) -> Self {
        let laws = data
            .laws
            .iter()
            .chain(data.law_groups.iter().flat_map(|g| &g.laws))
            .chain(data.hooks.iter().chain(&data.abis).flat_map(|i| &i.laws));
        let taken = (data.structs.iter().map(|d| &d.name))
            .chain(data.enums.iter().map(|d| &d.name))
            .chain(data.fns.iter().map(|d| &d.name))
            .chain(data.hooks.iter().chain(&data.abis).map(|d| &d.name))
            .chain(data.grammars.iter().map(|d| &d.name))
            .chain(data.queries.iter().map(|d| &d.name))
            .chain(data.consts.iter().map(|d| &d.name))
            .chain(data.relations.iter().map(|d| &d.name))
            .chain(data.mappings.iter().map(|d| &d.name))
            .chain(data.refinements.iter().map(|d| &d.name))
            .chain(data.law_groups.iter().map(|d| &d.name))
            .chain(laws.map(|d| &d.name));
        let templates = data
            .machines
            .iter()
            .filter(|m| !m.generic_params.is_empty());
        Self {
            taken: taken.cloned().collect(),
            machines: data.machines.iter().map(|m| m.name.clone()).collect(),
            templates: templates.map(|m| m.name.clone()).collect(),
        }
    }

    fn free(name: String, kind: char, taken: impl Fn(&str) -> bool) -> String {
        if !taken(&name) {
            return name;
        }
        let mut i = 1_usize;
        loop {
            let candidate = format!("{name}_{kind}{i}");
            if !taken(&candidate) {
                return candidate;
            }
            i += 1;
        }
    }

    /// Name of the instance `spec`.
    ///
    /// A machine instance keeps the name of a declared machine, which the caller refuses, because
    /// composition names the parts of a held instance after it.
    fn instance(&self, spec: &InstantiationSpec) -> String {
        let name = spec.mangled_name();
        if spec.ns == DeclNamespace::Machine {
            return Self::free(name, 'm', |n| self.taken.contains(n));
        }
        let shared = self.templates.contains(&spec.name);
        Self::free(name.clone(), 'f', |n| {
            (shared && n == name) || self.taken.contains(n) || self.machines.contains(n)
        })
    }

    /// Name of the copy of `law` for a machine instance, unlike every name in `copies`.
    fn law(&self, law: &str, spec: &InstantiationSpec, copies: &BTreeSet<String>) -> String {
        let name = format!("{law}{}", spec.mangled_args());
        Self::free(name, 'l', |n| {
            self.taken.contains(n) || self.machines.contains(n) || copies.contains(n)
        })
    }
}

/// `true` when [`CoreProgram::instantiate`] changes `program` even without a requested instance:
/// some `struct`, `enum` or `fn` has a parameter that index erasure removes, or a machine call has
/// closed generic arguments.
///
/// [`InstantiationSpec::closed_uses`] reports only generic machines, so an empty result does not
/// imply that a backend can compile `program` as it is.
#[must_use]
pub fn has_index_params(program: &CoreProgramData) -> bool {
    let mut calls = false;
    program.for_each_expr(|e| {
        visit_exprs(e, &mut |e| {
            if let Expr::MachineInit {
                machine,
                generic_args,
                ..
            }
            | Expr::MachineRun {
                machine,
                generic_args,
                ..
            } = e
            {
                calls |= !generic_args.is_empty()
                    && closed_machine_spec(machine, generic_args).is_some();
            }
        });
    });
    calls || !Erasure::of(program).is_empty()
}

/// Spells a declared name without `__`, the separator of generic arguments.
fn escape(name: &str) -> String {
    name.replace('_', "_u")
}

/// Appends an injective identifier spelling of `t`.
///
/// Every `_` of a declared name is written `_u`; `_o`, `_c` and `_e` open, separate and close the
/// arguments of an applied type, so nesting is recoverable and `M<B<C>>` never meets `M<B_C>`.
fn mangle_ty(t: &TypeExpr, out: &mut String) {
    match t {
        TypeExpr::ConstNat(e) => mangle_nat(e, out),
        TypeExpr::MachineStates(m, _) => mangle_ty(m, out),
        TypeExpr::Named(n, args) => {
            let head = escape(n);
            if args.is_empty() {
                out.push_str(&head);
            } else {
                wrap(&head, args, out);
            }
        }
        TypeExpr::Option(x) => wrap("Option", [&**x], out),
        TypeExpr::List(x) => wrap("List", [&**x], out),
        TypeExpr::Set(x) => wrap("Set", [&**x], out),
        TypeExpr::Pool(x) => wrap("Pool", [&**x], out),
        TypeExpr::Trace(x) => wrap("Trace", [&**x], out),
        TypeExpr::Result(a, b) => wrap("Result", [&**a, &**b], out),
        TypeExpr::Map(a, b) => wrap("Map", [&**a, &**b], out),
        TypeExpr::Tuple(..) => {
            let mut elems = Vec::new();
            let mut cur = t;
            while let TypeExpr::Tuple(a, b, flat) = cur {
                elems.push(&**a);
                cur = b;
                if !flat {
                    break;
                }
            }
            elems.push(cur);
            wrap("Tuple", elems, out);
        }
        TypeExpr::Unit => out.push_str("Unit"),
        TypeExpr::Bool => out.push_str("Bool"),
        TypeExpr::U8 => out.push_str("U8"),
        TypeExpr::U16 => out.push_str("U16"),
        TypeExpr::U32 => out.push_str("U32"),
        TypeExpr::U64 => out.push_str("U64"),
        TypeExpr::I64 => out.push_str("I64"),
        TypeExpr::U256 => out.push_str("U256"),
        TypeExpr::F32 => out.push_str("F32"),
        TypeExpr::F64 => out.push_str("F64"),
        TypeExpr::Int => out.push_str("Int"),
        TypeExpr::Str => out.push_str("Str"),
        TypeExpr::Bytes => out.push_str("Bytes"),
    }
}

/// Appends the linear form `e`: `2 * N + 1` becomes `2_tN_p1`.
fn mangle_nat(e: &ConstNatExpr, out: &mut String) {
    let mut term = |coeff: i64, name: Option<&String>| {
        let first =
            out.is_empty() || out.ends_with("__") || out.ends_with("_o") || out.ends_with("_c");
        match (first, coeff < 0) {
            (false, false) => out.push_str("_p"),
            (_, true) => out.push_str("_n"),
            (true, false) => {}
        }
        let n = coeff.unsigned_abs();
        match name {
            Some(name) if n == 1 => out.push_str(&escape(name)),
            Some(name) => out.extend([n.to_string().as_str(), "_t", &escape(name)]),
            None => out.push_str(&n.to_string()),
        }
    };
    for (name, &coeff) in e.terms() {
        term(coeff, Some(name));
    }
    if e.constant() != 0 || e.terms().is_empty() {
        term(e.constant(), None);
    }
}

fn wrap<'t>(head: &str, args: impl IntoIterator<Item = &'t TypeExpr>, out: &mut String) {
    out.push_str(head);
    for (i, a) in args.into_iter().enumerate() {
        out.push_str(if i == 0 { "_o" } else { "_c" });
        mangle_ty(a, out);
    }
    out.push_str("_e");
}

/// Inverse of [`mangle_ty`]: the type that `s` starts with, and the rest of `s`.
fn demangle_ty(s: &str) -> Option<(TypeExpr, &str)> {
    let mut head = String::new();
    let mut rest = s;
    loop {
        let end = rest.find('_').unwrap_or(rest.len());
        head.push_str(&rest[..end]);
        rest = &rest[end..];
        let Some(after) = rest.strip_prefix("_u") else {
            break;
        };
        head.push('_');
        rest = after;
    }
    if let Some((form, rest)) = demangle_nat(&head, rest) {
        return Some((TypeExpr::ConstNat(form), rest));
    }
    let mut args = Vec::new();
    if let Some(mut inner) = rest.strip_prefix("_o") {
        loop {
            let (arg, after) = demangle_ty(inner)?;
            args.push(arg);
            if let Some(end) = after.strip_prefix("_e") {
                rest = end;
                break;
            }
            inner = after.strip_prefix("_c")?;
        }
    }
    let mut args = args.into_iter();
    let mut arg = || args.next().map(Box::new);
    let t = match head.as_str() {
        "" => return None,
        "Option" => TypeExpr::Option(arg()?),
        "List" => TypeExpr::List(arg()?),
        "Set" => TypeExpr::Set(arg()?),
        "Pool" => TypeExpr::Pool(arg()?),
        "Trace" => TypeExpr::Trace(arg()?),
        "Result" => TypeExpr::Result(arg()?, arg()?),
        "Map" => TypeExpr::Map(arg()?, arg()?),
        "Tuple" => {
            let mut elems = args.rev();
            let last = elems.next()?;
            elems.enumerate().fold(last, |tail, (i, t)| {
                TypeExpr::Tuple(Box::new(t), Box::new(tail), i > 0)
            })
        }
        "Unit" => TypeExpr::Unit,
        "Bool" => TypeExpr::Bool,
        "U8" => TypeExpr::U8,
        "U16" => TypeExpr::U16,
        "U32" => TypeExpr::U32,
        "U64" => TypeExpr::U64,
        "I64" => TypeExpr::I64,
        "U256" => TypeExpr::U256,
        "F32" => TypeExpr::F32,
        "F64" => TypeExpr::F64,
        "Int" => TypeExpr::Int,
        "Str" => TypeExpr::Str,
        "Bytes" => TypeExpr::Bytes,
        n => match n.parse::<u64>() {
            Ok(n) => TypeExpr::ConstNat(ConstNatExpr::lit(n)?),
            Err(_) => TypeExpr::Named(head, args.collect()),
        },
    };
    Some((t, rest))
}

/// Inverse of [`mangle_nat`] after the first `head`, for a form of more than one part.
fn demangle_nat<'s>(head: &str, rest: &'s str) -> Option<(ConstNatExpr, &'s str)> {
    fn name(s: &str) -> Option<(String, &str)> {
        let mut out = String::new();
        let mut rest = s;
        loop {
            let end = rest.find('_').unwrap_or(rest.len());
            out.push_str(&rest[..end]);
            rest = &rest[end..];
            let Some(after) = rest.strip_prefix("_u") else {
                return (!out.is_empty()).then_some((out, rest));
            };
            out.push('_');
            rest = after;
        }
    }
    let mut terms = BTreeMap::new();
    let mut constant = 0;
    let (mut sign, mut part, mut rest) = (1_i64, head.to_owned(), rest);
    if part.is_empty() {
        let after = rest.strip_prefix("_n")?;
        sign = -1;
        (part, rest) = name(after)?;
    } else if !["_p", "_n", "_t"].iter().any(|op| rest.starts_with(op)) {
        return None;
    }
    loop {
        match (part.parse::<i64>(), rest.strip_prefix("_t")) {
            (Ok(n), Some(after)) => {
                let (var, after) = name(after)?;
                terms.insert(var, sign * n);
                rest = after;
            }
            (Ok(n), None) => constant = sign * n,
            (Err(_), _) => {
                terms.insert(part, sign);
            }
        }
        sign = if rest.starts_with("_p") { 1 } else { -1 };
        let Some(after) = rest.strip_prefix("_p").or_else(|| rest.strip_prefix("_n")) else {
            return Some((ConstNatExpr::from_parts(constant, terms), rest));
        };
        (part, rest) = name(after)?;
    }
}

/// `true` when `t` mentions no const-`Nat` variable and none of the type parameters `params`.
pub(super) fn is_closed(t: &TypeExpr, params: &[String]) -> bool {
    match t {
        TypeExpr::ConstNat(e) => e.is_closed(),
        TypeExpr::Named(n, args) => {
            !params.contains(n) && args.iter().all(|a| is_closed(a, params))
        }
        TypeExpr::Option(x)
        | TypeExpr::List(x)
        | TypeExpr::Set(x)
        | TypeExpr::Pool(x)
        | TypeExpr::Trace(x)
        | TypeExpr::MachineStates(x, _) => is_closed(x, params),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            is_closed(a, params) && is_closed(b, params)
        }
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
        | TypeExpr::Bytes => true,
    }
}

/// Applies `f` to `t` and every type inside it.
pub(super) fn visit_types(t: &TypeExpr, f: &mut dyn FnMut(&TypeExpr)) {
    f(t);
    match t {
        TypeExpr::Named(_, args) => args.iter().for_each(|a| visit_types(a, f)),
        TypeExpr::Option(x)
        | TypeExpr::List(x)
        | TypeExpr::Set(x)
        | TypeExpr::Pool(x)
        | TypeExpr::Trace(x)
        | TypeExpr::MachineStates(x, _) => visit_types(x, f),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            visit_types(a, f);
            visit_types(b, f);
        }
        TypeExpr::ConstNat(_)
        | TypeExpr::Unit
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
        | TypeExpr::Bytes => {}
    }
}

pub(super) fn visit_named(t: &TypeExpr, f: &mut dyn FnMut(&str, &[TypeExpr])) {
    visit_types(t, &mut |t| {
        if let TypeExpr::Named(n, args) = t {
            f(n, args);
        }
    });
}

/// Substitutes generic parameters in a surface type and evaluates closed const-`Nat` forms.
#[derive(Clone)]
struct Subst {
    names: Vec<String>,
    args: Vec<TypeExpr>,
    nats: BTreeMap<String, u64>,
}

impl Subst {
    fn new(
        template: &str,
        params: &[CoreGenericParam],
        args: &[TypeExpr],
    ) -> Result<Self, LangError> {
        if params.len() != args.len() {
            return Err(malformed(format!(
                "`{template}` expects {} generic argument(s), found {}",
                params.len(),
                args.len()
            )));
        }
        let mut nats = BTreeMap::new();
        for (p, a) in params.iter().zip(args) {
            match (p, a) {
                (CoreGenericParam::ConstNat { name, min }, TypeExpr::ConstNat(e)) => {
                    super::resolve::check_closed_nat(e).map_err(|x| x.at(Span::default()))?;
                    let n = e.is_lit().ok_or_else(|| {
                        malformed(format!(
                            "`{template}` const argument `{name}` = `{e}` is not closed"
                        ))
                    })?;
                    if n < *min {
                        return Err(LangError::refusal(
                            CONST_NAT_OUT_OF_RANGE,
                            Span::default(),
                            format!(
                                "`{template}` const argument `{name}` = `{n}` is less than its \
                                 bound `{min}`"
                            ),
                        ));
                    }
                    nats.insert(name.clone(), n);
                }
                (CoreGenericParam::Type { .. }, a) if !matches!(a, TypeExpr::ConstNat(_)) => {}
                (p, a) => {
                    return Err(malformed(format!(
                        "`{template}` parameter `{}` cannot take argument `{a:?}`",
                        p.name()
                    )));
                }
            }
        }
        Ok(Self {
            names: params.iter().map(|p| p.name().to_owned()).collect(),
            args: args.to_vec(),
            nats,
        })
    }

    fn ty(&self, t: &mut TypeExpr) -> Result<(), LangError> {
        super::resolve::substitute(t, &self.names, &self.args).map_err(|e| e.at(Span::default()))
    }

    /// [`Self::ty`] with `filler` in the place of every index without a value in range.
    fn ty_or(&self, t: &mut TypeExpr, filler: &ConstNatExpr) {
        match t {
            TypeExpr::Named(_, args) if !args.is_empty() => {
                for a in args {
                    self.ty_or(a, filler);
                }
            }
            TypeExpr::Option(x)
            | TypeExpr::List(x)
            | TypeExpr::Set(x)
            | TypeExpr::Pool(x)
            | TypeExpr::Trace(x)
            | TypeExpr::MachineStates(x, _) => self.ty_or(x, filler),
            TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
                self.ty_or(a, filler);
                self.ty_or(b, filler);
            }
            _ => {
                if self.ty(t).is_err() {
                    *t = TypeExpr::ConstNat(filler.clone());
                }
            }
        }
    }

    /// Core types of the type arguments.
    fn core_types(&self, data: &CoreProgramData) -> BTreeMap<String, CoreTy> {
        self.names
            .iter()
            .zip(&self.args)
            .filter(|(n, _)| !self.nats.contains_key(*n))
            .map(|(n, a)| (n.clone(), core_ty(a, data)))
            .collect()
    }
}

/// A const argument that every parameter of `data` accepts.
///
/// It stands for an index without a value in range in the type of an expression. Only a call that
/// refuses yields a value of such a type, and [`erase_indices`] removes the index.
fn filler(data: &CoreProgramData) -> ConstNatExpr {
    let params = (data.fns.iter().map(|d| &d.generic_params))
        .chain(data.machines.iter().map(|d| &d.generic_params))
        .chain(data.structs.iter().map(|d| &d.generic_params))
        .chain(data.enums.iter().map(|d| &d.generic_params));
    let least = params.flatten().filter_map(|p| match p {
        CoreGenericParam::ConstNat { min, .. } => Some(*min),
        CoreGenericParam::Type { .. } | CoreGenericParam::RefBound { .. } => None,
    });
    least.max().and_then(ConstNatExpr::lit).unwrap_or_default()
}

/// Converts a closed surface type argument into the Core type the checker assigns to it.
fn core_ty(t: &TypeExpr, data: &CoreProgramData) -> CoreTy {
    let bx = |t: &TypeExpr| Box::new(core_ty(t, data));
    match t {
        TypeExpr::Unit => CoreTy::Unit,
        TypeExpr::Bool => CoreTy::Bool,
        TypeExpr::Str => CoreTy::Str,
        TypeExpr::Bytes => CoreTy::Bytes,
        TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::Int
        | TypeExpr::U256 => CoreTy::Int(super::core_ir::IntWidth::from_type(t)),
        TypeExpr::F32 => CoreTy::Float(super::core_ir::FloatWidth::F32),
        TypeExpr::F64 => CoreTy::Float(super::core_ir::FloatWidth::F64),
        TypeExpr::Option(x) => CoreTy::Option(bx(x)),
        TypeExpr::List(x) => CoreTy::List(bx(x)),
        TypeExpr::Set(x) => CoreTy::Set(bx(x)),
        TypeExpr::Result(a, b) => CoreTy::Result(bx(a), bx(b)),
        TypeExpr::Map(a, b) => CoreTy::Map(bx(a), bx(b)),
        TypeExpr::Tuple(a, b, _) => CoreTy::Pair(bx(a), bx(b)),
        TypeExpr::Trace(x) => match x.unrestricted() {
            TypeExpr::Named(n, args) => CoreTy::Trace(MachineRef {
                args: args.iter().map(|a| core_arg(a, data)).collect(),
                ..MachineRef::plain(n.clone())
            }),
            other => CoreTy::List(Box::new(core_ty(other, data))),
        },
        TypeExpr::Pool(x) => match x.unrestricted() {
            TypeExpr::Named(n, _) => CoreTy::Struct(pool_repr_name(n), vec![]),
            other => core_ty(other, data),
        },
        TypeExpr::ConstNat(e) => CoreTy::Nat(e.clone()),
        TypeExpr::MachineStates(m, _) => core_ty(m, data),
        TypeExpr::Named(n, args) => {
            let instance = InstantiationSpec::machine(n.clone(), args.clone());
            let args = args.iter().map(|a| core_ty(a, data)).collect();
            if data.enums.iter().any(|e| &e.name == n) {
                CoreTy::Enum(n.clone(), args)
            } else if data.machines.iter().any(|m| &m.name == n) {
                CoreTy::Struct(machine_repr_name(&instance.mangled_name()), vec![])
            } else {
                CoreTy::Struct(n.clone(), args)
            }
        }
    }
}

fn core_arg(t: &TypeExpr, data: &CoreProgramData) -> CoreGenericArg {
    match core_ty(t, data) {
        CoreTy::Nat(e) => CoreGenericArg::Nat(e),
        t => CoreGenericArg::Type(t),
    }
}

/// Spells every mention of `params` in `t` as a [`CoreTy::TypeParam`].
fn parameters(t: &mut CoreTy, params: &[CoreGenericParam]) {
    match t {
        CoreTy::Struct(n, args) if args.is_empty() && params.iter().any(|p| p.name() == n) => {
            *t = CoreTy::TypeParam(std::mem::take(n));
        }
        CoreTy::Struct(_, args) | CoreTy::Enum(_, args) => {
            for a in args {
                parameters(a, params);
            }
        }
        CoreTy::Pair(a, b) | CoreTy::Result(a, b) | CoreTy::Map(a, b) => {
            parameters(a, params);
            parameters(b, params);
        }
        CoreTy::List(x) | CoreTy::Option(x) | CoreTy::Set(x) => parameters(x, params),
        _ => {}
    }
}

/// Surface spelling of a closed Core type argument; `None` for an open type or a type without one.
fn closed_type_expr(t: &CoreTy) -> Option<TypeExpr> {
    let bx = |t: &CoreTy| closed_type_expr(t).map(Box::new);
    Some(match t {
        CoreTy::Unit => TypeExpr::Unit,
        CoreTy::Bool => TypeExpr::Bool,
        CoreTy::Str => TypeExpr::Str,
        CoreTy::Bytes => TypeExpr::Bytes,
        CoreTy::Int(w) => w.to_type_expr(),
        CoreTy::Float(w) => w.to_type_expr(),
        CoreTy::Nat(e) => TypeExpr::ConstNat(e.is_lit().and_then(ConstNatExpr::lit)?),
        CoreTy::List(x) => TypeExpr::List(bx(x)?),
        CoreTy::Option(x) => TypeExpr::Option(bx(x)?),
        CoreTy::Set(x) => TypeExpr::Set(bx(x)?),
        CoreTy::Result(a, b) => TypeExpr::Result(bx(a)?, bx(b)?),
        CoreTy::Map(a, b) => TypeExpr::Map(bx(a)?, bx(b)?),
        CoreTy::Pair(a, b) => {
            TypeExpr::Tuple(bx(a)?, bx(b)?, matches!(b.as_ref(), CoreTy::Pair(..)))
        }
        CoreTy::Struct(n, args) | CoreTy::Enum(n, args) => TypeExpr::Named(
            n.clone(),
            args.iter().map(closed_type_expr).collect::<Option<_>>()?,
        ),
        CoreTy::Trace(m) => {
            let args = closed_machine_spec(&m.name, &m.args)?.args;
            TypeExpr::Trace(Box::new(TypeExpr::Named(m.name.clone(), args)))
        }
        CoreTy::TypeParam(_) | CoreTy::MachineState(_) | CoreTy::Step(_) | CoreTy::Tapes(_) => {
            return None;
        }
    })
}

/// The instance that `machine::<args>` names; `None` while an argument is open.
fn closed_machine_spec(machine: &str, args: &[CoreGenericArg]) -> Option<InstantiationSpec> {
    let args = args
        .iter()
        .map(|a| match a {
            CoreGenericArg::Type(t) => closed_type_expr(t),
            CoreGenericArg::Nat(e) => closed_type_expr(&CoreTy::Nat(e.clone())),
        })
        .collect::<Option<_>>()?;
    Some(InstantiationSpec::machine(machine, args))
}

/// In-place rewriting of the Core types and declaration names of one instance.
#[derive(Default)]
struct Rewriter<'s> {
    /// Template name and instance name (self references inside a machine instance).
    rename: Option<(&'s str, &'s str)>,
    /// What composition names the lowered parts of that machine instance after.
    parts: String,
    /// Type parameter name to Core type.
    types: BTreeMap<String, CoreTy>,
    /// Const parameter name to value.
    nats: BTreeMap<String, u64>,
    /// Replaces a const argument without a value in range, in types.
    filler: ConstNatExpr,
    /// Names of the instances; mangled names when absent.
    naming: Option<&'s Naming>,
    open: Option<&'s OpenParts>,
    /// Closed representation to the open one and its arguments.
    closed: RefCell<BTreeMap<String, (String, Vec<CoreTy>)>>,
    /// Generic parameters to erase.
    erasure: Erasure,
    /// Generic machines whose closed references are redirected to instances.
    generic: BTreeSet<String>,
    /// Specialized functions, whose closed calls are redirected to instances.
    fns: SpecializedFns,
    /// Type parameters in scope of the rewritten expression.
    scope: Vec<String>,
    /// Declarations that give the members of a matched `struct` or `enum` their types.
    data: Option<&'s CoreProgramData>,
    /// Instances that the redirected references name.
    queue: Vec<InstantiationSpec>,
}

/// Name and parameters of every function that is replaced by its instances.
type SpecializedFns = BTreeMap<String, Vec<CoreGenericParam>>;

/// Declarations whose closed references are redirected to instances.
struct Templates {
    machines: BTreeSet<String>,
    fns: SpecializedFns,
    open: OpenParts,
    /// Names of the instances; mangled names when absent.
    naming: Option<Naming>,
    /// Replaces a const argument without a value in range, in types.
    filler: ConstNatExpr,
}

/// The `struct` and the state `enum` of every machine instance whose arguments mention parameters.
///
/// Composition quantifies them over those parameters, so `C__T__Inst<U8>` is `C__U8__Inst`.
#[derive(Default)]
struct OpenParts(BTreeMap<String, OpenPart>);

struct OpenPart {
    /// The open instance.
    machine: InstantiationSpec,
    /// Parameters of the declaration.
    params: Vec<String>,
    /// What the name of the declaration appends to the name of the instance.
    suffix: String,
}

impl OpenParts {
    fn of(data: &CoreProgramData) -> Self {
        let mut generic = data
            .machines
            .iter()
            .filter(|m| !m.generic_params.is_empty())
            .peekable();
        if generic.peek().is_none() {
            return Self::default();
        }
        let generic: Vec<&str> = generic.map(|m| m.name.as_str()).collect();
        let insts: BTreeMap<&str, &MachineInst> = data
            .structs
            .iter()
            .filter_map(|s| data.origins.machine_inst(&s.name))
            .map(|inst| (inst.machine.as_str(), inst))
            .collect();
        let structs = data.structs.iter().map(|d| {
            let inst = data.origins.machine_inst(&d.name);
            (&d.name, &d.generic_params, inst)
        });
        let enums = data.enums.iter().map(|d| {
            let machine = data.origins.machine_of_states(&d.name);
            (&d.name, &d.generic_params, machine.and_then(|m| insts.get(m).copied()))
        });
        let parts = structs.chain(enums).filter_map(|(name, params, inst)| {
            let inst = inst?;
            if params.is_empty() || !generic.contains(&inst.source.as_str()) {
                return None;
            }
            let part = OpenPart {
                machine: InstantiationSpec::machine(inst.source.clone(), inst.args.clone()),
                params: CoreGenericParam::names(params),
                suffix: name.strip_prefix(inst.machine.as_str())?.to_owned(),
            };
            Some((name.clone(), part))
        });
        Self(parts.collect())
    }

    fn contains(&self, name: &str) -> bool {
        self.0.contains_key(name)
    }

    /// Name of the declaration that `name` applied to the closed `args` is.
    fn close(&self, name: &str, args: &[TypeExpr], generic: &BTreeSet<String>) -> Option<String> {
        let machine = self.close_machine(name, args, generic)?;
        Some(machine.mangled_name() + &self.0.get(name)?.suffix)
    }

    /// The machine instance that the declaration `name` applied to the closed `args` stands for.
    fn close_machine(
        &self,
        name: &str,
        args: &[TypeExpr],
        generic: &BTreeSet<String>,
    ) -> Option<InstantiationSpec> {
        let part = self.0.get(name)?;
        if args.len() != part.params.len() {
            return None;
        }
        let args: Vec<_> = args.iter().map(|a| source_type(a, generic)).collect();
        let mut machine = part.machine.clone();
        for a in &mut machine.args {
            super::resolve::substitute(a, &part.params, &args).ok()?;
        }
        Some(InstantiationSpec::new(machine.ns, machine.name, machine.args))
    }
}

/// `t` with every representation of a machine as the machine. `generic` names the generic machines.
fn source_type(t: &TypeExpr, generic: &BTreeSet<String>) -> TypeExpr {
    let mut t = t.clone();
    edit_values(&mut t, &|n, args| {
        let instance = machine_of_repr(n).filter(|_| args.is_empty())?;
        let applied = generic
            .iter()
            .find_map(|g| InstantiationSpec::demangled(g, instance));
        Some(applied.map_or_else(
            || TypeExpr::Named(instance.to_owned(), Vec::new()),
            |spec| TypeExpr::Named(spec.name, spec.args),
        ))
    });
    t
}

/// `t` with every instance of a machine in `generic` as the machine applied to its arguments.
fn declared_type(t: &TypeExpr, generic: &BTreeSet<String>) -> TypeExpr {
    let mut t = t.clone();
    edit_values(&mut t, &|n, args| {
        let applied = |g: &String| InstantiationSpec::demangled(g, n);
        let spec = generic.iter().filter(|_| args.is_empty()).find_map(applied)?;
        let args = spec.args.iter().map(|a| declared_type(a, generic)).collect();
        Some(TypeExpr::Named(spec.name, args))
    });
    t
}

/// Inverse of [`source_type`].
fn repr_type(t: &TypeExpr, data: &CoreProgramData) -> TypeExpr {
    let mut t = t.clone();
    edit_values(&mut t, &|n, args| {
        let instance = InstantiationSpec::machine(n, args.to_vec()).mangled_name();
        let repr = machine_repr_name(&instance);
        let known = data.machines.iter().any(|m| m.name == n)
            && data.structs.iter().any(|s| s.name == repr);
        known.then(|| TypeExpr::Named(repr, Vec::new()))
    });
    t
}

impl CoreProgram {
    /// The type of the values of the source type `t`: every machine is its representation, with the
    /// state sets that `t` has.
    #[must_use]
    pub fn value_type(&self, t: &TypeExpr) -> TypeExpr {
        let mut out = t.clone();
        match &mut out {
            TypeExpr::Trace(_) | TypeExpr::Pool(_) => {}
            TypeExpr::Named(n, args) => {
                if let Some(repr) = self.machine_repr(n, args) {
                    let states = AdmittedStates::of_args(args);
                    let machine = TypeExpr::Named(repr.to_owned(), Vec::new());
                    out = if states.in_args().is_empty() {
                        machine
                    } else {
                        TypeExpr::MachineStates(Box::new(machine), states)
                    };
                } else {
                    for a in args {
                        *a = self.value_type(a);
                    }
                }
            }
            other => {
                other.children_mut().for_each(|c| *c = self.value_type(c));
                other.join_state_sets();
            }
        }
        out
    }

    /// Name of the `struct` that represents a value of the machine `name` applied to `args`.
    fn machine_repr(&self, name: &str, args: &[TypeExpr]) -> Option<&str> {
        let mut erased = args.to_vec();
        erased.iter_mut().for_each(TypeExpr::erase_states);
        let instance = InstantiationSpec::machine(name, erased.clone()).mangled_name();
        self.origins.structs.iter().find_map(|(repr, origin)| {
            let StructOrigin::MachineInst(i) = origin else { return None };
            let same = i.machine == instance || (i.source == name && i.args == erased);
            same.then_some(repr.as_str())
        })
    }
}

/// Replaces every named type in `t`, outermost first, for which `f` returns another. The machine of
/// a trace is not the type of a value.
fn edit_values(t: &mut TypeExpr, f: &dyn Fn(&str, &[TypeExpr]) -> Option<TypeExpr>) {
    match t {
        TypeExpr::Named(n, args) => {
            if let Some(new) = f(n, args) {
                *t = new;
            } else {
                for a in args {
                    edit_values(a, f);
                }
            }
        }
        TypeExpr::Option(x)
        | TypeExpr::List(x)
        | TypeExpr::Set(x)
        | TypeExpr::MachineStates(x, _) => edit_values(x, f),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            edit_values(a, f);
            edit_values(b, f);
        }
        _ => {}
    }
}

/// Closed representations that composition did not synthesize.
#[derive(Default)]
struct ClosedParts {
    structs: BTreeMap<String, super::core_ir::StructDecl>,
    enums: BTreeMap<String, super::core_ir::EnumDecl>,
    /// The open declaration that each closed one is made from, and the machine it stands for.
    made_from: BTreeMap<String, (String, InstantiationSpec)>,
}

impl ClosedParts {
    /// Declares the closed form of the part that `spec` names, unless `data` has it.
    fn declare(
        &mut self,
        spec: &InstantiationSpec,
        data: &CoreProgramData,
        templates: &Templates,
        queue: &mut Vec<InstantiationSpec>,
    ) -> Result<(), LangError> {
        let closed = (templates.open.close(&spec.name, &spec.args, &templates.machines))
            .zip(templates.open.close_machine(&spec.name, &spec.args, &templates.machines));
        let Some((name, machine)) = closed else {
            return Err(unknown(spec));
        };
        if declares(data, &name)
            || self.structs.contains_key(&name)
            || self.enums.contains_key(&name)
        {
            return Ok(());
        }
        self.made_from.insert(name.clone(), (spec.name.clone(), machine));
        if let Some(s) = data.structs.iter().find(|s| s.name == spec.name) {
            let subst = Subst::new(&spec.name, &s.generic_params, &spec.args)?;
            let mut s = s.clone();
            s.name = name;
            s.generic_params.clear();
            for f in &mut s.fields {
                subst.ty_or(&mut f.ty, &templates.filler);
                templates.redirect(&mut f.ty, &[], queue);
            }
            self.structs.insert(s.name.clone(), s);
        } else if let Some(e) = data.enums.iter().find(|e| e.name == spec.name) {
            let subst = Subst::new(&spec.name, &e.generic_params, &spec.args)?;
            let mut e = e.clone();
            e.name = name;
            e.generic_params.clear();
            for t in variant_types_mut(&mut e.variants) {
                subst.ty_or(t, &templates.filler);
                templates.redirect(t, &[], queue);
            }
            self.enums.insert(e.name.clone(), e);
        }
        Ok(())
    }

    fn add_to(self, draft: &mut CoreProgramData) {
        for (name, (open, spec)) in self.made_from {
            inherit_ownership(draft, DeclNamespace::Type, &open, &name);
            let machine = spec.mangled_name();
            if let Some(inst) = draft.origins.machine_inst(&open) {
                let inst = MachineInst { machine, args: spec.args, ..inst.clone() };
                draft.origins.structs.insert(name, StructOrigin::MachineInst(Box::new(inst)));
            } else {
                draft.origins.enums.insert(name, EnumOrigin::MachineState { machine });
            }
        }
        draft.structs.extend(self.structs.into_values());
        draft.enums.extend(self.enums.into_values());
    }
}

/// Every type written in the payloads of `variants`.
fn variant_types_mut(variants: &mut [super::core_ir::VariantDecl]) -> Vec<&mut TypeExpr> {
    let mut out: Vec<&mut TypeExpr> = Vec::new();
    for v in variants {
        match &mut v.kind {
            VariantKind::Unit => {}
            VariantKind::Tuple(ts) => out.extend(ts.iter_mut()),
            VariantKind::Struct(fs) => out.extend(fs.iter_mut().map(|f| &mut f.ty)),
        }
    }
    out
}

impl Templates {
    /// What the instance `spec` of a synthesized function stands for.
    fn fn_origin(&self, spec: &InstantiationSpec, data: &CoreProgramData) -> Option<MachineFn> {
        let mut origin = data.origins.fns.get(&spec.name)?.clone();
        let template = data.fns.iter().find(|f| f.name == spec.name)?;
        let close = |machine: &mut String| {
            let repr = machine_repr_name(machine);
            let Some(part) = self.open.0.get(&repr) else { return };
            let arg = |p: &String| {
                let at = template.generic_params.iter().position(|q| q.name() == p)?;
                spec.args.get(at).cloned()
            };
            let args = part.params.iter().map(arg).collect::<Option<Vec<_>>>();
            if let Some(closed) =
                args.and_then(|args| self.open.close_machine(&repr, &args, &self.machines))
            {
                *machine = closed.mangled_name();
            }
        };
        close(&mut origin.machine);
        if let MachineFnRole::HandledRule { handlers, .. } = &mut origin.role {
            for (_, handler) in handlers {
                close(handler);
            }
        }
        Some(origin)
    }

    fn redirect(&self, t: &mut TypeExpr, params: &[String], queue: &mut Vec<InstantiationSpec>) {
        redirect(t, params, self.instances(), queue);
    }

    fn instances(&self) -> InstanceNames<'_> {
        InstanceNames {
            generic: &self.machines,
            naming: self.naming.as_ref(),
            open: Some(&self.open),
        }
    }
}

/// How references to instances are named.
#[derive(Clone, Copy)]
struct InstanceNames<'s> {
    /// Generic machines whose closed references are redirected to instances.
    generic: &'s BTreeSet<String>,
    /// Names of the instances; mangled names when absent.
    naming: Option<&'s Naming>,
    /// Representations of open instances; none when absent.
    open: Option<&'s OpenParts>,
}

/// Name of the instance `spec` under `naming`.
fn instance_name(naming: Option<&Naming>, spec: &InstantiationSpec) -> String {
    naming.map_or_else(|| spec.mangled_name(), |n| n.instance(spec))
}

/// `true` when a const argument of `args` has no value that its parameter in `params` accepts.
fn out_of_range(params: &[CoreGenericParam], args: &[CoreGenericArg]) -> bool {
    params.iter().zip(args).any(|(p, a)| match (p, a) {
        (CoreGenericParam::ConstNat { min, .. }, CoreGenericArg::Nat(e)) => {
            e.is_closed() && e.is_lit().is_none_or(|n| n < *min)
        }
        _ => false,
    })
}

/// Declaration name to one flag per parameter; `false` for an erased parameter.
type Kept = BTreeMap<String, Vec<bool>>;

/// Every `struct`, `enum` and `fn` with an erased parameter.
#[derive(Default)]
struct Erasure {
    data: Kept,
    fns: Kept,
}

impl Erasure {
    /// A parameter of a `struct` or `enum` survives when a field stores a value of it, and a
    /// parameter of a `fn` when the erased signature mentions it.
    ///
    /// A const `Nat` indexes only declarations, so it survives only as the argument of a generic
    /// machine that has no instance, or in a `fn` that reads it.
    fn of(program: &CoreProgramData) -> Self {
        let Self { mut data, mut fns } = Self::flags(program);
        data.retain(|_, flags| flags.contains(&false));
        fns.retain(|_, flags| flags.contains(&false));
        Self { data, fns }
    }

    /// The flags of every `struct`, `enum` and generic `fn`, with or without an erased parameter.
    fn flags(program: &CoreProgramData) -> Self {
        let mut decls: Vec<(&str, &[CoreGenericParam], Vec<&TypeExpr>)> = Vec::new();
        for s in &program.structs {
            let types = s.fields.iter().map(|f| &f.ty).collect();
            decls.push((&s.name, &s.generic_params, types));
        }
        for e in &program.enums {
            let mut types = Vec::new();
            for v in &e.variants {
                match &v.kind {
                    VariantKind::Unit => {}
                    VariantKind::Tuple(ts) => types.extend(ts),
                    VariantKind::Struct(fs) => types.extend(fs.iter().map(|f| &f.ty)),
                }
            }
            decls.push((&e.name, &e.generic_params, types));
        }
        let mut data: Kept = decls
            .iter()
            .map(|(n, params, _)| ((*n).to_owned(), vec![false; params.len()]))
            .collect();
        loop {
            let mut changed = false;
            for (name, params, types) in &decls {
                let mut stored = BTreeSet::new();
                for t in types {
                    stored_params(t, &data, &mut stored);
                }
                let flags = params.iter().map(|p| stored.contains(p.name())).collect();
                if data.get(*name) != Some(&flags) {
                    data.insert((*name).to_owned(), flags);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let mut fns = Kept::new();
        let generic = || program.fns.iter().filter(|f| !f.generic_params.is_empty());
        for f in generic() {
            fns.insert(f.name.clone(), vec![false; f.generic_params.len()]);
        }
        loop {
            let mut changed = false;
            for f in generic() {
                let mut stored = BTreeSet::new();
                for t in f.params.iter().map(|p| &p.ty).chain([&f.ret_ty]) {
                    stored_params(t, &data, &mut stored);
                }
                let mut in_body = BTreeSet::new();
                for e in f.requires.iter().chain(&f.decreases).chain([&f.body]) {
                    body_params(e, &data, &fns, &mut in_body);
                }
                let kept = |p: &CoreGenericParam| {
                    stored.contains(p.name()) || (p.is_const_nat() && in_body.contains(p.name()))
                };
                let flags = f.generic_params.iter().map(kept).collect();
                if fns.get(&f.name) != Some(&flags) {
                    fns.insert(f.name.clone(), flags);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        Self { data, fns }
    }

    fn is_empty(&self) -> bool {
        self.data.is_empty() && self.fns.is_empty()
    }
}

/// The generic machines whose instances may behave differently.
struct Dependence {
    flags: Erasure,
    /// Parameters of every generic machine.
    params: BTreeMap<String, Vec<CoreGenericParam>>,
    /// Generic machines with a tape, state, signature or rule that depends on a parameter.
    machines: BTreeSet<String>,
}

impl Dependence {
    fn of(data: &CoreProgramData) -> Self {
        let generic = || {
            data.machines
                .iter()
                .filter(|m| !m.generic_params.is_empty())
        };
        let mut out = Self {
            flags: Erasure::flags(data),
            params: generic()
                .map(|m| (m.name.clone(), m.generic_params.clone()))
                .collect(),
            machines: BTreeSet::new(),
        };
        for m in generic() {
            let mut own = m.clone();
            // The header names implemented interfaces, whose laws are not laws of the machine.
            own.ifaces.clear();
            let mut read = BTreeSet::new();
            for t in machine_types_mut(&mut own) {
                stored_params(t, &out.flags.data, &mut read);
            }
            for e in machine_exprs_mut(&mut own) {
                out.reads(e, &mut read);
            }
            if m.generic_params.iter().any(|p| read.contains(p.name())) {
                out.machines.insert(m.name.clone());
            }
        }
        out
    }

    /// Collects the parameters on whose arguments the value of `e` may depend.
    fn reads(&self, e: &Expr, out: &mut BTreeSet<String>) {
        body_params(e, &self.flags.data, &self.flags.fns, out);
        visit_exprs(e, &mut |e| {
            let mut mentioned = |t: &CoreTy| {
                executable::any_type(t, &mut |t| {
                    if let CoreTy::TypeParam(p) = t {
                        out.insert(p.clone());
                    }
                    false
                });
            };
            mentioned(e.ty());
            if let Expr::Call { generic_args, .. } = e {
                for a in generic_args {
                    if let CoreGenericArg::Type(t) = a {
                        mentioned(t);
                    }
                }
            }
        });
    }

    /// `true` when `law` ranges over a generic machine and it or the machine depends on a
    /// parameter of that machine.
    fn law(&self, law: &CoreLaw) -> bool {
        let (LawBody::Steps { machine, body, .. } | LawBody::Runs { machine, body, .. }) =
            &law.body
        else {
            return false;
        };
        let Some(params) = self.params.get(machine) else {
            return false;
        };
        self.machines.contains(machine) || {
            let mut read = BTreeSet::new();
            self.reads(body, &mut read);
            params.iter().any(|p| read.contains(p.name()))
        }
    }
}

/// `e`, the body of a function with the parameters `params`, for the const arguments `args`.
///
/// Returns `None` when an argument has no representable value.
#[must_use]
pub fn with_const_args(
    e: &Expr,
    params: &[CoreGenericParam],
    args: &[CoreGenericArg],
) -> Option<Expr> {
    fn apply(e: &mut Expr, nats: &BTreeMap<&str, &ConstNatExpr>) -> Option<()> {
        match e {
            Expr::ConstParam { name, ty } => {
                *e = linear(nats.get(name.as_str())?, ty);
                return Some(());
            }
            Expr::Call { generic_args, .. }
            | Expr::MachineInit { generic_args, .. }
            | Expr::MachineRun { generic_args, .. } => {
                for a in generic_args {
                    if let CoreGenericArg::Nat(n) = a {
                        *n = n.subst(|v| nats.get(v).copied().cloned())?;
                    }
                }
            }
            _ => {}
        }
        let mut done = Some(());
        super::core_ir::for_each_child_mut(e, &mut |c| done = done.and_then(|()| apply(c, nats)));
        lower_literal_coerce(e);
        done
    }
    let nats = params
        .iter()
        .zip(args)
        .filter_map(|(p, a)| match a {
            CoreGenericArg::Nat(n) => Some((p.name(), n)),
            CoreGenericArg::Type(_) => None,
        })
        .collect();
    let mut out = e.clone();
    apply(&mut out, &nats)?;
    Some(out)
}

/// The linear form `n` as an expression of the type `ty`.
fn linear(n: &ConstNatExpr, ty: &CoreTy) -> Expr {
    let int = |n: i64| Expr::Int(i128::from(n), ty.clone());
    let binary = |op, lhs, rhs| Expr::Binary {
        op,
        mode: BinaryMode::Numeric(IntWidth::Int),
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
        result_ty: ty.clone(),
    };
    n.terms()
        .iter()
        .fold(int(n.constant()), |sum, (name, coeff)| {
            let value = Expr::ConstParam {
                name: name.clone(),
                ty: ty.clone(),
            };
            binary(BinOp::Add, sum, binary(BinOp::Mul, int(*coeff), value))
        })
}

/// Collects the names and const variables that `t` mentions outside the parameters `kept` erases.
fn stored_params(t: &TypeExpr, kept: &Kept, out: &mut BTreeSet<String>) {
    let mut erased = t.clone();
    erase_type(&mut erased, kept);
    visit_types(&erased, &mut |t| match t {
        TypeExpr::Named(n, args) if args.is_empty() => {
            out.insert(n.clone());
        }
        TypeExpr::ConstNat(e) => out.extend(e.vars().map(str::to_owned)),
        _ => {}
    });
}

/// [`stored_params`] of the `let` annotations in `e`, and the const variables that `e` reads,
/// applies a machine to, or passes to a parameter that `fns` keeps.
fn body_params(e: &Expr, kept: &Kept, fns: &Kept, out: &mut BTreeSet<String>) {
    visit_exprs(e, &mut |e| match e {
        Expr::Let { ty: Some(t), .. } => stored_params(t, kept, out),
        Expr::ConstParam { name, .. } => {
            out.insert(name.clone());
        }
        Expr::Call {
            target: CalleeTarget::Fn(f),
            generic_args,
            ..
        } => {
            for (a, kept) in generic_args.iter().zip(fns.get(f).into_iter().flatten()) {
                if let CoreGenericArg::Nat(n) = a
                    && *kept
                {
                    out.extend(n.vars().map(str::to_owned));
                }
            }
        }
        Expr::MachineInit { generic_args, .. } | Expr::MachineRun { generic_args, .. } => {
            for a in generic_args {
                if let CoreGenericArg::Nat(n) = a {
                    out.extend(n.vars().map(str::to_owned));
                }
            }
        }
        _ => {}
    });
}

/// Applies `f` to `e` and every expression inside it.
fn visit_exprs(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(e);
    super::core_ir::for_each_child(e, &mut |c| visit_exprs(c, f));
}

fn retain_kept<T>(kept: &Kept, name: &str, args: &mut Vec<T>) {
    if let Some(flags) = kept.get(name)
        && flags.len() == args.len()
    {
        let mut flags = flags.iter();
        args.retain(|_| flags.next().copied().unwrap_or(true));
    }
}

impl<'d> Rewriter<'d> {
    fn name(&self, n: &mut String) {
        if let Some((from, to)) = self.rename {
            if n == from {
                to.clone_into(n);
            } else if let Some(suffix) = n.strip_prefix(from)
                && suffix.starts_with("__")
            {
                let part = format!("{}{suffix}", self.parts);
                let declared = |n: &str| self.data.is_some_and(|d| declares(d, n));
                if declared(&part) || !declared(n) {
                    *n = part;
                }
            }
        }
    }

    fn ty(&mut self, t: &mut CoreTy) {
        match t {
            CoreTy::TypeParam(p) => {
                if let Some(mut c) = self.types.get(p.as_str()).cloned() {
                    let types = std::mem::take(&mut self.types);
                    self.ty(&mut c);
                    self.types = types;
                    *t = c;
                }
            }
            CoreTy::MachineState(m) | CoreTy::Trace(m) | CoreTy::Step(m) | CoreTy::Tapes(m) => {
                self.machine_ref(&mut m.name, &mut m.args);
            }
            // The state of a step of a generic machine.
            CoreTy::Enum(n, args) if self.generic.contains(n.as_str()) => {
                let mut generic: Vec<_> = std::mem::take(args)
                    .into_iter()
                    .map(|a| match a {
                        CoreTy::Nat(e) => CoreGenericArg::Nat(e),
                        a => CoreGenericArg::Type(a),
                    })
                    .collect();
                self.machine_ref(n, &mut generic);
                args.extend(generic.into_iter().map(|a| match a {
                    CoreGenericArg::Nat(e) => CoreTy::Nat(e),
                    CoreGenericArg::Type(t) => t,
                }));
            }
            CoreTy::Struct(n, args) | CoreTy::Enum(n, args) => {
                retain_kept(&self.erasure.data, n, args);
                self.name(n);
                for a in args.iter_mut() {
                    self.ty(a);
                }
                self.close_part(n, args);
            }
            CoreTy::Pair(a, b) | CoreTy::Result(a, b) | CoreTy::Map(a, b) => {
                self.ty(a);
                self.ty(b);
            }
            CoreTy::List(x) | CoreTy::Option(x) | CoreTy::Set(x) => self.ty(x),
            CoreTy::Unit
            | CoreTy::Bool
            | CoreTy::Str
            | CoreTy::Bytes
            | CoreTy::Int(_)
            | CoreTy::Float(_) => {}
            CoreTy::Nat(e) => self.nat(e),
        }
    }

    /// Redirects `n<args>`, the representation of an open instance, to its closed form.
    fn close_part(&mut self, n: &mut String, args: &mut Vec<CoreTy>) {
        let Some(open) = self.open.filter(|open| open.contains(n)) else {
            return;
        };
        let Some(closed_args) = args
            .iter()
            .map(closed_type_expr)
            .collect::<Option<Vec<_>>>()
        else {
            return;
        };
        if let Some(closed) = open.close(n, &closed_args, &self.generic) {
            self.queue
                .push(InstantiationSpec::new(DeclNamespace::Type, n.clone(), closed_args));
            let open = std::mem::replace(n, closed.clone());
            self.closed
                .borrow_mut()
                .insert(closed, (open, std::mem::take(args)));
        }
    }

    /// Name and arguments under which `data` declares the members of the type `n<args>`.
    fn declared(&self, n: &str, args: &[CoreTy]) -> (String, Vec<CoreTy>) {
        let closed = self.closed.borrow();
        closed
            .get(n)
            .cloned()
            .unwrap_or_else(|| (n.to_owned(), args.to_vec()))
    }

    /// Type of a member declared as `t` in a `struct` or `enum` applied to `args`.
    fn member_ty(
        &self,
        t: &TypeExpr,
        params: &[CoreGenericParam],
        args: &[CoreTy],
        data: &CoreProgramData,
    ) -> CoreTy {
        let args = || params.iter().map(|p| p.name().to_owned()).zip(args);
        let nats = args().filter_map(|(p, a)| match a {
            CoreTy::Nat(e) => Some((p, e.is_lit()?)),
            _ => None,
        });
        let mut member = Rewriter {
            types: args().map(|(p, a)| (p, a.clone())).collect(),
            nats: nats.collect(),
            open: self.open,
            generic: self
                .open
                .map_or_else(BTreeSet::new, |_| self.generic.clone()),
            naming: self.naming,
            ..Rewriter::default()
        };
        let mut t = core_ty(t, data);
        parameters(&mut t, params);
        member.ty(&mut t);
        self.closed
            .borrow_mut()
            .append(&mut member.closed.into_inner());
        t
    }

    /// `e` with the values of the const parameters; `None` without a value in range.
    fn nat_value(&self, e: &ConstNatExpr) -> Option<ConstNatExpr> {
        e.subst(|v| self.nats.get(v).copied().and_then(ConstNatExpr::lit))
            .filter(|v| !v.is_closed() || v.possibly_negative().is_none())
    }

    fn nat(&self, e: &mut ConstNatExpr) {
        if !self.nats.is_empty() {
            *e = self.nat_value(e).unwrap_or_else(|| self.filler.clone());
        }
    }

    /// `true` when this instance applies `params` to const arguments `args` without a value in
    /// range.
    fn refuses(&self, params: &[CoreGenericParam], args: &[CoreGenericArg]) -> bool {
        let mut values = args.to_vec();
        for a in &mut values {
            if let CoreGenericArg::Nat(e) = a {
                match self.nat_value(e) {
                    Some(v) => *e = v,
                    None => return true,
                }
            }
        }
        out_of_range(params, &values)
    }

    /// Rewrites the reference `machine<args>`, redirecting closed arguments to the instance.
    fn machine_ref(&mut self, machine: &mut String, args: &mut Vec<CoreGenericArg>) {
        if self.machine_refuses(machine, args) {
            for a in args.iter_mut() {
                if let CoreGenericArg::Nat(e) = a {
                    e.clone_from(&self.filler);
                }
            }
        }
        self.generic_args(args);
        let spec = if args.is_empty() || !self.generic.contains(machine.as_str()) {
            None
        } else {
            closed_machine_spec(machine, args)
        };
        let Some(mut spec) = spec else {
            self.name(machine);
            return;
        };
        for a in &mut spec.args {
            *a = source_type(a, &self.generic);
        }
        *machine = instance_name(self.naming, &spec);
        args.clear();
        self.queue.push(spec);
    }

    fn machine_refuses(&self, machine: &str, args: &[CoreGenericArg]) -> bool {
        let find = |d: &'d CoreProgramData| d.machines.iter().find(|m| m.name == machine);
        !self.nats.is_empty()
            && !args.is_empty()
            && self
                .data
                .and_then(find)
                .is_some_and(|m| self.refuses(&m.generic_params, args))
    }

    fn fn_refuses(&self, f: &str, args: &[CoreGenericArg]) -> bool {
        let find = |d: &'d CoreProgramData| d.fns.iter().find(|d| d.name == f);
        !self.nats.is_empty()
            && !args.is_empty()
            && self
                .data
                .and_then(find)
                .is_some_and(|f| self.refuses(&f.generic_params, args))
    }

    fn generic_args(&mut self, args: &mut [CoreGenericArg]) {
        for arg in args {
            match arg {
                CoreGenericArg::Type(t) => self.ty(t),
                CoreGenericArg::Nat(e) => self.nat(e),
            }
        }
    }

    /// Renames the owner `n` of a constructor of type `ty`.
    fn owner_name(&self, owner: CtorOwner, n: &mut String, ty: Option<&CoreTy>) {
        if owner == CtorOwner::MachineState {
            self.name(n);
        } else if (self.generic.contains(n.as_str()) || self.open.is_some_and(|o| o.contains(n)))
            && let Some(CoreTy::Enum(instance, _)) = ty
        {
            n.clone_from(instance);
        } else {
            self.name(n);
        }
    }

    /// Rewrites the pattern `p` of a value of the rewritten type `ty`, if known.
    fn pat(&self, p: &mut Pat, ty: Option<&CoreTy>) {
        match p {
            Pat::Ctor {
                enum_name,
                owner,
                variant,
                args,
            } => {
                let members = self.variant_members(enum_name, variant, ty);
                self.owner_name(*owner, enum_name, ty);
                for (i, a) in args.iter_mut().enumerate() {
                    self.pat(a, members.get(i).map(|(_, t)| t));
                }
            }
            Pat::CtorStruct {
                enum_name,
                owner,
                variant,
                fields,
            } => {
                let members = self.variant_members(enum_name, variant, ty);
                self.owner_name(*owner, enum_name, ty);
                self.field_pats(fields, &members);
            }
            Pat::Struct { name, fields } => {
                let members = self.struct_members(ty);
                if let (Some(n), Some(CoreTy::Struct(closed, _))) = (name, ty)
                    && self.open.is_some_and(|open| open.contains(n))
                {
                    n.clone_from(closed);
                }
                self.field_pats(fields, &members);
            }
            Pat::At(_, x) => self.pat(x, ty),
            Pat::Some(x) => self.pat(
                x,
                if let Some(CoreTy::Option(t)) = ty {
                    Some(t)
                } else {
                    None
                },
            ),
            Pat::Ok(x) => self.pat(
                x,
                if let Some(CoreTy::Result(t, _)) = ty {
                    Some(t)
                } else {
                    None
                },
            ),
            Pat::Err(x) => self.pat(
                x,
                if let Some(CoreTy::Result(_, t)) = ty {
                    Some(t)
                } else {
                    None
                },
            ),
            Pat::ListSingle(x) => self.pat(x, list_elem(ty)),
            Pat::ListCons { head, tail } => {
                self.pat(head, list_elem(ty));
                self.pat(tail, ty);
            }
            Pat::Or(left, right) => {
                self.pat(left, ty);
                self.pat(right, ty);
            }
            Pat::Tuple(left, right) => {
                let (left_ty, right_ty) = match ty {
                    Some(CoreTy::Pair(l, r)) => (Some(&**l), Some(&**r)),
                    _ => (None, None),
                };
                self.pat(left, left_ty);
                self.pat(right, right_ty);
            }
            Pat::Wild
            | Pat::Int(_)
            | Pat::BigZ(_)
            | Pat::U256(_)
            | Pat::Float(..)
            | Pat::Bool(_)
            | Pat::Str(_)
            | Pat::Bind(_)
            | Pat::EqVar(_)
            | Pat::None
            | Pat::Bits(_)
            | Pat::ListEmpty => {}
        }
    }

    /// Payload types of the variant `v` of the enum `n`, matched against the type `ty`.
    fn variant_members(&self, n: &str, v: &str, ty: Option<&CoreTy>) -> Vec<(String, CoreTy)> {
        let (Some(data), Some(CoreTy::Enum(own, args))) = (self.data, ty) else {
            return Vec::new();
        };
        let (_, args) = self.declared(own, args);
        let Some(e) = data.enums.iter().find(|e| e.name == n) else {
            return Vec::new();
        };
        let member = |t| self.member_ty(t, &e.generic_params, &args, data);
        match e.variants.iter().find(|d| d.name == v).map(|d| &d.kind) {
            Some(VariantKind::Tuple(ts)) => ts.iter().map(|t| (String::new(), member(t))).collect(),
            Some(VariantKind::Struct(fs)) => {
                fs.iter().map(|f| (f.name.clone(), member(&f.ty))).collect()
            }
            Some(VariantKind::Unit) | None => Vec::new(),
        }
    }

    fn struct_members(&self, ty: Option<&CoreTy>) -> Vec<(String, CoreTy)> {
        let (Some(data), Some(CoreTy::Struct(n, args))) = (self.data, ty) else {
            return Vec::new();
        };
        let (n, args) = self.declared(n, args);
        let Some(s) = data.structs.iter().find(|s| s.name == n) else {
            return Vec::new();
        };
        let member = |t| self.member_ty(t, &s.generic_params, &args, data);
        s.fields
            .iter()
            .map(|f| (f.name.clone(), member(&f.ty)))
            .collect()
    }

    fn field_pats(&self, fields: &mut [CoreFieldPat], members: &[(String, CoreTy)]) {
        for f in fields {
            if let CoreFieldPat::Named(n, p) = f {
                self.pat(p, members.iter().find(|(m, _)| m == n).map(|(_, t)| t));
            }
        }
    }

    /// The rewritten type of `e`, whose own node is rewritten after its parent.
    fn pat_ty(&mut self, e: &Expr) -> Option<CoreTy> {
        if self.generic.is_empty() {
            return None;
        }
        let mut t = e.ty().clone();
        self.ty(&mut t);
        Some(t)
    }

    /// Redirects a closed call of a specialized function to its instance.
    fn call(
        &mut self,
        target: &mut CalleeTarget,
        callee: &mut String,
        args: &mut Vec<CoreGenericArg>,
    ) {
        let CalleeTarget::Fn(f) = target else { return };
        if !self.fns.contains_key(f.as_str()) {
            return;
        }
        let Some(InstantiationSpec {
            name, args: closed, ..
        }) = closed_machine_spec(f, args)
        else {
            return;
        };
        let spec = InstantiationSpec::function(name, closed);
        *f = instance_name(self.naming, &spec);
        callee.clone_from(f);
        args.clear();
        self.queue.push(spec);
    }

    /// `true` when `e` instantiates a template with a const argument that has no value in range.
    fn out_of_range_ref(&self, e: &Expr) -> bool {
        match e {
            Expr::MachineInit {
                machine,
                generic_args,
                ..
            }
            | Expr::MachineRun {
                machine,
                generic_args,
                ..
            } => self.machine_refuses(machine, generic_args),
            Expr::Call {
                target: CalleeTarget::Fn(f),
                generic_args,
                ..
            } => self.fn_refuses(f, generic_args),
            _ => false,
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one case per expression that names a declaration"
    )]
    fn expr(&mut self, e: &mut Expr) {
        self.ty(ty_mut(e));
        if let Expr::ConstParam { name, ty } = e {
            if let Some(n) = self.nats.get(name.as_str()) {
                *e = Expr::Int(i128::from(*n), ty.clone());
            }
            return;
        }
        let refused = self.out_of_range_ref(e);
        match e {
            Expr::MachineInit {
                machine,
                generic_args,
                ..
            }
            | Expr::MachineRun {
                machine,
                generic_args,
                ..
            } => self.machine_ref(machine, generic_args),
            Expr::Call { .. } if refused => {}
            Expr::Call {
                target,
                callee,
                generic_args,
                ..
            } => {
                if let CalleeTarget::Fn(f) = target {
                    retain_kept(&self.erasure.fns, f, generic_args);
                }
                self.generic_args(generic_args);
                self.call(target, callee, generic_args);
            }
            Expr::QualCall {
                ns,
                owner,
                target,
                result_ty,
                ..
            } => {
                if let Some(o) = owner {
                    self.owner_name(*o, ns, Some(result_ty));
                }
                if let QualTarget::Ctor {
                    enum_name, owner, ..
                } = target
                {
                    self.owner_name(*owner, enum_name, Some(result_ty));
                }
            }
            Expr::CtorStruct {
                enum_name,
                owner,
                result_ty,
                ..
            } => self.owner_name(*owner, enum_name, Some(result_ty)),
            Expr::StructLit {
                name, result_ty, ..
            } => {
                if self.open.is_some_and(|open| open.contains(name))
                    && let CoreTy::Struct(closed, _) = result_ty
                {
                    name.clone_from(closed);
                }
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                let t = self.pat_ty(scrutinee);
                for (p, _) in arms {
                    self.pat(p, t.as_ref());
                }
            }
            Expr::TemporalMatch { clauses, .. } => {
                for c in clauses {
                    if let QueryClause::Let(p, x) = c {
                        let t = self.pat_ty(x);
                        self.pat(p, t.as_ref());
                    }
                }
            }
            Expr::Let { pat, ty, value, .. } => {
                let t = self.pat_ty(value);
                self.pat(pat, t.as_ref());
                if let Some(t) = ty {
                    let names = InstanceNames {
                        generic: &self.generic,
                        naming: self.naming,
                        open: self.open,
                    };
                    redirect(t, &self.scope, names, &mut self.queue);
                    erase_type(t, &self.erasure.data);
                }
            }
            Expr::IsPat { expr, pat, .. } => {
                let t = self.pat_ty(expr);
                self.pat(pat, t.as_ref());
            }
            _ => {}
        }
        super::core_ir::for_each_child_mut(e, &mut |c| self.expr(c));
        if refused {
            refuse(e);
        }
        lower_literal_coerce(e);
    }

    fn machine(&mut self, m: &mut CoreMachine) {
        for r in &mut m.rules {
            if let Some(st) = &mut r.state_trans {
                self.expr(&mut st.to);
            }
            for d in &mut r.diffs {
                let tape = m.tapes.iter().find(|t| t.name == d.tape);
                let ty = self.data.zip(tape).map(|(data, t)| core_ty(&t.ty, data));
                self.pat(&mut d.pat, ty.as_ref());
                if let Some(a) = &mut d.after {
                    self.expr(a);
                }
            }
            for wc in &mut r.where_clauses {
                match wc {
                    WhereClause::Requires(x) | WhereClause::Emit(x) => self.expr(x),
                    WhereClause::Let(p, x) => {
                        let t = self.pat_ty(x);
                        self.pat(p, t.as_ref());
                        self.expr(x);
                    }
                }
            }
            if let Some(x) = &mut r.ret_expr {
                self.expr(x);
            }
        }
    }

    /// The instances that the rewritten calls name.
    fn finish(self) -> Vec<InstantiationSpec> {
        self.queue
    }
}

/// Makes `e`, a call or a machine expression whose const argument has no value in range, refuse
/// after it evaluates its arguments.
///
/// The result has the coverage sites of `e`.
fn refuse(e: &mut Expr) {
    let then = |value: Expr, body: Expr| Expr::Let {
        pat: Pat::Wild,
        ty: None,
        result_ty: body.ty().clone(),
        value: Box::new(value),
        body: Box::new(body),
    };
    match e {
        Expr::Call {
            args, result_ty, ..
        } => {
            let refusal = const_nat_refusal(result_ty.clone());
            *e = std::mem::take(args)
                .into_iter()
                .rev()
                .fold(refusal, |rest, a| then(a, rest));
        }
        Expr::MachineInit { fields, .. } | Expr::MachineRun { fields, .. } => {
            if let Some((_, last)) = fields.last_mut() {
                let refusal = const_nat_refusal(last.ty().clone());
                let value = std::mem::replace(last, Expr::Unit(CoreTy::Unit));
                *last = then(value, refusal);
            } else {
                let run = std::mem::replace(e, Expr::Unit(CoreTy::Unit));
                *e = then(const_nat_refusal(CoreTy::Unit), run);
            }
        }
        _ => {}
    }
}

/// Replacing `ConstParam` with `Expr::Int` inside `Expr::Coerce` produces a literal width cast,
/// which Core represents as `QualCall(IntCast)` rather than `Coerce`.
fn lower_literal_coerce(e: &mut Expr) {
    if let Expr::Coerce {
        src,
        ns,
        op,
        value,
        result_ty,
    } = e
        && matches!(value.as_ref(), Expr::Int(..) | Expr::BigInt(..))
        && let CoreTy::Int(dst) = *result_ty
    {
        let builtin = super::core_ir::BuiltinOp::IntCast(*src, dst);
        let arg = std::mem::replace(&mut **value, Expr::Unit(CoreTy::Unit));
        *e = Expr::QualCall {
            ns: std::mem::take(ns),
            owner: None,
            op: std::mem::take(op),
            builtin: Some(builtin),
            target: super::core_ir::QualTarget::Builtin(builtin),
            args: Some(vec![arg]),
            result_ty: result_ty.clone(),
        };
    }
}

fn list_elem(ty: Option<&CoreTy>) -> Option<&CoreTy> {
    if let Some(CoreTy::List(t)) = ty {
        Some(t)
    } else {
        None
    }
}

/// Mutable access to the checked result type of `e` (mirrors [`Expr::ty`]).
fn ty_mut(e: &mut Expr) -> &mut CoreTy {
    match e {
        Expr::Unconstrained(result_ty)
        | Expr::Unit(.., result_ty)
        | Expr::Int(.., result_ty)
        | Expr::BigInt(.., result_ty)
        | Expr::Float(.., result_ty)
        | Expr::Bool(.., result_ty)
        | Expr::Str(.., result_ty)
        | Expr::Var(.., result_ty)
        | Expr::Const(.., result_ty)
        | Expr::ConstParam { ty: result_ty, .. }
        | Expr::Coerce { result_ty, .. }
        | Expr::Tuple(.., result_ty)
        | Expr::Quantifier { result_ty, .. }
        | Expr::Some(.., result_ty)
        | Expr::None(.., result_ty)
        | Expr::Ok(.., result_ty)
        | Expr::Err(.., result_ty)
        | Expr::MachineInit { result_ty, .. }
        | Expr::MachineRun { result_ty, .. }
        | Expr::ListFold { result_ty, .. }
        | Expr::QualCall { result_ty, .. }
        | Expr::CtorStruct { result_ty, .. }
        | Expr::StructLit { result_ty, .. }
        | Expr::List(.., result_ty)
        | Expr::ListCons { result_ty, .. }
        | Expr::Call { result_ty, .. }
        | Expr::MethodCall { result_ty, .. }
        | Expr::Field { result_ty, .. }
        | Expr::Try(.., result_ty)
        | Expr::Assert { result_ty, .. }
        | Expr::Let { result_ty, .. }
        | Expr::If { result_ty, .. }
        | Expr::Match { result_ty, .. }
        | Expr::TemporalMatch { result_ty, .. }
        | Expr::Unary { result_ty, .. }
        | Expr::Binary { result_ty, .. }
        | Expr::IsPat { result_ty, .. } => result_ty,
    }
}

/// Every surface type declared by a machine (abi header, emits, tapes, states, rule signatures).
fn machine_types_mut(m: &mut CoreMachine) -> Vec<&mut TypeExpr> {
    let mut out: Vec<&mut TypeExpr> = Vec::new();
    out.extend(m.ifaces.iter_mut());
    out.extend(m.emits.iter_mut());
    out.extend(m.tapes.iter_mut().map(|t| &mut t.ty));
    for v in &mut m.states {
        match &mut v.kind {
            VariantKind::Unit => {}
            VariantKind::Tuple(ts) => out.extend(ts.iter_mut()),
            VariantKind::Struct(fs) => out.extend(fs.iter_mut().map(|f| &mut f.ty)),
        }
    }
    for r in &mut m.rules {
        out.extend(r.input.iter_mut().map(|(_, t)| t));
        out.extend(r.extra_inputs.iter_mut().map(|(_, t)| t));
        out.extend(r.ret_ty.iter_mut());
    }
    out
}

/// Every expression of the rules of `m`.
fn machine_exprs_mut(m: &mut CoreMachine) -> Vec<&mut Expr> {
    let mut out: Vec<&mut Expr> = Vec::new();
    for r in &mut m.rules {
        out.extend(r.state_trans.iter_mut().map(|st| &mut st.to));
        out.extend(r.diffs.iter_mut().filter_map(|d| d.after.as_mut()));
        out.extend(r.where_clauses.iter_mut().map(|wc| match wc {
            WhereClause::Requires(x) | WhereClause::Emit(x) | WhereClause::Let(_, x) => x,
        }));
        out.extend(r.ret_expr.iter_mut());
    }
    out
}

/// Every expression of `f`.
fn fn_exprs_mut(f: &mut FnDecl) -> impl Iterator<Item = &mut Expr> {
    f.requires
        .iter_mut()
        .chain(f.decreases.iter_mut())
        .chain([&mut f.body])
}

/// Applies `f` to every `let` annotation in `e`.
fn visit_let_types(e: &mut Expr, f: &mut dyn FnMut(&mut TypeExpr)) {
    if let Expr::Let { ty: Some(t), .. } = e {
        f(t);
    }
    super::core_ir::for_each_child_mut(e, &mut |c| visit_let_types(c, f));
}

/// Substitutes the generic parameters in every `let` annotation of `exprs` and redirects it.
fn instantiate_let_types<'e>(
    exprs: impl IntoIterator<Item = &'e mut Expr>,
    subst: &Subst,
    templates: &Templates,
    queue: &mut Vec<InstantiationSpec>,
) {
    for e in exprs {
        visit_let_types(e, &mut |t| {
            subst.ty_or(t, &templates.filler);
            templates.redirect(t, &[], queue);
        });
    }
}

/// Rewrites closed references `G<args>` to generic machines into their instance names, queueing
/// every reference not yet instantiated.
fn redirect(
    t: &mut TypeExpr,
    params: &[String],
    names: InstanceNames<'_>,
    queue: &mut Vec<InstantiationSpec>,
) {
    match t {
        TypeExpr::Named(n, args) => {
            for a in args.iter_mut() {
                redirect(a, params, names, queue);
            }
            if args.is_empty() || !args.iter().all(|a| is_closed(a, params)) {
                return;
            }
            if names.generic.contains(n.as_str()) {
                let args = std::mem::take(args);
                let states = AdmittedStates::of_args(&args);
                let args = args.iter().map(|a| source_type(a, names.generic)).collect();
                let spec = InstantiationSpec::machine(n.clone(), args);
                *n = instance_name(names.naming, &spec);
                queue.push(spec);
                if !states.in_args().is_empty() {
                    let machine = std::mem::replace(t, TypeExpr::Unit);
                    *t = TypeExpr::MachineStates(Box::new(machine), states);
                }
            } else if let Some(closed) = names.open.and_then(|o| o.close(n, args, names.generic)) {
                queue.push(InstantiationSpec::new(
                    DeclNamespace::Type,
                    std::mem::replace(n, closed),
                    std::mem::take(args),
                ));
            }
        }
        TypeExpr::Option(x)
        | TypeExpr::List(x)
        | TypeExpr::Set(x)
        | TypeExpr::Pool(x)
        | TypeExpr::Trace(x) => redirect(x, params, names, queue),
        TypeExpr::MachineStates(x, _) => {
            redirect(x, params, names, queue);
            t.join_state_sets();
        }
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            redirect(a, params, names, queue);
            redirect(b, params, names, queue);
        }
        TypeExpr::ConstNat(_)
        | TypeExpr::Unit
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
        | TypeExpr::Bytes => {}
    }
}

/// The laws over the steps or runs of `template`, whose copies may name further instances.
fn laws_over(data: &CoreProgramData, template: &str) -> impl Iterator<Item = CoreLaw> {
    data.laws
        .iter()
        .chain(data.law_groups.iter().flat_map(|g| &g.laws))
        .chain(data.hooks.iter().chain(&data.abis).flat_map(|i| &i.laws))
        .filter(move |l| {
            matches!(&l.body, LawBody::Steps { machine, .. } | LawBody::Runs { machine, .. }
                if machine == template)
        })
        .cloned()
}

fn instantiate_machine(
    template: &CoreMachine,
    spec: &InstantiationSpec,
    data: &CoreProgramData,
    templates: &Templates,
    queue: &mut Vec<InstantiationSpec>,
) -> Result<CoreMachine, LangError> {
    let args: Vec<_> = spec.args.iter().map(|a| repr_type(a, data)).collect();
    let subst = Subst::new(&template.name, &template.generic_params, &args)?;
    let law_subst = subst.clone();
    let naming = templates.naming.as_ref();
    let name = instance_name(naming, spec);
    let declared = MachineTemplate {
        name: template.name.clone(),
        params: CoreGenericParam::names(&template.generic_params),
        args: spec.args.iter().map(|a| declared_type(a, &templates.machines)).collect(),
        ifaces: template.ifaces.clone(),
        tapes: template.tapes.iter().map(|t| t.ty.clone()).collect(),
        states: template.states.clone(),
        emits: template.emits.clone(),
        rules: template.rules.iter().map(RuleSignature::of).collect(),
    };
    let mut m = template.clone();
    for t in machine_types_mut(&mut m) {
        subst.ty(t)?;
        templates.redirect(t, &[], queue);
    }
    instantiate_let_types(machine_exprs_mut(&mut m), &subst, templates, queue);
    let mut rewriter = Rewriter {
        rename: Some((template.name.as_str(), name.as_str())),
        parts: spec.mangled_name(),
        filler: templates.filler.clone(),
        naming,
        types: subst.core_types(data),
        nats: subst.nats,
        generic: templates.machines.clone(),
        fns: templates.fns.clone(),
        open: Some(&templates.open),
        data: Some(data),
        ..Rewriter::default()
    };
    rewriter.machine(&mut m);
    for mut law in laws_over(data, &template.name) {
        instantiate_let_types([law_expr_mut(&mut law)], &law_subst, templates, queue);
        rewriter.expr(law_expr_mut(&mut law));
    }
    queue.extend(rewriter.finish());
    m.name = name;
    m.template = Some(Box::new(declared));
    m.generic_params.clear();
    Ok(m)
}

fn instantiate_fn(
    template: &FnDecl,
    spec: &InstantiationSpec,
    data: &CoreProgramData,
    templates: &Templates,
    queue: &mut Vec<InstantiationSpec>,
) -> Result<FnDecl, LangError> {
    let subst = Subst::new(&template.name, &template.generic_params, &spec.args)?;
    let naming = templates.naming.as_ref();
    let mut f = template.clone();
    for t in f
        .params
        .iter_mut()
        .map(|p| &mut p.ty)
        .chain([&mut f.ret_ty])
    {
        subst.ty_or(t, &templates.filler);
        templates.redirect(t, &[], queue);
    }
    instantiate_let_types(fn_exprs_mut(&mut f), &subst, templates, queue);
    let mut rewriter = Rewriter {
        filler: templates.filler.clone(),
        naming,
        types: subst.core_types(data),
        nats: subst.nats,
        generic: templates.machines.clone(),
        fns: templates.fns.clone(),
        open: Some(&templates.open),
        data: Some(data),
        ..Rewriter::default()
    };
    fn_exprs_mut(&mut f).for_each(|e| rewriter.expr(e));
    queue.extend(rewriter.finish());
    if !template
        .generic_params
        .iter()
        .any(CoreGenericParam::is_const_nat)
    {
        f.decreases_owner = Some(template.name.clone());
    }
    f.name = instance_name(naming, spec);
    f.generic_params.clear();
    Ok(f)
}

impl CoreProgram {
    /// Monomorphizes the requested generic machines and functions into concrete declarations and
    /// reseals the result for the Native and Z3 backends.
    ///
    /// Each spec `name<args>` adds the instance [`InstantiationSpec::mangled_name`]; machine
    /// instances transitively instantiate every closed generic machine their own types name.
    /// Closed references `G<args>` anywhere in the program are redirected to their instances and
    /// every instantiated generic machine template is removed. A law over the steps or runs of a
    /// template is copied per instance, and const-`Nat` indices are erased.
    /// Generic `fn` templates are kept, as Native and Z3 already handle type-parametric functions.
    ///
    /// # Errors
    ///
    /// Returns [`LangError::Backend`] for a malformed request: an unknown or non-generic template,
    /// an argument count or kind mismatch, or an open const argument. In source, the checker
    /// refuses the count and kind mismatches with `type-mismatch`.
    ///
    /// Returns a refusal for a const argument without a value in range (`const-nat-out-of-range`,
    /// which the checker also refuses), for more than [`MAX_INSTANCES`] instances
    /// (`instantiation-limit`), an instance name that is already declared
    /// (`instantiate-name-collision`), a declaration outside the templates that names an instance
    /// with open arguments (`instantiate-open-argument`), or any Core-IR invariant violated by the
    /// result.
    pub fn instantiate(&self, insts: &[InstantiationSpec]) -> Result<Self, LangError> {
        self.instantiate_with(insts, None)
    }

    /// `true` when some law over the steps or runs of a generic machine may hold for one instance
    /// and fail for another: the law or the machine depends on a generic parameter.
    #[must_use]
    pub fn has_open_laws(&self) -> bool {
        let dependence = Dependence::of(self);
        self.laws
            .iter()
            .chain(self.law_groups.iter().flat_map(|g| &g.laws))
            .chain(self.hooks.iter().chain(&self.abis).flat_map(|i| &i.laws))
            .any(|l| dependence.law(l))
    }

    /// [`CoreProgram::instantiate`] for a prover: every law that [`CoreProgram::has_open_laws`]
    /// counts stays quantified over its generic machine, so its verdict covers every instance.
    ///
    /// Every generic machine is kept beside its instances, an instance whose name is taken by a
    /// declaration other than a machine receives a free name, and open references are allowed.
    ///
    /// # Errors
    ///
    /// Returns the errors of [`CoreProgram::instantiate`] except those for open references.
    pub fn instantiate_open(&self, insts: &[InstantiationSpec]) -> Result<Self, LangError> {
        self.instantiate_with(insts, Some(&Dependence::of(self)))
    }

    fn instantiate_with(
        &self,
        insts: &[InstantiationSpec],
        open: Option<&Dependence>,
    ) -> Result<Self, LangError> {
        let data: &CoreProgramData = self;
        let generic: BTreeSet<String> = data
            .machines
            .iter()
            .filter(|m| !m.generic_params.is_empty())
            .map(|m| m.name.clone())
            .collect();
        let parts = OpenParts::of(data);
        let templates = Templates {
            machines: generic.clone(),
            fns: executable::fns_over_open_parts(data, &parts),
            open: parts,
            naming: open.map(|_| Naming::of(data)),
            filler: filler(data),
        };
        let naming = templates.naming.as_ref();
        let mut draft = data.clone();
        let mut queue: Vec<InstantiationSpec> = Vec::new();
        let mut fn_instances = Vec::new();
        let insts: Vec<_> = (insts.iter().cloned())
            .map(|spec| InstantiationSpec::new(spec.ns, spec.name, spec.args))
            .collect();
        for spec in &insts {
            match spec.ns {
                DeclNamespace::Machine if generic.contains(&spec.name) => queue.push(spec.clone()),
                DeclNamespace::Value => {
                    let template = data
                        .fns
                        .iter()
                        .find(|f| f.name == spec.name && !f.generic_params.is_empty())
                        .ok_or_else(|| unknown(spec))?;
                    fn_instances.push((
                        spec,
                        instantiate_fn(template, spec, data, &templates, &mut queue)?,
                    ));
                }
                _ => return Err(unknown(spec)),
            }
        }
        for (t, params) in declared_types_mut(&mut draft) {
            templates.redirect(t, &CoreGenericParam::names(params), &mut queue);
        }
        let mut calls = Rewriter {
            generic: generic.clone(),
            naming,
            fns: templates.fns.clone(),
            open: Some(&templates.open),
            data: Some(data),
            ..Rewriter::default()
        };
        rewrite_exprs(&mut draft, &BTreeSet::new(), &mut calls);
        queue.extend(calls.finish());
        let (done, parts, part_fns) =
            instantiate_machines(data, &templates, queue, fn_instances.len())?;
        parts.add_to(&mut draft);
        let machine_names: BTreeMap<_, _> = (done.iter())
            .map(|(name, (spec, _))| (spec.mangled_name(), name.clone()))
            .collect();
        let mut instances = Instances::new();
        for (mangled, (spec, _)) in &done {
            instances
                .entry(spec.name.clone())
                .or_default()
                .push((mangled.clone(), spec.clone()));
            inherit_ownership(&mut draft, DeclNamespace::Machine, &spec.name, mangled);
        }
        if open.is_none() {
            draft.machines.retain(|m| !instances.contains_key(&m.name));
        }
        draft.machines.extend(done.into_values().map(|(_, m)| m));
        specialize_all_laws(&mut draft, &instances, data, &templates, open)?;
        let fn_instances = fn_instances.into_iter().chain(part_fns.iter().map(|(s, f)| (s, f.clone())));
        add_fn_instances(&mut draft, fn_instances, data, &templates)?;
        name_origin_machines(&mut draft.origins, &machine_names);
        if open.is_none() {
            refuse_open_references(&mut draft, &instances)?;
        }
        erase_indices(&mut draft);
        Self::seal(draft)
    }
}

/// Replaces each [`InstantiationSpec::mangled_name`] of a machine in `origins` by the name that the
/// instance has in the program, `names[mangled]`.
fn name_origin_machines(origins: &mut CoreOrigins, names: &BTreeMap<String, String>) {
    let rename = |machine: &mut String| {
        if let Some(name) = names.get(machine) {
            machine.clone_from(name);
        }
    };
    for origin in origins.structs.values_mut() {
        match origin {
            StructOrigin::MachineInst(inst) => rename(&mut inst.machine),
            StructOrigin::MachinePool { machine } => rename(machine),
        }
    }
    for EnumOrigin::MachineState { machine } in origins.enums.values_mut() {
        rename(machine);
    }
    for f in origins.fns.values_mut() {
        rename(&mut f.machine);
        if let MachineFnRole::HandledRule { handlers, .. } = &mut f.role {
            for (_, handler) in handlers {
                rename(handler);
            }
        }
    }
}

/// Declares each instance of a `fn` that `draft` does not have yet.
fn add_fn_instances<'s>(
    draft: &mut CoreProgramData,
    fn_instances: impl Iterator<Item = (&'s InstantiationSpec, FnDecl)>,
    data: &CoreProgramData,
    templates: &Templates,
) -> Result<(), LangError> {
    for (spec, f) in fn_instances {
        if draft.fns.contains(&f) {
            continue;
        }
        if declares(draft, &f.name) {
            return Err(collision(&f.name));
        }
        inherit_ownership(draft, DeclNamespace::Value, &spec.name, &f.name);
        if let Some(origin) = templates.fn_origin(spec, data) {
            draft.origins.fns.insert(f.name.clone(), origin);
        }
        draft.fns.push(f);
    }
    Ok(())
}

/// Machine instances by name, and the representations and functions that they name.
type MachineInstances = (
    BTreeMap<String, (InstantiationSpec, CoreMachine)>,
    ClosedParts,
    Vec<(InstantiationSpec, FnDecl)>,
);

/// Instantiates every machine in `queue` and every declaration that the instances name.
fn instantiate_machines(
    data: &CoreProgramData,
    templates: &Templates,
    mut queue: Vec<InstantiationSpec>,
    fn_instances: usize,
) -> Result<MachineInstances, LangError> {
    let mut done: BTreeMap<String, (InstantiationSpec, CoreMachine)> = BTreeMap::new();
    let mut parts = ClosedParts::default();
    let mut fns: Vec<(InstantiationSpec, FnDecl)> = Vec::new();
    if fn_instances > MAX_INSTANCES {
        return Err(over_limit("the requested functions"));
    }
    while let Some(spec) = queue.pop() {
        if spec.ns == DeclNamespace::Type {
            parts.declare(&spec, data, templates, &mut queue)?;
            continue;
        }
        if spec.ns == DeclNamespace::Value {
            if fns.iter().any(|(done, _)| *done == spec) {
                continue;
            }
            if done.len() + fns.len() + fn_instances >= MAX_INSTANCES {
                return Err(over_limit(&format!("`{}`", spec.name)));
            }
            let template = data.fns.iter().find(|f| f.name == spec.name);
            let template = template.ok_or_else(|| unknown(&spec))?;
            let f = instantiate_fn(template, &spec, data, templates, &mut queue)?;
            fns.push((spec, f));
            continue;
        }
        let mangled = instance_name(templates.naming.as_ref(), &spec);
        if let Some((first, _)) = done.get(&mangled) {
            if *first != spec {
                return Err(collision(&mangled));
            }
            continue;
        }
        if done.len() + fn_instances >= MAX_INSTANCES {
            return Err(over_limit(&format!("`{mangled}`")));
        }
        let template = data
            .machines
            .iter()
            .find(|m| m.name == spec.name)
            .ok_or_else(|| unknown(&spec))?;
        let inst = instantiate_machine(template, &spec, data, templates, &mut queue)?;
        if declares(data, &mangled) {
            return Err(collision(&mangled));
        }
        done.insert(mangled, (spec, inst));
    }
    Ok((done, parts, fns))
}

fn over_limit(at: &str) -> LangError {
    LangError::refusal(
        "instantiation-limit",
        Span::default(),
        format!("monomorphization exceeded {MAX_INSTANCES} instances at {at}"),
    )
}

/// Refuses a declaration that still names a template of `instances`.
fn refuse_open_references(
    draft: &mut CoreProgramData,
    instances: &Instances,
) -> Result<(), LangError> {
    let mut open = None;
    for (t, _) in declared_types_mut(draft) {
        visit_named(t, &mut |n, args| {
            if instances.contains_key(n) {
                open.get_or_insert_with(|| format!("`{n}` with open arguments {args:?}"));
            }
        });
    }
    draft.for_each_expr(|e| {
        visit_exprs(e, &mut |e| {
            if let Expr::MachineInit {
                machine,
                generic_args,
                ..
            }
            | Expr::MachineRun {
                machine,
                generic_args,
                ..
            } = e
                && instances.contains_key(machine)
            {
                open.get_or_insert_with(|| {
                    format!("`{machine}` with open arguments {generic_args:?}")
                });
            }
        });
    });
    open.map_or(Ok(()), |named| {
        Err(LangError::refusal(
            "instantiate-open-argument",
            Span::default(),
            format!("a declaration outside the templates names {named}"),
        ))
    })
}

fn law_types_mut(laws: &mut [CoreLaw]) -> impl Iterator<Item = &mut TypeExpr> {
    laws.iter_mut().flat_map(|l| match &mut l.body {
        LawBody::ForallVal { params, .. } => params.iter_mut().map(|p| &mut p.ty).collect(),
        LawBody::Expr(_) | LawBody::Steps { .. } | LawBody::Runs { .. } => Vec::new(),
    })
}

/// Every surface type written by a declaration that is not itself a generic machine or
/// refinement template, with the type parameters in scope.
fn declared_types_mut(draft: &mut CoreProgramData) -> Vec<(&mut TypeExpr, &[CoreGenericParam])> {
    const NONE: &[CoreGenericParam] = &[];
    let mut out: Vec<(&mut TypeExpr, &[CoreGenericParam])> = Vec::new();
    let mut closed: Vec<&mut TypeExpr> = Vec::new();
    for r in &mut draft.refinements {
        if r.generic_params.is_empty() {
            closed.extend([&mut r.impl_ty, &mut r.spec_ty]);
        }
    }
    for r in &mut draft.relations {
        closed.extend(r.params.iter_mut().map(|p| &mut p.ty));
    }
    for f in &mut draft.fns {
        let scope = f.generic_params.as_slice();
        out.extend(f.params.iter_mut().map(|p| (&mut p.ty, scope)));
        out.push((&mut f.ret_ty, scope));
    }
    for m in &mut draft.machines {
        if m.generic_params.is_empty() {
            closed.extend(machine_types_mut(m));
        }
    }
    for s in &mut draft.structs {
        let scope = s.generic_params.as_slice();
        out.extend(s.fields.iter_mut().map(|f| (&mut f.ty, scope)));
    }
    for e in &mut draft.enums {
        let scope = e.generic_params.as_slice();
        for v in &mut e.variants {
            match &mut v.kind {
                VariantKind::Unit => {}
                VariantKind::Tuple(ts) => out.extend(ts.iter_mut().map(|t| (t, scope))),
                VariantKind::Struct(fs) => {
                    out.extend(fs.iter_mut().map(|f| (&mut f.ty, scope)));
                }
            }
        }
    }
    closed.extend(draft.consts.iter_mut().map(|c| &mut c.ty));
    for i in draft.hooks.iter_mut().chain(&mut draft.abis) {
        // An `abi` with parameters is a template that its implementing machines apply.
        if !i.generic_params.is_empty() {
            continue;
        }
        for f in &mut i.fns {
            closed.extend(f.params.iter_mut().map(|p| &mut p.ty));
            closed.push(&mut f.ret_ty);
        }
        for r in &mut i.rules {
            closed.extend(r.params.iter_mut().map(|p| &mut p.ty));
            closed.extend(r.ret_ty.iter_mut());
        }
        closed.extend(law_types_mut(&mut i.laws));
    }
    closed.extend(law_types_mut(&mut draft.laws));
    for g in &mut draft.law_groups {
        closed.extend(law_types_mut(&mut g.laws));
    }
    for q in &mut draft.queries {
        closed.extend(q.params.iter_mut().map(|p| &mut p.ty));
        closed.push(&mut q.ret_ty);
    }
    for m in &mut draft.mappings {
        closed.extend([&mut m.src_ty, &mut m.dst_ty]);
    }
    for nt in draft.grammars.iter_mut().flat_map(|g| &mut g.nonterms) {
        closed.extend(nt.params.iter_mut().map(|p| &mut p.ty));
    }
    closed.extend(draft.tape_groups.values_mut().flatten().map(|t| &mut t.ty));
    out.extend(closed.into_iter().map(|t| (t, NONE)));
    out
}

fn law_expr_mut(l: &mut CoreLaw) -> &mut Expr {
    match &mut l.body {
        LawBody::Expr(body)
        | LawBody::ForallVal { body, .. }
        | LawBody::Steps { body, .. }
        | LawBody::Runs { body, .. } => body,
    }
}

/// Visits every root expression outside a machine, with the type parameters in its scope, except
/// the laws over the steps or runs of a machine in `skip`.
fn for_each_expr_mut(
    draft: &mut CoreProgramData,
    skip: &BTreeSet<String>,
    f: &mut dyn FnMut(&[CoreGenericParam], &mut Expr),
) {
    let templates: BTreeMap<String, Vec<CoreGenericParam>> = draft
        .machines
        .iter()
        .filter(|m| !m.generic_params.is_empty())
        .map(|m| (m.name.clone(), m.generic_params.clone()))
        .collect();
    let law = |l: &mut CoreLaw, f: &mut dyn FnMut(&[CoreGenericParam], &mut Expr)| {
        let params = match &l.body {
            LawBody::Steps { machine, .. } | LawBody::Runs { machine, .. }
                if skip.contains(machine) =>
            {
                return;
            }
            LawBody::Steps { machine, .. } | LawBody::Runs { machine, .. } => {
                templates.get(machine).map_or(&[][..], Vec::as_slice)
            }
            LawBody::Expr(_) | LawBody::ForallVal { .. } => &[],
        };
        f(params, law_expr_mut(l));
    };
    draft.consts.iter_mut().for_each(|c| f(&[], &mut c.value));
    for i in draft.hooks.iter_mut().chain(&mut draft.abis) {
        i.laws.iter_mut().for_each(|l| law(l, f));
    }
    for d in &mut draft.fns {
        let params = d.generic_params.clone();
        fn_exprs_mut(d).for_each(|e| f(&params, e));
    }
    for r in draft
        .grammars
        .iter_mut()
        .flat_map(|g| &mut g.nonterms)
        .flat_map(|nt| &mut nt.rules)
    {
        r.guard.iter_mut().for_each(|e| f(&[], e));
        for item in &mut r.items {
            match item {
                GrammarItem::ByteRead {
                    len_expr: Some(e), ..
                } => f(&[], e),
                GrammarItem::TypedNonTerm { args, .. } => {
                    for e in args.iter_mut() {
                        f(&[], e);
                    }
                }
                _ => {}
            }
        }
    }
    for l in draft
        .laws
        .iter_mut()
        .chain(draft.law_groups.iter_mut().flat_map(|g| &mut g.laws))
    {
        law(l, f);
    }
    for r in &mut draft.refinements {
        r.map_expr.iter_mut().for_each(|e| f(&[], e));
    }
    draft.queries.iter_mut().for_each(|q| f(&[], &mut q.body));
    for t in &mut draft.tests {
        for h in &mut t.hook_binds {
            h.args.iter_mut().for_each(|e| f(&[], e));
            f(&[], &mut h.result);
        }
        f(&[], &mut t.body);
    }
}

/// Applies `rw` to every expression of `draft` that [`for_each_expr_mut`] visits, and to every
/// machine.
fn rewrite_exprs(draft: &mut CoreProgramData, skip: &BTreeSet<String>, rw: &mut Rewriter<'_>) {
    for_each_expr_mut(draft, skip, &mut |params, e| {
        rw.scope = CoreGenericParam::names(params);
        rw.expr(e);
    });
    for m in &mut draft.machines {
        rw.scope = CoreGenericParam::names(&m.generic_params);
        rw.machine(m);
    }
}

/// Instance name and arguments of every instantiated template.
type Instances = BTreeMap<String, Vec<(String, InstantiationSpec)>>;

/// Instance name to law copy, for every law with more than one copy.
type LawCopies = BTreeMap<String, BTreeMap<String, String>>;

/// Specializes every law quantified over the steps or runs of an instantiated template.
///
/// A template with one instance keeps the law's name; otherwise each instance receives the copy
/// `{law}{suffix}`, where `suffix` is what the instance name appends to the template name,
/// followed by a free suffix when another declaration has that name.
/// A law that `open` lists by name keeps its template.
/// Returns the copies of every renamed law.
fn specialize_laws(
    laws: &mut Vec<CoreLaw>,
    instances: &Instances,
    data: &CoreProgramData,
    templates: &Templates,
    open: Option<&Dependence>,
) -> Result<LawCopies, LangError> {
    let mut copies = LawCopies::new();
    let mut names_of_copies = BTreeSet::new();
    let own_naming;
    let naming = if let Some(naming) = &templates.naming {
        naming
    } else {
        own_naming = Naming::of(data);
        &own_naming
    };
    for law in std::mem::take(laws) {
        if open.is_some_and(|open| open.law(&law)) {
            laws.push(law);
            continue;
        }
        let template = match &law.body {
            LawBody::Steps { machine, .. } | LawBody::Runs { machine, .. } => machine.clone(),
            LawBody::Expr(_) | LawBody::ForallVal { .. } => String::new(),
        };
        let (Some(names), Some(decl)) = (
            instances.get(&template),
            data.machines.iter().find(|m| m.name == template),
        ) else {
            laws.push(law);
            continue;
        };
        for (name, spec) in names {
            let mut copy = law.clone();
            if let LawBody::Steps { machine, .. } | LawBody::Runs { machine, .. } = &mut copy.body {
                machine.clone_from(name);
            }
            let args: Vec<_> = spec.args.iter().map(|a| repr_type(a, data)).collect();
            let subst = Subst::new(&template, &decl.generic_params, &args)?;
            instantiate_let_types(
                [law_expr_mut(&mut copy)],
                &subst,
                templates,
                &mut Vec::new(),
            );
            let mut rewriter = Rewriter {
                rename: Some((&template, name)),
                parts: spec.mangled_name(),
                filler: templates.filler.clone(),
                naming: templates.naming.as_ref(),
                types: subst.core_types(data),
                nats: subst.nats,
                generic: templates.machines.clone(),
                fns: templates.fns.clone(),
                open: Some(&templates.open),
                data: Some(data),
                ..Rewriter::default()
            };
            rewriter.expr(law_expr_mut(&mut copy));
            if names.len() > 1 {
                copy.name = naming.law(&law.name, spec, &names_of_copies);
                names_of_copies.insert(copy.name.clone());
                copies
                    .entry(law.name.clone())
                    .or_default()
                    .insert(name.clone(), copy.name.clone());
            }
            laws.push(copy);
        }
    }
    Ok(copies)
}

/// Redirects every call of a renamed law to the copy for the instance of its argument.
fn redirect_law_calls(e: &mut Expr, copies: &LawCopies) {
    if let Expr::Call {
        target: CalleeTarget::Law(law),
        callee,
        args,
        ..
    } = e
        && let Some(names) = copies.get(law)
        && let Some(copy) = args
            .first()
            .and_then(|a| a.ty().machine_name())
            .and_then(|m| names.get(m))
    {
        law.clone_from(copy);
        callee.clone_from(copy);
    }
    super::core_ir::for_each_child_mut(e, &mut |c| redirect_law_calls(c, copies));
}

fn specialize_all_laws(
    draft: &mut CoreProgramData,
    instances: &Instances,
    data: &CoreProgramData,
    templates: &Templates,
    open: Option<&Dependence>,
) -> Result<(), LangError> {
    let mut copies = specialize_laws(&mut draft.laws, instances, data, templates, open)?;
    let mut members: BTreeMap<String, LawCopies> = BTreeMap::new();
    for g in &mut draft.law_groups {
        let renamed = specialize_laws(&mut g.laws, instances, data, templates, open)?;
        members.insert(g.name.clone(), renamed);
    }
    let mut iface_copies = LawCopies::new();
    for i in draft.hooks.iter_mut().chain(&mut draft.abis) {
        iface_copies.extend(specialize_laws(
            &mut i.laws,
            instances,
            data,
            templates,
            open,
        )?);
    }
    if !copies.is_empty() {
        for_each_expr_mut(draft, &BTreeSet::new(), &mut |_, e| {
            redirect_law_calls(e, &copies);
        });
        for e in draft.machines.iter_mut().flat_map(machine_exprs_mut) {
            redirect_law_calls(e, &copies);
        }
    }
    copies.extend(iface_copies);
    let usings = draft
        .laws
        .iter_mut()
        .chain(draft.law_groups.iter_mut().flat_map(|g| &mut g.laws))
        .chain(draft.hooks.iter_mut().flat_map(|h| &mut h.laws))
        .chain(draft.abis.iter_mut().flat_map(|h| &mut h.laws))
        .flat_map(|l| &mut l.using_groups)
        .chain(
            draft
                .refinements
                .iter_mut()
                .flat_map(|r| &mut r.using_groups),
        );
    for u in usings {
        if let Some(renamed) = members.get(&u.group) {
            u.except = std::mem::take(&mut u.except)
                .into_iter()
                .flat_map(|l| {
                    let names = renamed.get(&l).map(|c| c.values().cloned().collect());
                    names.unwrap_or_else(|| vec![l])
                })
                .collect();
        }
    }
    copies.extend(members.into_values().flatten());
    for (law, names) in copies {
        for name in names.values() {
            inherit_ownership(draft, DeclNamespace::Law, &law, name);
        }
    }
    Ok(())
}

fn inherit_ownership(draft: &mut CoreProgramData, ns: DeclNamespace, from: &str, to: &str) {
    if let Some(owner) = draft.decl_modules.get(ns, from).cloned() {
        draft.decl_modules.insert((ns, to.to_owned()), owner);
    }
    if draft.pub_decls.contains(&(ns, from.to_owned())) {
        draft.pub_decls.insert((ns, to.to_owned()));
    }
}

/// Erases every parameter that [`Erasure`] lists.
///
/// No value has a type built from such a parameter alone, so `Batch<2>` and `Batch<4>` have the
/// layout of `Batch`, and the backends need no const generics.
fn erase_indices(draft: &mut CoreProgramData) {
    let erasure = Erasure::of(draft);
    if erasure.is_empty() {
        return;
    }
    let kept = &erasure.data;
    for s in &mut draft.structs {
        retain_kept(kept, &s.name, &mut s.generic_params);
    }
    for e in &mut draft.enums {
        retain_kept(kept, &e.name, &mut e.generic_params);
    }
    let generics: Vec<Vec<CoreGenericParam>> = draft
        .machines
        .iter_mut()
        .map(|m| std::mem::take(&mut m.generic_params))
        .collect();
    let abi_generics: Vec<Vec<CoreGenericParam>> = draft
        .abis
        .iter_mut()
        .map(|i| std::mem::take(&mut i.generic_params))
        .collect();
    let hook_generics: Vec<Vec<CoreGenericParam>> = draft
        .hooks
        .iter_mut()
        .map(|i| std::mem::take(&mut i.generic_params))
        .collect();
    for (t, _) in declared_types_mut(draft) {
        erase_type(t, kept);
    }
    for m in &mut draft.machines {
        for t in machine_types_mut(m) {
            erase_type(t, kept);
        }
    }
    for (m, params) in draft.machines.iter_mut().zip(generics) {
        m.generic_params = params;
    }
    for (i, params) in draft.abis.iter_mut().zip(abi_generics) {
        i.generic_params = params;
    }
    for (i, params) in draft.hooks.iter_mut().zip(hook_generics) {
        i.generic_params = params;
    }
    let mut rewriter = Rewriter {
        erasure,
        ..Rewriter::default()
    };
    rewrite_exprs(draft, &BTreeSet::new(), &mut rewriter);
    for f in &mut draft.fns {
        if let Some(flags) = rewriter.erasure.fns.get(&f.name) {
            prune_params(f, flags);
        }
    }
}

/// Drops every parameter of `f` that `kept` erases.
///
/// No value of `f` has a type built from a dropped type parameter alone, so a remaining mention in
/// the body, such as `let x: Option<T> = Option::None`, becomes `Unit`.
fn prune_params(f: &mut FnDecl, kept: &[bool]) {
    let mut dropped = Vec::new();
    let params = std::mem::take(&mut f.generic_params);
    for (p, kept) in params.into_iter().zip(kept) {
        if *kept {
            f.generic_params.push(p);
        } else {
            dropped.push(p.name().to_owned());
        }
    }
    let mut rewriter = Rewriter {
        types: dropped.iter().map(|p| (p.clone(), CoreTy::Unit)).collect(),
        ..Rewriter::default()
    };
    for e in fn_exprs_mut(f) {
        visit_let_types(e, &mut |t| replace_params_with_unit(t, &dropped));
        rewriter.expr(e);
    }
}

fn replace_params_with_unit(t: &mut TypeExpr, params: &[String]) {
    match t {
        TypeExpr::Named(n, args) if args.is_empty() && params.contains(n) => *t = TypeExpr::Unit,
        TypeExpr::Named(_, args) => args
            .iter_mut()
            .for_each(|a| replace_params_with_unit(a, params)),
        TypeExpr::Option(x)
        | TypeExpr::List(x)
        | TypeExpr::Set(x)
        | TypeExpr::Pool(x)
        | TypeExpr::Trace(x)
        | TypeExpr::MachineStates(x, _) => replace_params_with_unit(x, params),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            replace_params_with_unit(a, params);
            replace_params_with_unit(b, params);
        }
        _ => {}
    }
}

fn erase_type(t: &mut TypeExpr, kept: &Kept) {
    match t {
        TypeExpr::Named(n, args) => {
            retain_kept(kept, n, args);
            for a in args.iter_mut() {
                erase_type(a, kept);
            }
        }
        TypeExpr::Option(x)
        | TypeExpr::List(x)
        | TypeExpr::Set(x)
        | TypeExpr::Pool(x)
        | TypeExpr::Trace(x)
        | TypeExpr::MachineStates(x, _) => erase_type(x, kept),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            erase_type(a, kept);
            erase_type(b, kept);
        }
        _ => {}
    }
}

/// `true` when a declaration of `data` that shares a backend namespace with machines or functions
/// is named `name`.
fn declares(data: &CoreProgramData, name: &str) -> bool {
    data.structs.iter().any(|d| d.name == name)
        || data.enums.iter().any(|d| d.name == name)
        || data.machines.iter().any(|d| d.name == name)
        || data.fns.iter().any(|d| d.name == name)
        || data.hooks.iter().chain(&data.abis).any(|d| d.name == name)
        || data.grammars.iter().any(|d| d.name == name)
        || data.queries.iter().any(|d| d.name == name)
        || data.consts.iter().any(|d| d.name == name)
}

fn collision(name: &str) -> LangError {
    LangError::refusal(
        "instantiate-name-collision",
        Span::default(),
        format!("instance name `{name}` is already declared"),
    )
}

fn unknown(spec: &InstantiationSpec) -> LangError {
    malformed(format!(
        "no generic {:?} template `{}` to instantiate",
        spec.ns, spec.name
    ))
}

fn malformed(detail: String) -> LangError {
    LangError::Backend {
        backend: "monomorphize",
        detail,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::elaborate_spec;

    fn nat(n: u64) -> TypeExpr {
        TypeExpr::ConstNat(ConstNatExpr::lit(n).expect("literal"))
    }

    fn named(n: &str, args: Vec<TypeExpr>) -> TypeExpr {
        TypeExpr::Named(n.to_owned(), args)
    }

    const LANES: &str = "struct Word<const N: Nat> { bits: List<Bool> }
struct Pair<const N: Nat, T> { l: Word<N>, r: Word<N + 1>, v: T }
machine M<const N: Nat> { tapes { w: Word<N>, p: Pair<N, U8>, n: U8 } rule step() { n: x => x } }
law keeps: forall [a, b] in M::steps. a.tapes.n == b.tapes.n;
law ends: forall [a, .., b] in M::runs. a.tapes.n == b.tapes.n;
";

    #[test]
    fn laws_over_a_template_are_specialized_and_indices_are_erased() {
        let one = elaborate_spec(&format!(
            "{LANES}struct Holder {{ m: M<2> }}\nfn w(x: Word<2>) -> Word<2> {{ x }}\n\
             test t {{ w(new Word {{ bits: [true] }}).bits }}\n"
        ))
        .expect("elaborates");
        let uses = InstantiationSpec::closed_uses(&one);
        assert_eq!(uses, [InstantiationSpec::machine("M", vec![nat(2)])]);
        let mono = one.instantiate(&uses).expect("monomorphizes");
        let laws: Vec<&str> = mono.laws.iter().map(|l| l.name.as_str()).collect();
        assert_eq!(laws, ["keeps", "ends"]);
        for l in &mono.laws {
            let (LawBody::Steps { machine, .. } | LawBody::Runs { machine, .. }) = &l.body else {
                panic!("machine law");
            };
            assert_eq!(machine, "M__2");
        }
        let params = |n: &str| {
            let decl = mono.structs.iter().find(|s| s.name == n).expect("struct");
            decl.generic_param_names()
        };
        assert!(params("Word").is_empty());
        assert_eq!(params("Pair"), ["T"]);
        let m = &mono.machines[0];
        assert_eq!(m.tapes[1].ty, named("Pair", vec![TypeExpr::U8]));

        let two = elaborate_spec(&format!("{LANES}relation r(a: M<2>, b: M<4>);\n")).expect("two");
        let mono = two
            .instantiate(&InstantiationSpec::closed_uses(&two))
            .expect("two instances");
        let laws: Vec<&str> = mono.laws.iter().map(|l| l.name.as_str()).collect();
        assert_eq!(laws, ["keeps__2", "keeps__4", "ends__2", "ends__4"]);
    }

    #[test]
    fn indices_are_erased_without_a_generic_machine() {
        const WORD: &str = "struct Word<const N: Nat> { bits: List<Bool> }\n";
        for (rest, erased) in [
            ("", &["Word"][..]),
            (
                "fn flip(x: Word<7>) -> Word<7> { x }\n\
                 test t { flip(new Word { bits: [true] }).bits }\n",
                &["Word"],
            ),
            (
                "struct Outer<const N: Nat> { w: Option<Word<N + 1>> }\nenum Lane<const N: Nat> { Idle, Busy(Word<N>) }\n\
                 machine S { tapes { o: Outer<3>, l: Lane<3> } rule step() { l: x => x } }\n",
                &["Word", "Outer", "Lane"],
            ),
        ] {
            let core = elaborate_spec(&format!("{WORD}{rest}")).expect("elaborates");
            assert!(has_index_params(&core), "{rest}");
            let uses = InstantiationSpec::closed_uses(&core);
            assert_eq!(uses, [], "{rest}");
            let mono = core.instantiate(&uses).expect("erases");
            assert!(!has_index_params(&mono), "{rest}");
            for name in erased {
                let params = mono
                    .structs
                    .iter()
                    .map(|s| (&s.name, &s.generic_params))
                    .chain(mono.enums.iter().map(|e| (&e.name, &e.generic_params)))
                    .find(|(n, _)| n == name)
                    .expect("declaration")
                    .1;
                assert!(params.is_empty(), "{name}: {params:?}");
            }
            for (t, _) in declared_types_mut(&mut (*mono).clone()) {
                visit_named(t, &mut |n, args| assert!(args.is_empty(), "{n}<{args:?}>"));
            }
            mono.for_each_expr(|e: &Expr| {
                if let CoreTy::Struct(n, args) | CoreTy::Enum(n, args) = e.ty() {
                    assert!(args.is_empty(), "{n}<{args:?}>");
                }
            });
        }
    }

    #[test]
    fn erasure_keeps_stored_type_parameters() {
        let core = elaborate_spec("struct Cell<T> { v: T }\nfn get(c: Cell<U8>) -> U8 { c.v }\n")
            .expect("elaborates");
        assert!(!has_index_params(&core));
        assert_eq!(InstantiationSpec::closed_uses(&core), []);
        let mono = core.instantiate(&[]).expect("unchanged");
        assert_eq!(mono.structs, core.structs);
        assert_eq!(mono.fns, core.fns);
        assert_eq!(mono.semantic_digest, core.semantic_digest);
    }

    #[test]
    fn erasure_prunes_index_parameters_of_functions() {
        let core = elaborate_spec(
            "struct Word<const N: Nat> { bits: List<Bool> }\nstruct Tag<T> { n: U8 }\n\
             fn len<const N: Nat>(w: Word<N>) -> U64 { List::len(w.bits) }\n\
             fn concat<const A: Nat, const B: Nat>(x: Word<A>, y: Word<B>) -> Word<A + B> { new Word { bits: List::concat(x.bits, y.bits) } }\n\
             fn mk<T>() -> Tag<T> { new Tag { n: 1 } }\n\
             fn second<const N: Nat, T>(w: Word<N>, v: T) -> T { v }\n\
             fn blank<T>(t: Tag<T>) -> Bool { let x: Option<T> = Option::None; x is Option::None }\n",
        )
        .expect("elaborates");
        let mono = core.instantiate(&[]).expect("erases");
        let params: Vec<(&str, Vec<String>)> = mono
            .fns
            .iter()
            .map(|f| (f.name.as_str(), f.generic_param_names()))
            .collect();
        assert_eq!(
            params,
            [
                ("len", vec![]),
                ("concat", vec![]),
                ("mk", vec![]),
                ("second", vec!["T".to_owned()]),
                ("blank", vec![]),
            ]
        );
    }

    fn let_types(exprs: Vec<&mut Expr>) -> Vec<TypeExpr> {
        let mut out = Vec::new();
        for e in exprs {
            visit_let_types(e, &mut |t| out.push(t.clone()));
        }
        out
    }

    #[test]
    fn let_annotations_are_instantiated() {
        let option = |t| TypeExpr::Option(Box::new(t));
        let core = elaborate_spec(
            "struct Word<const N: Nat> { bits: List<Bool> }\n\
             machine M<T, const N: Nat> { tapes { v: Option<T>, n: U8 }\n\
             rule set(x: Option<T>) { v: _ => { let y: Option<T> = x; y }, n: k => { let w: Option<Word<N + 1>> = Option::None; k } } }\n\
             fn id<T>(x: Option<T>) -> Option<T> { let y: Option<T> = x; y }\n",
        )
        .expect("elaborates");
        let mut mono = (*core
            .instantiate(&[
                InstantiationSpec::machine("M", vec![TypeExpr::U8, nat(2)]),
                InstantiationSpec::function("id", vec![TypeExpr::Bool]),
            ])
            .expect("monomorphizes"))
        .clone();
        let m = mono
            .machines
            .iter_mut()
            .find(|m| m.name == "M__U8__2")
            .expect("instance");
        assert_eq!(
            let_types(machine_exprs_mut(m)),
            [option(TypeExpr::U8), option(named("Word", vec![])),]
        );
        let id = mono
            .fns
            .iter_mut()
            .find(|f| f.name == "id__Bool")
            .expect("instance");
        assert_eq!(
            let_types(fn_exprs_mut(id).collect()),
            [option(TypeExpr::Bool)]
        );
    }

    #[test]
    fn mangled_names_are_injective() {
        let tuple = |flat| {
            TypeExpr::Tuple(
                Box::new(TypeExpr::U8),
                Box::new(TypeExpr::Tuple(
                    Box::new(TypeExpr::U8),
                    Box::new(TypeExpr::Bool),
                    false,
                )),
                flat,
            )
        };
        let args = [
            vec![named("B", vec![named("C", vec![])])],
            vec![named("B_C", vec![])],
            vec![named("B", vec![]), named("C", vec![])],
            vec![named("B", vec![named("C", vec![]), nat(1)])],
            vec![named("B", vec![named("C", vec![nat(1)])])],
            vec![tuple(true)],
            vec![tuple(false)],
        ];
        let names: BTreeSet<String> = args
            .iter()
            .map(|a| InstantiationSpec::machine("M", a.clone()).mangled_name())
            .collect();
        assert_eq!(names.len(), args.len(), "{names:?}");
    }

    #[test]
    fn instances_substitute_and_erase_generic_arguments() {
        let core = elaborate_spec(
            "struct Word<const N: Nat> { bits: U8 }\n\
             fn succ<const N: Nat, T>(x: Word<N>, v: T) -> Word<N + 1> { new Word { bits: x.bits } }\n\
             fn wrap<const K: Nat, T>(x: Word<K>, v: T) -> Word<K + 1> { succ::<K, T>(x, v) }\n",
        )
        .expect("elaborates");
        let mono = core
            .instantiate(&[InstantiationSpec::function(
                "wrap",
                vec![nat(3), TypeExpr::U8],
            )])
            .expect("monomorphizes");
        let args = |name: &str| {
            let f = mono.fns.iter().find(|f| f.name == name).expect("fn");
            let Expr::Call { generic_args, .. } = &f.body else {
                panic!("expected a call")
            };
            generic_args.clone()
        };
        assert_eq!(
            args("wrap"),
            [CoreGenericArg::Type(CoreTy::TypeParam("T".into()))]
        );
        let byte = CoreTy::Int(super::super::core_ir::IntWidth::U8);
        assert_eq!(args("wrap__3__U8"), [CoreGenericArg::Type(byte)]);
    }

    #[test]
    fn closed_machine_calls_name_their_instance() {
        let core = elaborate_spec(
            "machine Cell<const N: Nat> { tapes { n: U8 } rule step() { n: x => x } }\n\
             test t { let c = Cell::<4>::init({ n: 1 }); 1 }\n",
        )
        .expect("elaborates");
        assert!(has_index_params(&core));
        let mono = core.instantiate(&[]).expect("monomorphizes");
        let names: Vec<&str> = mono.machines.iter().map(|m| m.name.as_str()).collect();
        assert_eq!(names, ["Cell__4"]);
        let mut calls = Vec::new();
        mono.for_each_expr(|e| {
            visit_exprs(e, &mut |e| {
                if let Expr::MachineInit {
                    machine,
                    generic_args,
                    ..
                } = e
                {
                    calls.push((machine.clone(), generic_args.len()));
                }
            });
        });
        assert_eq!(calls, [("Cell__4".to_owned(), 0)]);
    }

    #[test]
    fn requested_arguments_respect_the_declared_bound_and_the_instance_limit() {
        let core = elaborate_spec(
            "machine M<const N: Nat >= 2> { tapes { n: U8 } rule step() { n: x => x } }\n",
        )
        .expect("elaborates");
        let refusal = |specs: &[InstantiationSpec]| {
            core.instantiate(specs).err().and_then(|e| e.refusal_code())
        };
        let m = |n| InstantiationSpec::machine("M", vec![nat(n)]);
        assert_eq!(refusal(&[m(2)]), None);
        assert_eq!(refusal(&[m(1)]), Some("const-nat-out-of-range"));
        let many: Vec<_> = (0..=MAX_INSTANCES as u64).map(|n| m(n + 2)).collect();
        assert_eq!(refusal(&many), Some("instantiation-limit"));
    }

    #[test]
    fn colliding_and_open_instances_are_refused() {
        let machine = "machine M<T> { tapes { v: Option<T>, n: U8 } rule step() { n: x => x } }\n";
        for (extra, code) in [
            ("struct M__U8 { x: U8 }", "instantiate-name-collision"),
            ("struct W<T> { m: M<T> }", "instantiate-open-argument"),
        ] {
            let core = elaborate_spec(&format!("{machine}{extra}\n")).expect("elaborates");
            let err = core
                .instantiate(&[InstantiationSpec::machine("M", vec![TypeExpr::U8])])
                .expect_err(extra);
            assert_eq!(err.refusal_code(), Some(code), "{err}");
        }
    }

    fn linear(constant: i64, terms: &[(&str, i64)]) -> TypeExpr {
        let terms = terms.iter().map(|(n, k)| ((*n).to_owned(), *k)).collect();
        TypeExpr::ConstNat(ConstNatExpr::from_parts(constant, terms))
    }

    #[test]
    fn a_mangled_name_determines_its_instance() {
        for args in [
            vec![nat(4)],
            vec![TypeExpr::Bool, nat(0)],
            vec![named("Snake_Case", vec![nat(2), TypeExpr::U8])],
            vec![TypeExpr::Map(
                Box::new(TypeExpr::Option(Box::new(TypeExpr::Str))),
                Box::new(TypeExpr::List(Box::new(named("A_u", vec![])))),
            )],
            vec![TypeExpr::Tuple(
                Box::new(TypeExpr::U8),
                Box::new(TypeExpr::Tuple(
                    Box::new(TypeExpr::Int),
                    Box::new(TypeExpr::Unit),
                    false,
                )),
                true,
            )],
            vec![
                linear(1, &[("N", 2)]),
                linear(-3, &[("A_b", 1), ("N", -4)]),
                linear(0, &[("N", 3)]),
            ],
        ] {
            let spec = InstantiationSpec::machine("M_x", args);
            assert_eq!(
                InstantiationSpec::demangled("M_x", &spec.mangled_name()),
                Some(spec)
            );
        }
        assert_eq!(InstantiationSpec::demangled("M", "M__"), None);
        assert_eq!(InstantiationSpec::demangled("M", "N__4"), None);
    }

    #[test]
    fn every_reference_names_the_instance() {
        let core = elaborate_spec(
            "machine G<T> { tapes { v: T } }
law same: forall [a, b] in G::steps. a.tapes.v == b.tapes.v;
machine C<const N: Nat> { tapes { n: U8 } }
machine P { tapes { m: C<4> } }
test x { let p = (G::<U8>::init({ v: 1 }), [G::<Bool>::init({ v: true })]); p.0.last.tapes.v }
test y { same(G::<U8>::init({ v: 1 })) }
test z { P::init({ m: C::<4>::init({ n: 1 }) }).last.tapes.m.n }
",
        )
        .expect("elaborates");
        let uses = InstantiationSpec::closed_uses(&core);
        assert_eq!(uses, [InstantiationSpec::machine("C", vec![nat(4)])]);
        let program = core.instantiate(&uses).expect("instantiates");
        let mut machines: Vec<_> = program.machines.iter().map(|m| m.name.as_str()).collect();
        machines.sort_unstable();
        assert_eq!(machines, ["C__4", "G__Bool", "G__U8", "P"]);
        let mut named = BTreeSet::new();
        program.for_each_expr(|e| {
            visit_exprs(e, &mut |e| {
                if let Some(m) = e.ty().machine_ref() {
                    assert!(m.args.is_empty(), "{m:?}");
                    named.insert(m.name.clone());
                }
            });
        });
        assert!(
            named.iter().all(|n| machines.contains(&n.as_str())),
            "{named:?}"
        );
        let laws: Vec<_> = program.laws.iter().map(|l| l.name.as_str()).collect();
        assert_eq!(laws, ["same__Bool", "same__U8"]);
        let mut called = Vec::new();
        program.for_each_expr(|e| {
            visit_exprs(e, &mut |e| {
                if let Expr::Call {
                    target: CalleeTarget::Law(l),
                    ..
                } = e
                {
                    called.push(l.clone());
                }
            });
        });
        assert_eq!(called, ["same__U8"]);
    }
}
