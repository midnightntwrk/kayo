#![forbid(unsafe_code)]
//! Module ownership, declaration namespaces and lexical visibility.

use super::ast::DeclNamespace as Ns;
use super::ast::{
    ConstNatExpr, DeclKey, Expr, FieldDecl, GenericParam, HookBind, HookDecl, LawBody, MachineItem,
    Param, Pat, Program, QueryClause, QueryDecl, RelationDecl, RuleDecl, StateExpr, StatePat,
    TapeDecl, TopItem, TypeExpr, VariantDecl, VariantKind, WhereClause,
};
use super::{LangError, Span};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) const SPAN_OF: &str = "span_of";
/// Reserved callable `undef("label")`, the refusal `undef:label` at any type.
pub(crate) const UNDEF: &str = "undef";

/// Label of the core form of `undef("label")`.
#[must_use]
pub fn undef_label(target: &super::core_ir::QualTarget) -> Option<&str> {
    match target {
        super::core_ir::QualTarget::Hook { effect, op } if effect == UNDEF => Some(op),
        _ => None,
    }
}

/// Refusal code of an instance whose const argument has no value in range.
pub const CONST_NAT_OUT_OF_RANGE: &str = "const-nat-out-of-range";

/// Refusal code that evaluating `target` yields, when it is an `undef` form.
///
/// [`const_nat_refusal`] spells the label [`CONST_NAT_OUT_OF_RANGE`], which is not an identifier, so no
/// source `undef("label")` has it. That form refuses with the bare code.
#[must_use]
pub fn undef_refusal(target: &super::core_ir::QualTarget) -> Option<String> {
    let label = undef_label(target)?;
    Some(if label == CONST_NAT_OUT_OF_RANGE {
        label.to_owned()
    } else {
        format!("{}{label}", super::val::UNDEF_REFUSAL_PREFIX)
    })
}

/// The expression of type `result_ty` that refuses with [`CONST_NAT_OUT_OF_RANGE`] when it runs.
pub(crate) fn const_nat_refusal(result_ty: super::core_ir::CoreTy) -> super::core_ir::Expr {
    super::core_ir::Expr::QualCall {
        ns: UNDEF.to_owned(),
        owner: None,
        op: CONST_NAT_OUT_OF_RANGE.to_owned(),
        builtin: None,
        target: super::core_ir::QualTarget::Hook {
            effect: UNDEF.to_owned(),
            op: CONST_NAT_OUT_OF_RANGE.to_owned(),
        },
        args: Some(Vec::new()),
        result_ty,
    }
}

/// Label of the source form of `undef("label")`; labels are identifiers, as in `allow_undef`.
pub(super) fn undef_literal(args: &[Expr]) -> Option<&str> {
    let [Expr::Str(label, _)] = args else {
        return None;
    };
    let mut bytes = label.bytes();
    (bytes
        .next()
        .is_some_and(|b| b == b'_' || b.is_ascii_alphabetic())
        && bytes.all(|b| b == b'_' || b.is_ascii_alphanumeric()))
    .then_some(label)
}

/// Merge a module once, private helpers included. `import` items stay in the module's range so
/// [`resolve`] can build each module's selective-import scope.
pub(super) fn merge(source: Vec<TopItem>, items: &mut Vec<TopItem>) -> std::ops::Range<usize> {
    let start = items.len();
    items.extend(source);
    start..items.len()
}

/// Only `pub` items are importable; a module without `pub` items exports nothing. Selective
/// imports name a spelling, so references still check the chosen namespace.
pub(super) fn check_import(
    target: &super::ast::ModuleInfo,
    names: &[String],
    span: Span,
) -> Result<(), LangError> {
    for name in names {
        if !target.exports.iter().any(|(_, n)| n == name) {
            return Err(private(name, &target.id, span));
        }
    }
    Ok(())
}

fn suffixes(ns: Ns) -> &'static [&'static str] {
    match ns {
        Ns::Grammar => GRAMMAR_SUFFIXES,
        Ns::Mapping => MAPPING_SUFFIXES,
        Ns::Type
        | Ns::Constant
        | Ns::Value
        | Ns::Query
        | Ns::Machine
        | Ns::Effect
        | Ns::Tokens
        | Ns::Tapes
        | Ns::Law
        | Ns::Abi
        | Ns::Refinement
        | Ns::LawGroup
        | Ns::Relation => &[],
    }
}

/// A declaration key followed by the generated callables that inherit its visibility.
pub(super) fn with_generated(key: &DeclKey) -> impl Iterator<Item = DeclKey> + '_ {
    suffixes(key.0)
        .iter()
        .map(move |s| (Ns::Value, format!("{}{s}", key.1)))
        .chain(std::iter::once(key.clone()))
}

/// Loader module identifier of `import [package::]module::{..}` written in module `importer`.
///
/// Modules of the root package are identified by their bare name; modules of a dependency
/// package `pkg` by `pkg::module`. An unqualified import names a module of the importer's own
/// package.
#[must_use]
pub fn qualified_module_id(importer: &str, package: Option<&str>, module: &str) -> String {
    match package.or_else(|| importer.split_once("::").map(|(pkg, _)| pkg)) {
        Some(pkg) => format!("{pkg}::{module}"),
        None => module.to_owned(),
    }
}

/// Per-module imported names: the `pub` items of the target module whose spelling a direct
/// `import [pkg::]m::{..}` statement lists, per namespace, plus their generated callables.
///
/// Imports bind names only: a selective import never brings the target module's other `law`s,
/// `law_group`s or `effect` hooks into scope.
pub(super) fn module_imports(program: &Program) -> BTreeMap<String, BTreeSet<DeclKey>> {
    let mut scopes: BTreeMap<String, BTreeSet<DeclKey>> = BTreeMap::new();
    for m in &program.modules {
        let scope = scopes.entry(m.id.clone()).or_default();
        for item in program.items.get(m.items.clone()).into_iter().flatten() {
            let TopItem::Import {
                package,
                module,
                names,
                ..
            } = item
            else {
                continue;
            };
            let target_id = qualified_module_id(&m.id, package.as_deref(), module);
            let Some(target) = program.modules.iter().find(|t| t.id == target_id) else {
                continue;
            };
            for key in target.exports.iter().filter(|(_, n)| names.contains(n)) {
                scope.extend(with_generated(key));
            }
        }
    }
    scopes
}

pub(super) fn private(name: &str, module: &str, span: Span) -> LangError {
    LangError::refusal(
        "private-import",
        span,
        format!("item `{name}` is private in module `{module}`"),
    )
}

/// Declaration key of a top-level item.
///
/// `import` and `use law_group` are bindings rather than declarations: a `use law_group` names a
/// `law_group` owned by another module, so it never claims the [`Ns::LawGroup`] key itself.
#[doc(hidden)]
pub fn decl_key(item: &TopItem) -> Option<DeclKey> {
    let (ns, name) = match item {
        TopItem::Import { .. } | TopItem::UseLawGroup(_) => return None,
        TopItem::Const { name, .. } => (Ns::Constant, name),
        TopItem::TapesGroup { name, .. } => (Ns::Tapes, name),
        TopItem::TokensGroup { name, .. } => (Ns::Tokens, name),
        TopItem::Struct(s) => (Ns::Type, &s.name),
        TopItem::Enum(e) => (Ns::Type, &e.name),
        TopItem::Fn(f) => (Ns::Value, &f.name),
        TopItem::Effect(h) => (Ns::Effect, &h.name),
        TopItem::Abi(h) => (Ns::Abi, &h.name),
        TopItem::Law(l) => (Ns::Law, &l.name),
        TopItem::LawGroup(g) => (Ns::LawGroup, &g.name),
        TopItem::Relation(r) => (Ns::Relation, &r.name),
        TopItem::Refinement(r) => (Ns::Refinement, &r.name),
        TopItem::Mapping(m) => (Ns::Mapping, &m.name),
        TopItem::Grammar(g) => (Ns::Grammar, &g.name),
        TopItem::Machine(m) => (Ns::Machine, &m.name),
        TopItem::Query(q) => (Ns::Query, &q.name),
    };
    Some((ns, name.clone()))
}

#[derive(Default)]
#[doc(hidden)]
pub struct Declarations<'a> {
    pub(crate) types: super::typed_ir::TypeTable,
    pub(crate) effects: BTreeMap<&'a str, &'a HookDecl>,
    pub(crate) records: BTreeMap<&'a str, &'a [FieldDecl]>,
    pub(crate) variants: BTreeMap<&'a str, &'a [VariantDecl]>,
    pub(crate) params: BTreeMap<&'a str, &'a [GenericParam]>,
    pub(crate) laws: BTreeMap<&'a str, &'a super::ast::LawBody>,
    pub(crate) machines: BTreeSet<&'a str>,
    /// The declared states of every machine that has any; empty when the checker does not track
    /// state sets.
    pub(crate) states: BTreeMap<&'a str, BTreeSet<String>>,
    /// The states of the receiver of each rule call through an `abi` bound in `copies`, which the
    /// type of the receiver in the original gives.
    pub(crate) receivers: BTreeMap<super::typed_ir::NodeId, BTreeSet<String>>,
    /// Copies of generic declarations, whose state sets and bounds were checked in the originals.
    pub(crate) copies: BTreeSet<String>,
    /// The `abi` in the header of each machine that has one.
    pub(crate) machine_ifaces: BTreeMap<&'a str, &'a [TypeExpr]>,
    /// The effect row of each machine.
    pub(crate) machine_hooks: BTreeMap<&'a str, &'a [String]>,
    pub(crate) rules: BTreeMap<(&'a str, &'a str), &'a RuleDecl>,
    pub(crate) functions: BTreeMap<&'a str, &'a super::ast::FnDecl>,
    pub(crate) generated: BTreeMap<String, (TypeExpr, TypeExpr)>,
    pub(crate) events: BTreeMap<&'a str, &'a TypeExpr>,
    pub(crate) queries: BTreeMap<&'a str, &'a QueryDecl>,
    pub(crate) constants: BTreeMap<&'a str, &'a TypeExpr>,
    pub(crate) methods: BTreeMap<(&'a str, &'a str), TypeExpr>,
    #[doc(hidden)]
    pub tapes: BTreeMap<(&'a str, &'a str), &'a TypeExpr>,
    pub(crate) groups: BTreeMap<&'a str, &'a [TapeDecl]>,
    /// Declared `abi` interfaces.
    pub(crate) abis: BTreeMap<&'a str, &'a HookDecl>,
    /// Declared `relation`s (callable as `Bool` predicates in `law` / `premise` bodies only).
    pub(crate) relations: BTreeMap<&'a str, &'a RelationDecl>,
    /// Generic parameters of generic machines.
    #[doc(hidden)]
    pub machine_generics: BTreeMap<&'a str, &'a [GenericParam]>,
    pub(crate) token_groups: BTreeMap<&'a str, &'a [super::ast::TokenGroupEntry]>,
    /// Generic calls with an argument that neither the call nor its context determines.
    pub(crate) ambiguous_calls: BTreeSet<super::typed_ir::NodeId>,
    /// Source types of the synthesized declarations; empty before composition.
    pub(crate) reprs: super::typed_ir::MachineReprs,
}

/// Spells every lone const parameter in `t` as a name, the form of a type parameter.
fn spell_params(t: &mut TypeExpr) {
    if let TypeExpr::ConstNat(e) = t
        && e.constant() == 0
        && e.terms().len() == 1
        && let Some((name, 1)) = e.terms().first_key_value()
    {
        *t = TypeExpr::Named(name.clone(), Vec::new());
    }
    t.children_mut().for_each(spell_params);
}

pub(crate) fn unknown_type() -> TypeExpr {
    TypeExpr::Named(String::new(), vec![])
}

/// A const-`Nat` argument that is negative, may be negative, or exceeds `i64`.
#[derive(Clone, Debug, PartialEq, Eq)]
#[doc(hidden)]
pub struct ConstNatOutOfRange(String);

impl std::fmt::Display for ConstNatOutOfRange {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl ConstNatOutOfRange {
    pub(crate) fn value(argument: &str) -> Self {
        Self(format!(
            "const `Nat` argument {argument} is outside `0..={}`",
            i64::MAX
        ))
    }

    /// The `const-nat-out-of-range` refusal of the declaration at `span`.
    #[must_use]
    pub fn at(&self, span: Span) -> LangError {
        LangError::refusal("const-nat-out-of-range", span, self.to_string())
    }
}

/// Refuses a closed const-`Nat` argument with a negative value.
pub(crate) fn check_closed_nat(expr: &ConstNatExpr) -> Result<(), ConstNatOutOfRange> {
    if expr.is_closed() && expr.is_lit().is_none() {
        return Err(ConstNatOutOfRange::value(&format!("`{expr}`")));
    }
    Ok(())
}

/// Declared least value of every `const N: Nat >= min` parameter in scope.
pub(crate) type NatBounds = BTreeMap<String, u64>;

/// The [`NatBounds`] that `params` declare.
pub(crate) fn nat_bounds(params: &[GenericParam]) -> NatBounds {
    params
        .iter()
        .filter_map(|p| match p {
            GenericParam::ConstNat { name, min, .. } => Some((name.clone(), *min)),
            GenericParam::Type { .. } | GenericParam::RefBound { .. } => None,
        })
        .collect()
}

/// `true` when `expr >= min` for every value that `bounds` allows its parameters.
///
/// A parameter has no greatest value, so a linear form has a least value exactly when no coefficient
/// is negative, and takes it where every parameter is least.
/// The products and the sum saturate, which keeps their sign.
pub(crate) fn nat_at_least(expr: &ConstNatExpr, min: u64, bounds: &NatBounds) -> bool {
    let mut least = i128::from(expr.constant()) - i128::from(min);
    for (name, &coeff) in expr.terms() {
        if coeff < 0 {
            return false;
        }
        let bound = i128::from(bounds.get(name).copied().unwrap_or(0));
        least = least.saturating_add(i128::from(coeff).saturating_mul(bound));
    }
    least >= 0
}

/// The declaration of the only parameter of `expr` that makes `expr >= min` hold.
fn sufficient_bound(expr: &ConstNatExpr, min: u64) -> Option<String> {
    let (name, &coeff) = expr.terms().first_key_value()?;
    if expr.terms().len() != 1 || coeff <= 0 {
        return None;
    }
    let missing = i128::from(min) - i128::from(expr.constant());
    let coeff = i128::from(coeff);
    let bound = (missing + coeff - 1) / coeff;
    Some(format!("`<const {name}: Nat >= {bound}>`"))
}

/// Refuses an argument of a parameter `const N: Nat >= min` when it can be less than `min`, or when a
/// subtraction written inside it can be negative, for some values that `bounds` allows.
///
/// `param` names the parameter in the message of an unsatisfied `min`.
pub(crate) fn check_nat(
    expr: &ConstNatExpr,
    param: &str,
    min: u64,
    bounds: &NatBounds,
) -> Result<(), ConstNatOutOfRange> {
    let hint = |e: &ConstNatExpr, min| {
        sufficient_bound(e, min).map_or_else(String::new, |b| format!("; declare {b}"))
    };
    if let Some(part) = expr
        .differences()
        .iter()
        .chain([expr])
        .find(|e| !nat_at_least(e, 0, bounds))
    {
        return Err(if part.is_closed() {
            ConstNatOutOfRange::value(&format!("`{part}`"))
        } else {
            ConstNatOutOfRange(format!(
                "const `Nat` argument `{part}` is negative for some values of its parameters{}",
                hint(part, 0)
            ))
        });
    }
    if nat_at_least(expr, min, bounds) {
        return Ok(());
    }
    Err(ConstNatOutOfRange(format!(
        "const `Nat` argument `{expr}` does not satisfy the bound of `<const {param}: Nat >= {min}>`{}",
        hint(expr, min)
    )))
}

/// Replaces the generic parameters `params` in `t` by `args`.
///
/// # Errors
///
/// Returns the first const-`Nat` argument of the result that has no value in range. That argument
/// keeps its unsubstituted form; the rest of `t` is substituted.
#[doc(hidden)]
pub fn substitute(
    t: &mut TypeExpr,
    params: &[String],
    args: &[TypeExpr],
) -> Result<(), ConstNatOutOfRange> {
    match t {
        TypeExpr::Named(n, ts) => {
            if ts.is_empty()
                && let Some(i) = params.iter().position(|p| p == n)
            {
                *t = args.get(i).cloned().unwrap_or_else(unknown_type);
            } else {
                return ts
                    .iter_mut()
                    .map(|ty| substitute(ty, params, args))
                    .fold(Ok(()), Result::and);
            }
        }
        TypeExpr::Option(x)
        | TypeExpr::List(x)
        | TypeExpr::Set(x)
        | TypeExpr::Pool(x)
        | TypeExpr::Trace(x)
        | TypeExpr::MachineStates(x, _) => return substitute(x, params, args),
        TypeExpr::Result(x, y) | TypeExpr::Map(x, y) | TypeExpr::Tuple(x, y, ..) => {
            let first = substitute(x, params, args);
            return first.and(substitute(y, params, args));
        }
        TypeExpr::ConstNat(expr) => {
            let substituted = expr.subst(|name| {
                let i = params.iter().position(|p| p == name)?;
                match args.get(i)? {
                    TypeExpr::ConstNat(arg) => Some(arg.clone()),
                    TypeExpr::Named(n, ts) if ts.is_empty() => Some(ConstNatExpr::var(n.clone())),
                    _ => None,
                }
            });
            match substituted {
                Some(e) if check_closed_nat(&e).is_ok() => *expr = e,
                _ => {
                    let env: Vec<String> = params
                        .iter()
                        .zip(args)
                        .filter(|(p, _)| expr.vars().any(|v| v == p.as_str()))
                        .filter_map(|(p, a)| match a {
                            TypeExpr::ConstNat(a) => Some(format!("`{p} = {a}`")),
                            _ => None,
                        })
                        .collect();
                    return Err(ConstNatOutOfRange::value(&if env.is_empty() {
                        format!("`{expr}`")
                    } else {
                        format!("`{expr}` with {}", env.join(", "))
                    }));
                }
            }
        }
        TypeExpr::Bool
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::U256
        | TypeExpr::F32
        | TypeExpr::F64
        | TypeExpr::I64
        | TypeExpr::Int
        | TypeExpr::Unit
        | TypeExpr::Str
        | TypeExpr::Bytes => {}
    }
    Ok(())
}

/// Type of the member declared as `declared` in a `struct` or `enum` applied to `args`, for
/// consumers that ignore indices (linearity, layout, reachability).
///
/// A const-`Nat` argument without a value in range keeps its declared form; the checker refuses
/// every closed one with `const-nat-out-of-range`.
#[doc(hidden)]
#[must_use]
pub fn member_type(declared: &TypeExpr, params: &[String], args: &[TypeExpr]) -> TypeExpr {
    let mut t = declared.clone();
    let _: Result<(), ConstNatOutOfRange> = substitute(&mut t, params, args);
    t
}

impl<'a> Declarations<'a> {
    #[expect(clippy::too_many_lines, reason = "one registration arm per top-level declaration kind")]
    #[doc(hidden)]
    pub fn new(program: &'a Program) -> Self {
        let mut this = Self::default();
        for item in &program.items {
            match item {
                TopItem::Struct(s) => {
                    this.params.insert(&s.name, &s.generic_params);
                    this.records.insert(&s.name, &s.fields);
                }
                TopItem::Enum(e) => {
                    this.params.insert(&e.name, &e.generic_params);
                    this.variants.insert(&e.name, &e.variants);
                }
                TopItem::Fn(f) => {
                    this.functions.insert(&f.name, f);
                }
                TopItem::Query(q) => {
                    this.queries.insert(&q.name, q);
                }
                TopItem::Const { name, ty, .. } => {
                    this.constants.insert(name, ty);
                }
                TopItem::TapesGroup { name, decls, .. } => {
                    this.groups.insert(name, decls);
                }
                TopItem::Mapping(m) => {
                    this.generated.insert(
                        format!("{}_decode", m.name),
                        (
                            m.src_ty.clone(),
                            TypeExpr::Option(Box::new(m.dst_ty.clone())),
                        ),
                    );
                    this.generated.insert(
                        format!("{}_encode", m.name),
                        (m.dst_ty.clone(), m.src_ty.clone()),
                    );
                }
                TopItem::Machine(m) => {
                    this.machines.insert(&m.name);
                    this.machine_hooks.insert(&m.name, &m.hooks);
                    if !m.ifaces.is_empty() {
                        this.machine_ifaces.insert(&m.name, &m.ifaces);
                    }
                    if !m.generic_params.is_empty() {
                        this.machine_generics.insert(&m.name, &m.generic_params);
                    }
                    if let Some(t) = &m.emits {
                        this.events.insert(&m.name, t);
                    }
                    for item in &m.items {
                        match item {
                            MachineItem::States(vs, _) => {
                                this.variants.insert(&m.name, vs);
                                let names = vs.iter().map(|v| v.name.clone()).collect();
                                this.states.insert(&m.name, names);
                            }
                            MachineItem::Rule(r) => {
                                this.rules.insert((&m.name, &r.name), r);
                                let m_ty = TypeExpr::Named(m.name.clone(), Vec::new());
                                let base_ty = match &r.ret_ty {
                                    Some(rt) if !matches!(rt, TypeExpr::Unit) => {
                                        TypeExpr::pair(Box::new(m_ty), Box::new(rt.clone()))
                                    }
                                    _ => m_ty,
                                };
                                this.methods.insert(
                                    (&m.name, &r.name),
                                    if super::compose::rule_is_guarded(r) {
                                        TypeExpr::Option(Box::new(base_ty))
                                    } else {
                                        base_ty
                                    },
                                );
                            }
                            MachineItem::Tapes(ts, _) => this.add_tapes(&m.name, ts),
                        }
                    }
                    this.methods
                        .entry((&m.name, "run"))
                        .or_insert_with(|| TypeExpr::Named(m.name.clone(), Vec::new()));
                }
                TopItem::Effect(h) => {
                    this.effects.insert(&h.name, h);
                }
                TopItem::Law(l) => {
                    this.laws.insert(&l.name, &l.body);
                }
                TopItem::Abi(h) => {
                    this.abis.insert(&h.name, h);
                }
                TopItem::Relation(r) => {
                    this.relations.insert(&r.name, r);
                }
                TopItem::TokensGroup { name, entries, .. } => {
                    this.token_groups.insert(name, entries);
                }
                TopItem::Grammar(_)
                | TopItem::Import { .. }
                | TopItem::LawGroup(_)
                | TopItem::UseLawGroup(_)
                | TopItem::Refinement(_) => {}
            }
        }
        for item in &program.items {
            if let TopItem::Grammar(g) = item {
                this.register_grammar(g);
            }
        }
        this
    }

    pub(crate) fn scanner_tokens(&self, machine: &str) -> impl Iterator<Item = &TypeExpr> {
        let output = self
            .rules
            .get(&(machine, "take"))
            .filter(|rule| rule.has_input_parens && rule.input.is_none())
            .and_then(|r| r.ret_ty.as_ref());
        let ready = match self.variant(machine, "Ready") {
            Some(VariantKind::Tuple(ts)) if ts.len() == 1 => ts.first(),
            _ => None,
        };
        let accumulated = match self.tapes.get(&(machine, "tokens")) {
            Some(TypeExpr::List(t)) => Some(t.as_ref()),
            _ => None,
        };
        output.into_iter().chain(ready).chain(accumulated)
    }

    fn register_grammar(&mut self, g: &super::ast::GrammarDeclBlock) {
        use TypeExpr as T;
        let ast = match g.ast_ty.as_str() {
            "Unit" => T::Unit,
            "Bool" => T::Bool,
            "Str" => T::Str,
            "Bytes" => T::Bytes,
            "Int" => T::Int,
            "U8" => T::U8,
            "U16" => T::U16,
            "U32" => T::U32,
            "U64" => T::U64,
            "I64" => T::I64,
            "U256" => T::U256,
            "F32" => T::F32,
            "F64" => T::F64,
            _ => T::Named(g.ast_ty.clone(), vec![]),
        };
        let cst = T::Named("Cst".into(), vec![ast.clone()]);
        let token = self
            .scanner_tokens(&g.source)
            .next()
            .cloned()
            .unwrap_or(T::Str);
        let tokens = T::List(Box::new(token));
        let parsed = T::Option(Box::new(ast.clone()));
        let bytes = g.source == "Bytes";
        let mut register = |suffix: &str, input, output| {
            self.generated
                .insert(format!("{}_{suffix}", g.name), (input, output));
        };
        register("lex", T::Str, tokens.clone());
        register(
            "highlight",
            tokens.clone(),
            T::List(Box::new(T::pair(Box::new(T::Str), Box::new(T::Str)))),
        );
        register(
            "parse",
            if bytes { T::Bytes } else { tokens },
            parsed.clone(),
        );
        register("parse_str", T::Str, parsed.clone());
        register("parse_bytes", T::Bytes, parsed);
        register("parse_cst", T::Str, T::Option(Box::new(cst.clone())));
        register(
            "parse_arena",
            T::Str,
            T::Result(
                Box::new(T::Named("SyntaxArena".into(), vec![])),
                Box::new(T::Str),
            ),
        );
        register(
            "unparse",
            ast.clone(),
            if bytes { T::Bytes } else { T::Str },
        );
        register("unparse_bytes", ast, T::Bytes);
        register("unparse_cst", cst, T::Str);
    }

    fn add_tapes(&mut self, owner: &'a str, ts: &'a [TapeDecl]) {
        let mut pending = vec![ts];
        let mut seen = BTreeSet::new();
        while let Some(fields) = pending.pop() {
            for t in fields {
                match t {
                    TapeDecl::Field { name, ty, .. } => {
                        self.tapes.insert((owner, name), ty);
                    }
                    TapeDecl::Spread { group, .. } => {
                        if seen.insert(group)
                            && let Some(&fields) = self.groups.get(group.as_str())
                        {
                            pending.push(fields);
                        }
                    }
                }
            }
        }
    }

    pub(crate) fn hooks_of(&self, machine: &str) -> &'a [String] {
        self.machine_hooks.get(machine).copied().unwrap_or_default()
    }

    /// `true` when `arg` is a machine that declares the `abi` `bound`, or a parameter in `scope`
    /// that has this bound.
    pub(crate) fn implements(
        &self,
        arg: &TypeExpr,
        bound: &TypeExpr,
        scope: &BTreeMap<String, TypeExpr>,
    ) -> bool {
        let arg = if let TypeExpr::MachineStates(m, _) = arg { m } else { arg };
        let TypeExpr::Named(n, args) = arg else {
            return false;
        };
        let mut bound = bound.clone();
        spell_params(&mut bound);
        super::typed_ir::drop_full_sets(&mut bound, &|m| self.states.get(m));
        if let Some(own) = scope.get(n) {
            let mut declared = own.clone();
            spell_params(&mut declared);
            super::typed_ir::drop_full_sets(&mut declared, &|m| self.states.get(m));
            return declared == bound;
        }
        let Some(ifaces) = self.machine_ifaces.get(n.as_str()) else {
            return false;
        };
        let params = self.machine_generics.get(n.as_str()).copied().unwrap_or_default();
        let param_names = GenericParam::names(params);
        ifaces.iter().any(|iface| {
            let mut declared = iface.clone();
            if substitute(&mut declared, &param_names, args).is_err() {
                return false;
            }
            spell_params(&mut declared);
            super::typed_ir::drop_full_sets(&mut declared, &|m| self.states.get(m));
            declared == bound
        })
    }

    pub(crate) fn variant(&self, name: &str, v: &str) -> Option<&VariantKind> {
        self.variants
            .get(name)?
            .iter()
            .find(|d| d.name == v)
            .map(|d| &d.kind)
    }

    pub(crate) fn member_type(&self, owner: Option<&TypeExpr>, member: &TypeExpr) -> TypeExpr {
        if let Some(TypeExpr::Named(n, args)) = owner
            && let Some(params) = self.params.get(n.as_str())
        {
            member_type(member, &GenericParam::names(params), args)
        } else {
            member.clone()
        }
    }
}

/// A declaration's source module, namespace and index in the merged program.
#[derive(Clone, Copy, Debug)]
pub struct ResolvedRef<'a> {
    /// Source module identifier.
    pub module: &'a str,
    /// Namespace of the definition.
    pub namespace: Ns,
    /// Index in `Program::items`.
    pub id: usize,
}

/// Target of a resolved identifier occurrence (local binding or top-level declaration).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResolvedTarget {
    /// Local binder (`let`, parameter, pattern, quantifier, rule tape/input) defined at `def_span`.
    Local {
        /// Binder spelling.
        name: String,
        /// Span of the binding site in the same module.
        def_span: Span,
    },
    /// Top-level declaration (possibly imported from another module, or the underlying `grammar`
    /// or `mapping` of a synthesized helper such as `Arith_parse_str` or `codec_encode`).
    Decl {
        /// Source module identifier.
        module: String,
        /// Namespace of the declaration.
        namespace: Ns,
        /// Canonical declaration name.
        name: String,
        /// Span of the declaration in its defining module.
        def_span: Span,
    },
}

/// Syntactic role of a [`ResolvedOccurrence`], enabling sound span narrowing and refactoring.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum OccurrenceKind {
    /// General identifier or container-spanned occurrence.
    #[default]
    General,
    /// Expression field initializer `(fname, Expr::Var(fname, span))` that may be field shorthand
    /// (`new P { x }`) or explicit (`new P { x: x }`).
    FieldInitSameName,
    /// Single-namespace item listed inside `import [pkg::]mod::{ ... };`.
    ImportItem,
    /// Multi-namespace item listed inside `import [pkg::]mod::{ ... };` (cannot rename one
    /// namespace without breaking the other).
    AmbiguousImportItem,
    /// Function/query/relation/law call site (`callee(args)` or piped `lhs |> callee(args)`).
    CallCallee,
    /// Leading type/namespace identifier (`new P { .. }`, `E::V(..)`, `E::V { .. }`, `P { .. }`).
    LeadingTypeOrNs,
    /// Tuple variant payload type inside `Variant(T1, T2)`.
    TupleVariantPayload,
    /// Type reference recorded on a name-only binder/field span (e.g. `Param.span` or `FieldDecl.span`).
    TypeOnBinderSpan,
}

/// One binder site of a local variable (multiple sites exist for OR-patterns such as `A(x) | B(x)`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LocalBinderSite {
    /// Span of the binder (or enclosing struct pattern when `is_field_shorthand` is `true`).
    pub span: Span,
    /// Whether this binder came from struct-pattern field shorthand (`P { x }`).
    pub is_field_shorthand: bool,
}

/// One resolved identifier reference at a source span.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedOccurrence {
    /// Source module containing this occurrence.
    pub module: String,
    /// Span of the reference in `module`.
    pub span: Span,
    /// Resolved target (local binder or top-level declaration).
    pub target: ResolvedTarget,
    /// Syntactic role for precise token narrowing.
    pub kind: OccurrenceKind,
}

/// Binder sites of each local variable, keyed by `(module, name, def_span.start, def_span.end)`.
pub type LocalBinders = BTreeMap<(String, String, usize, usize), (Span, Vec<LocalBinderSite>)>;

/// Complete scoped reference index produced by [`resolve`] for IDE / LSP navigation.
#[derive(Debug, Clone, Default)]
pub struct ResolvedIndex {
    /// Canonical definition `(module, span)` per `(namespace, name)`.
    pub decls: BTreeMap<(Ns, String), (String, Span)>,
    /// All resolved identifier occurrences (locals, calls, types, consts, machines, effects, etc.).
    pub occurrences: Vec<ResolvedOccurrence>,
    /// All binder sites for local variables, keyed by `(module, name, def_span.start, def_span.end)`.
    pub local_binders: LocalBinders,
}

impl ResolvedIndex {
    /// Look up the most specific (innermost) resolved occurrence covering byte `offset` in `module`.
    #[must_use]
    pub fn at_offset(&self, module: &str, offset: usize) -> Option<&ResolvedOccurrence> {
        self.occurrences
            .iter()
            .filter(|occ| {
                occ.module == module
                    && occ.span.start <= offset
                    && offset < occ.span.end.max(occ.span.start + 1)
            })
            .min_by_key(|occ| occ.span.end.saturating_sub(occ.span.start))
    }

    /// Return all occurrences resolving to `target`.
    #[must_use]
    pub fn references_to(&self, target: &ResolvedTarget) -> Vec<&ResolvedOccurrence> {
        self.occurrences
            .iter()
            .filter(|occ| &occ.target == target)
            .collect()
    }
}

/// Declaration index for a single import closure.
#[derive(Default)]
pub struct NameTable<'a> {
    items: BTreeMap<DeclKey, ResolvedRef<'a>>,
    imports: BTreeMap<String, BTreeSet<DeclKey>>,
    by_module: BTreeMap<(&'a str, Ns, String), usize>,
    /// Per-span resolved references for scoped IDE/LSP navigation.
    pub index: ResolvedIndex,
}

impl<'a> NameTable<'a> {
    /// Look up a declaration in its defining module.
    #[must_use]
    pub fn in_module(&self, module: &str, ns: Ns, name: &str) -> Option<usize> {
        self.by_module.get(&(module, ns, name.to_owned())).copied()
    }

    /// Look up an item by namespace and spelling.
    #[must_use]
    pub fn lookup(&self, ns: Ns, name: &str) -> Option<ResolvedRef<'a>> {
        self.items.get(&(ns, name.into())).copied()
    }

    /// Whether `module` may reference `(ns, name)`: it declares the item, or a direct selective
    /// import of the module brings the `pub` item into scope.
    #[must_use]
    pub fn in_scope(&self, module: &str, ns: Ns, name: &str) -> bool {
        self.in_module(module, ns, name).is_some()
            || self
                .imports
                .get(module)
                .is_some_and(|scope| scope.contains(&(ns, name.to_owned())))
    }
}

pub(super) fn item_span(item: &TopItem) -> Span {
    match item {
        TopItem::Import { span, .. }
        | TopItem::Const { span, .. }
        | TopItem::TapesGroup { span, .. }
        | TopItem::TokensGroup { span, .. } => *span,
        TopItem::Enum(d) => d.span,
        TopItem::Struct(d) => d.span,
        TopItem::Machine(d) => d.span,
        TopItem::Fn(d) => d.span,
        TopItem::Query(d) => d.span,
        TopItem::Law(d) => d.span,
        TopItem::Grammar(d) => d.span,
        TopItem::Mapping(d) => d.span,
        TopItem::Effect(d) | TopItem::Abi(d) => d.span,
        TopItem::LawGroup(d) => d.span,
        TopItem::UseLawGroup(d) => d.span,
        TopItem::Relation(d) => d.span,
        TopItem::Refinement(d) => d.span,
    }
}

/// Build a best-effort [`ResolvedIndex`] for a parsed [`Program`] (works even when some items
/// contain unrelated errors, for live IDE/LSP navigation).
#[must_use]
pub fn resolve_program_index(program: &Program) -> ResolvedIndex {
    let desugared = super::desugar::desugar_program(program).unwrap_or_else(|_| program.clone());
    let program = &desugared;
    let decls = Declarations::new(program);
    let mut table = NameTable {
        imports: module_imports(program),
        ..NameTable::default()
    };
    let owner = |id| program.modules.iter().find(|m| m.items.contains(&id));
    for (id, item) in program.items.iter().enumerate() {
        let Some(key) = decl_key(item) else { continue };
        let module = owner(id).map_or("main", |m| m.id.as_str());
        let span = item_span(item);
        table
            .index
            .decls
            .insert(key.clone(), (module.to_owned(), span));
        let entry = ResolvedRef {
            module,
            namespace: key.0,
            id,
        };
        for k in with_generated(&key) {
            table.by_module.insert((module, k.0, k.1.clone()), id);
            table.items.entry(k).or_insert(entry);
        }
    }
    let occurrences = std::cell::RefCell::new(Vec::new());
    let local_binders = std::cell::RefCell::new(BTreeMap::new());
    let context = |module| NameResolver {
        program,
        decls: &decls,
        table: &table,
        module,
        locals: BTreeMap::new(),
        const_params: BTreeSet::new(),
        occurrences: &occurrences,
        local_binders: &local_binders,
        strict: false,
    };
    for (id, item) in program.items.iter().enumerate() {
        let module = owner(id).map_or("main", |m| m.id.as_str());
        let _ = context(module).item(item);
    }
    let cx = context(program.modules.last().map_or("main", |m| m.id.as_str()));
    for t in &program.tests {
        let _ = cx.binds(&t.hook_binds);
        let _ = cx.expr(&t.body);
    }
    table.index.occurrences = occurrences.into_inner();
    table.index.local_binders = local_binders.into_inner();
    table.index
}

/// Kind of a `const` generic parameter, reserved among type names.
pub(crate) const NAT: &str = "Nat";

pub(crate) fn reserved_nat(span: Span) -> LangError {
    LangError::refusal(
        "duplicate-declaration",
        span,
        "`Nat` is the reserved kind of `const N: Nat` parameters and cannot name a declaration or a type parameter",
    )
}

/// Synthesized callable suffixes generated for every `grammar` declaration.
/// Shared as the single source of truth between name resolution and Core-IR dependency hashing.
pub(crate) const GRAMMAR_SUFFIXES: &[&str] = &[
    "_parse",
    "_parse_str",
    "_parse_bytes",
    "_parse_cst",
    "_parse_arena",
    "_unparse",
    "_unparse_bytes",
    "_unparse_cst",
    "_lex",
    "_highlight",
];

/// Synthesized callable suffixes generated for every `mapping` declaration.
pub(crate) const MAPPING_SUFFIXES: &[&str] = &["_encode", "_decode"];

#[doc(hidden)]
pub fn resolve<'a>(
    program: &'a Program,
    decls: &Declarations<'a>,
) -> Result<NameTable<'a>, LangError> {
    let mut table = NameTable {
        imports: module_imports(program),
        ..NameTable::default()
    };
    let mut callables = BTreeSet::new();
    let mut type_like = BTreeSet::new();
    let owner = |id| program.modules.iter().find(|m| m.items.contains(&id));
    for (id, item) in program.items.iter().enumerate() {
        let Some(key) = decl_key(item) else { continue };
        let module = owner(id).map_or("main", |m| m.id.as_str());
        table
            .index
            .decls
            .insert(key.clone(), (module.to_owned(), item_span(item)));
        let entry = ResolvedRef {
            module,
            namespace: key.0,
            id,
        };
        for k in with_generated(&key) {
            table.by_module.insert((module, k.0, k.1.clone()), id);
            if k.1.starts_with(super::core_ir::SYNTH_TOOL_FN_PREFIX) {
                return Err(LangError::refusal(
                    "reserved-tool-prefix",
                    item_span(item),
                    format!(
                        "declaration `{}` uses the reserved `{}` prefix",
                        k.1,
                        super::core_ir::SYNTH_TOOL_FN_PREFIX
                    ),
                ));
            }
            if k.1 == "SyntaxArena"
                && matches!(k.0, Ns::Type | Ns::Machine | Ns::Effect | Ns::Abi)
            {
                return Err(LangError::refusal(
                    "reserved-builtin-type",
                    item_span(item),
                    "`SyntaxArena` is a reserved built-in type and cannot be redeclared",
                ));
            }
            if k.1 == NAT && matches!(k.0, Ns::Type | Ns::Machine | Ns::Effect | Ns::Abi) {
                return Err(reserved_nat(item_span(item)));
            }
            if k.1 == SPAN_OF
                || k.1 == UNDEF
                || (k.0 == Ns::Constant && decls.generated.contains_key(&k.1))
                || (matches!(k.0, Ns::Value | Ns::Query | Ns::Law | Ns::Relation)
                    && !callables.insert(k.1.clone()))
                || (matches!(k.0, Ns::Type | Ns::Machine | Ns::Effect | Ns::Abi)
                    && !type_like.insert(k.1.clone()))
                || table.items.insert(k.clone(), entry).is_some()
            {
                return Err(LangError::refusal(
                    "duplicate-declaration",
                    item_span(item),
                    format!("duplicate {:?} declaration `{}` in {module}", k.0, k.1),
                ));
            }
        }
    }
    let occurrences = std::cell::RefCell::new(Vec::new());
    let local_binders = std::cell::RefCell::new(BTreeMap::new());
    let context = |module| NameResolver {
        program,
        decls,
        table: &table,
        module,
        locals: BTreeMap::new(),
        const_params: BTreeSet::new(),
        occurrences: &occurrences,
        local_binders: &local_binders,
        strict: true,
    };
    for (id, item) in program.items.iter().enumerate() {
        let module = owner(id).map_or("main", |m| m.id.as_str());
        context(module).item(item)?;
    }
    let cx = context(program.modules.last().map_or("main", |m| m.id.as_str()));
    for t in &program.tests {
        cx.binds(&t.hook_binds)?;
        cx.expr(&t.body)?;
    }
    table.index.occurrences = occurrences.into_inner();
    table.index.local_binders = local_binders.into_inner();
    Ok(table)
}

#[derive(Clone)]
struct NameResolver<'a, 'o> {
    program: &'a Program,
    decls: &'a Declarations<'a>,
    table: &'a NameTable<'a>,
    module: &'a str,
    locals: BTreeMap<String, Span>,
    /// Const `Nat` parameters in scope, which are also in `locals` and which no binder may reuse.
    const_params: BTreeSet<String>,
    occurrences: &'o std::cell::RefCell<Vec<ResolvedOccurrence>>,
    local_binders: &'o std::cell::RefCell<LocalBinders>,
    strict: bool,
}

impl NameResolver<'_, '_> {
    /// Adds a value binder, which must not reuse the name of a const parameter in scope.
    fn bind_name(&mut self, name: &str, span: Span) -> Result<(), LangError> {
        self.check_binder(name, span)?;
        self.locals.insert(name.to_owned(), span);
        Ok(())
    }

    fn check_binder(&self, name: &str, span: Span) -> Result<(), LangError> {
        if self.strict && self.const_params.contains(name) {
            return Err(LangError::refusal(
                "duplicate-declaration",
                span,
                format!("`{name}` is already declared as a const parameter; rename the binding"),
            ));
        }
        Ok(())
    }

    /// Makes the const `Nat` parameters of a declaration readable as values.
    fn enter_const_params(&mut self, params: &[GenericParam]) {
        for p in params {
            if let GenericParam::ConstNat { name, span, .. } = p {
                self.locals.insert(name.clone(), *span);
                self.const_params.insert(name.clone());
            }
        }
    }

    fn record_kind(&self, span: Span, kind: OccurrenceKind, target: ResolvedTarget) {
        if span.end > span.start {
            self.occurrences.borrow_mut().push(ResolvedOccurrence {
                module: self.module.to_owned(),
                span,
                target,
                kind,
            });
        }
    }

    fn record_binders(&self, name: &str, def_span: Span, sites: Vec<LocalBinderSite>) {
        if def_span.end > def_span.start {
            self.local_binders.borrow_mut().insert(
                (
                    self.module.to_owned(),
                    name.to_owned(),
                    def_span.start,
                    def_span.end,
                ),
                (def_span, sites),
            );
        }
    }

    fn machine_header(
        &mut self,
        hooks: &[String],
        emits: Option<&TypeExpr>,
        span: Span,
    ) -> Result<(), LangError> {
        for h in hooks {
            self.visible(h, span, &[Ns::Effect])?;
        }
        if let Some(t) = emits {
            self.ty(t, span)?;
        }
        Ok(())
    }

    fn grammar(&self, items: &[super::ast::GrammarItemDecl]) -> Result<(), LangError> {
        use super::ast::{GrammarItemDecl, GrammarRhs};
        for item in items {
            match item {
                GrammarItemDecl::InlineToken(t) => {
                    if let Some(ty) = &t.ty {
                        self.ty(ty, t.span)?;
                    }
                }
                GrammarItemDecl::NonTermBlock {
                    ast_ty,
                    items,
                    params,
                    span,
                    ..
                } => {
                    self.visible(ast_ty, *span, &[Ns::Type])?;
                    let mut inner = self.clone();
                    inner.params(params)?;
                    inner.grammar(items)?;
                }
                GrammarItemDecl::Rule {
                    items,
                    rhs,
                    guard,
                    span,
                } => {
                    use super::ast::GrammarItem;
                    let mut inner = self.clone();
                    for sym in items {
                        match sym {
                            GrammarItem::Lit(_) => {}
                            GrammarItem::TokCap { var, .. } | GrammarItem::NonTerm(var) => {
                                inner.bind_name(var, *span)?;
                            }
                            GrammarItem::TokVariant {
                                enum_name, vars, ..
                            } => {
                                self.visible(enum_name, *span, &[Ns::Type])?;
                                for v in vars {
                                    inner.bind_name(v, *span)?;
                                }
                            }
                            GrammarItem::ByteRead { var, len_expr, .. } => {
                                inner.opt(len_expr.as_deref())?;
                                inner.bind_name(var, *span)?;
                            }
                            GrammarItem::TypedNonTerm {
                                var, nonterm, args, ..
                            } => {
                                self.visible(nonterm, *span, &[Ns::Mapping])?;
                                inner.all(args)?;
                                inner.bind_name(var, *span)?;
                            }
                        }
                    }
                    if let GrammarRhs::Ctor { enum_name, .. }
                    | GrammarRhs::UnitCtor { enum_name, .. } = rhs
                    {
                        self.visible(enum_name, *span, &[Ns::Type, Ns::Machine])?;
                    }
                    inner.opt(guard.as_deref())?;
                }
                GrammarItemDecl::Precedence { levels, span } => {
                    for level in levels {
                        for (n, _) in &level.ctors {
                            self.visible(n, *span, &[Ns::Type])?;
                        }
                    }
                }
                GrammarItemDecl::Format { .. } => {}
            }
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive traversal over every top-level item"
    )]
    fn item(&mut self, item: &TopItem) -> Result<(), LangError> {
        match item {
            TopItem::Const {
                value, ty, span, ..
            } => {
                self.ty(ty, *span)?;
                self.expr(value)?;
            }
            TopItem::Struct(s) => {
                self.generic_params(&s.generic_params)?;
                for f in &s.fields {
                    self.ty_kind(&f.ty, f.span, OccurrenceKind::TypeOnBinderSpan)?;
                }
            }
            TopItem::Enum(e) => {
                self.generic_params(&e.generic_params)?;
                self.variants(&e.variants)?;
            }
            TopItem::Mapping(m) => {
                self.ty(&m.src_ty, m.span)?;
                self.ty(&m.dst_ty, m.span)?;
                for arm in &m.arms {
                    self.pattern(&arm.lhs)?;
                    self.pattern(&arm.rhs)?;
                }
            }
            TopItem::Fn(f) => {
                self.generic_params(&f.generic_params)?;
                self.enter_const_params(&f.generic_params);
                self.params(&f.params)?;
                self.ty(&f.ret_ty, f.span)?;
                self.opt(f.requires.as_ref())?;
                self.opt(f.decreases.as_ref())?;
                self.expr(&f.body)?;
            }
            TopItem::Machine(m) => {
                self.generic_params(&m.generic_params)?;
                self.enter_const_params(&m.generic_params);
                for iface in &m.ifaces {
                    self.abi_ref(iface, m.span)?;
                }
                self.machine_header(&m.hooks, m.emits.as_ref(), m.span)?;
                for (owner, tape) in self.decls.tapes.keys() {
                    if *owner == m.name {
                        self.bind_name(tape, m.span)?;
                    }
                }
                for item in &m.items {
                    if let MachineItem::Tapes(ts, _) = item {
                        self.tapes(ts)?;
                    }
                }
                for mi in &m.items {
                    match mi {
                        MachineItem::Rule(r) => self.clone().rule(r)?,
                        MachineItem::States(vs, _) => self.variants(vs)?,
                        MachineItem::Tapes(..) => {}
                    }
                }
            }
            TopItem::Law(l) => self.law(l)?,
            TopItem::Query(q) => {
                self.params(&q.params)?;
                self.ty(&q.ret_ty, q.span)?;
                self.expr(&q.body)?;
            }
            TopItem::TapesGroup { decls, .. } => self.tapes(decls)?,
            TopItem::Grammar(g) => {
                if !matches!(g.source.as_str(), "Str" | "Bytes") {
                    self.visible(&g.source, g.span, &[Ns::Tokens, Ns::Machine])?;
                }
                self.visible(&g.ast_ty, g.span, &[Ns::Type])?;
                self.grammar(&g.items)?;
            }
            TopItem::Effect(h) => {
                self.generic_params(&h.generic_params)?;
                self.enter_const_params(&h.generic_params);
                for l in &h.laws {
                    self.clone().law(l)?;
                }
                for f in &h.fns {
                    self.clone().params(&f.params)?;
                    self.ty(&f.ret_ty, f.span)?;
                }
            }
            TopItem::TokensGroup { entries, .. } => self.token_entries(entries)?,
            TopItem::Abi(_)
            | TopItem::LawGroup(_)
            | TopItem::Relation(_)
            | TopItem::Refinement(_) => self.v2_item(item)?,
            TopItem::Import {
                package,
                module,
                names,
                span,
                ..
            } => {
                let target_id = qualified_module_id(self.module, package.as_deref(), module);
                if let Some(target) = self.program.modules.iter().find(|t| t.id == target_id) {
                    for imp_name in names {
                        let matching: Vec<(Ns, usize)> = target
                            .exports
                            .iter()
                            .filter(|(_, n)| n == imp_name)
                            .filter_map(|(ns, n)| {
                                self.table.in_module(&target_id, *ns, n).map(|id| (*ns, id))
                            })
                            .collect();
                        let kind = if matching.len() > 1 {
                            OccurrenceKind::AmbiguousImportItem
                        } else {
                            OccurrenceKind::ImportItem
                        };
                        for (_ns, id) in matching {
                            if let Some(target_item) = self.program.items.get(id)
                                && let Some((decl_ns, decl_name)) = decl_key(target_item)
                            {
                                self.record_kind(
                                    *span,
                                    kind,
                                    ResolvedTarget::Decl {
                                        module: target_id.clone(),
                                        namespace: decl_ns,
                                        name: decl_name,
                                        def_span: item_span(target_item),
                                    },
                                );
                            }
                        }
                    }
                }
            }
            TopItem::UseLawGroup(_) => {}
        }
        Ok(())
    }

    /// Resolves the v2 `abi`, `law_group`, `relation` and `refinement` declarations.
    fn v2_item(&mut self, item: &TopItem) -> Result<(), LangError> {
        match item {
            TopItem::Abi(h) => {
                self.generic_params(&h.generic_params)?;
                for l in &h.laws {
                    self.clone().law(l)?;
                }
                for f in &h.fns {
                    self.clone().params(&f.params)?;
                    self.ty(&f.ret_ty, f.span)?;
                }
                for r in &h.rules {
                    self.clone().params(&r.params)?;
                    if let Some(t) = &r.ret_ty {
                        self.ty(t, r.span)?;
                    }
                }
            }
            TopItem::LawGroup(g) => {
                for l in &g.laws {
                    self.clone().law(l)?;
                }
            }
            TopItem::Relation(r) => self.params(&r.params)?,
            TopItem::Refinement(r) => {
                self.generic_params(&r.generic_params)?;
                self.ty(&r.impl_ty, r.span)?;
                self.ty(&r.spec_ty, r.span)?;
                match &r.map_expr {
                    Some(Expr::Var(name, span)) => {
                        self.visible(name, *span, &[Ns::Relation, Ns::Value])?;
                    }
                    Some(e) => self.expr(e)?,
                    None => {}
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn token_entries(&self, entries: &[super::ast::TokenGroupEntry]) -> Result<(), LangError> {
        for entry in entries {
            match entry {
                super::ast::TokenGroupEntry::Spread { group, span } => {
                    self.visible(group, *span, &[Ns::Tokens])?;
                }
                super::ast::TokenGroupEntry::Token(t) => {
                    if let Some(ty) = &t.ty {
                        self.ty(ty, t.span)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// Resolves the bounds of declaration generic parameters.
    fn generic_params(&self, params: &[GenericParam]) -> Result<(), LangError> {
        for p in params {
            match p {
                GenericParam::Type {
                    abi_bound: Some(bound),
                    span,
                    ..
                } => self.abi_ref(bound, *span)?,
                GenericParam::RefBound {
                    impl_ty,
                    spec_ty,
                    span,
                    ..
                } => {
                    self.ty(impl_ty, *span)?;
                    self.ty(spec_ty, *span)?;
                }
                GenericParam::Type {
                    abi_bound: None, ..
                }
                | GenericParam::ConstNat { .. } => {}
            }
        }
        Ok(())
    }

    /// Resolves an `abi` reference `Abi<args>` in a machine header or generic bound.
    fn abi_ref(&self, abi: &TypeExpr, span: Span) -> Result<(), LangError> {
        if let TypeExpr::Named(name, args) = abi {
            self.visible(name, span, &[Ns::Abi, Ns::Type, Ns::Machine, Ns::Effect])?;
            args.iter().try_for_each(|a| self.ty(a, span))
        } else {
            self.ty(abi, span)
        }
    }

    /// A law over the steps or runs of a generic machine ranges over the parameters of the machine.
    fn enter_machine_params(&mut self, machine: &str) {
        if let Some(params) = self.decls.machine_generics.get(machine).copied() {
            self.enter_const_params(params);
        }
    }

    fn law(&mut self, l: &super::ast::LawDecl) -> Result<(), LangError> {
        match &l.body {
            LawBody::ForallVal { params, body } => {
                self.params(params)?;
                self.expr(body)?;
            }
            LawBody::Expr(e) => self.expr(e)?,
            LawBody::Steps {
                machine,
                explicit_type_args,
                body,
                s1,
                s2,
                ..
            } => {
                self.visible(machine, l.span, &[Ns::Machine])?;
                self.type_args(explicit_type_args, l.span)?;
                self.enter_machine_params(machine);
                for v in [s1, s2] {
                    self.bind_name(v, l.span)?;
                }
                self.expr(body)?;
            }
            LawBody::Runs {
                machine,
                explicit_type_args,
                body,
                first,
                mid,
                last,
                ..
            } => {
                self.visible(machine, l.span, &[Ns::Machine])?;
                self.type_args(explicit_type_args, l.span)?;
                self.enter_machine_params(machine);
                for v in [first, last].into_iter().chain(mid) {
                    self.bind_name(v, l.span)?;
                }
                self.expr(body)?;
            }
        }
        Ok(())
    }

    /// Names absent from every loaded module fall through to the typechecker (prelude
    /// namespaces, `span_of`, unknown names); names declared in some module must be in the
    /// current module's scope.
    fn visible(&self, name: &str, span: Span, spaces: &[Ns]) -> Result<(), LangError> {
        self.visible_kind(name, span, spaces, OccurrenceKind::General)
    }

    fn visible_kind(
        &self,
        name: &str,
        span: Span,
        spaces: &[Ns],
        kind: OccurrenceKind,
    ) -> Result<(), LangError> {
        let scoped = spaces.iter().find_map(|&ns| {
            self.table
                .lookup(ns, name)
                .filter(|_| self.table.in_scope(self.module, ns, name))
        });
        let found = scoped.or_else(|| spaces.iter().find_map(|&ns| self.table.lookup(ns, name)));
        if let Some(r) = found {
            if self.strict && scoped.is_none() {
                return Err(private(name, r.module, span));
            }
            if let Some(item) = self.program.items.get(r.id)
                && let Some((decl_ns, decl_name)) = decl_key(item)
            {
                self.record_kind(
                    span,
                    kind,
                    ResolvedTarget::Decl {
                        module: r.module.to_owned(),
                        namespace: decl_ns,
                        name: decl_name,
                        def_span: item_span(item),
                    },
                );
            }
        }
        Ok(())
    }

    fn local(&self, name: &str, span: Span) -> Result<(), LangError> {
        self.local_kind(name, span, OccurrenceKind::General)
    }

    fn local_kind(&self, name: &str, span: Span, kind: OccurrenceKind) -> Result<(), LangError> {
        if let Some(&def_span) = self.locals.get(name) {
            self.record_kind(
                span,
                kind,
                ResolvedTarget::Local {
                    name: name.to_owned(),
                    def_span,
                },
            );
            Ok(())
        } else {
            if self.table.lookup(Ns::Constant, name).is_none() {
                if self.strict {
                    return Err(LangError::refusal(
                        "unresolved-name",
                        span,
                        format!("unknown variable `{name}`"),
                    ));
                }
                return Ok(());
            }
            self.visible_kind(name, span, &[Ns::Constant], kind)
        }
    }

    fn field_inits(&self, fields: &[(String, Expr)]) -> Result<(), LangError> {
        for (fname, expr) in fields {
            if let Expr::Var(vname, vsp) = expr
                && vname == fname
            {
                self.local_kind(vname, *vsp, OccurrenceKind::FieldInitSameName)?;
            } else {
                self.expr(expr)?;
            }
        }
        Ok(())
    }

    fn type_args(&self, args: &[TypeExpr], span: Span) -> Result<(), LangError> {
        args.iter().try_for_each(|t| self.ty(t, span))
    }

    fn ty(&self, ty: &TypeExpr, span: Span) -> Result<(), LangError> {
        self.ty_kind(ty, span, OccurrenceKind::General)
    }

    fn ty_kind(&self, ty: &TypeExpr, span: Span, kind: OccurrenceKind) -> Result<(), LangError> {
        match ty {
            TypeExpr::Trace(t) | TypeExpr::Pool(t) => {
                if let TypeExpr::Named(n, _) = t.as_ref() {
                    self.visible_kind(n, span, &[Ns::Machine], kind)
                } else {
                    self.ty_kind(t, span, kind)
                }
            }
            TypeExpr::Named(n, args) => {
                self.visible_kind(
                    n,
                    span,
                    if self.decls.records.contains_key(n.as_str())
                        || self.decls.params.contains_key(n.as_str())
                    {
                        &[Ns::Type]
                    } else if self.decls.effects.contains_key(n.as_str()) {
                        &[Ns::Effect]
                    } else if self.decls.abis.contains_key(n.as_str()) {
                        &[Ns::Abi]
                    } else {
                        &[Ns::Machine]
                    },
                    kind,
                )?;
                args.iter().try_for_each(|a| self.ty_kind(a, span, kind))
            }
            TypeExpr::List(t)
            | TypeExpr::Option(t)
            | TypeExpr::Set(t)
            | TypeExpr::MachineStates(t, _) => self.ty_kind(t, span, kind),
            TypeExpr::Result(a, b) | TypeExpr::Tuple(a, b, ..) | TypeExpr::Map(a, b) => {
                self.ty_kind(a, span, kind)?;
                self.ty_kind(b, span, kind)
            }
            // Const parameter names are declaration-local generic binders, not module-level
            // declarations, so there is nothing to resolve across modules.
            TypeExpr::ConstNat(_)
            | TypeExpr::Bool
            | TypeExpr::U8
            | TypeExpr::U16
            | TypeExpr::U32
            | TypeExpr::U64
            | TypeExpr::U256
            | TypeExpr::F32
            | TypeExpr::F64
            | TypeExpr::I64
            | TypeExpr::Int
            | TypeExpr::Unit
            | TypeExpr::Str
            | TypeExpr::Bytes => Ok(()),
        }
    }

    fn variants(&self, variants: &[VariantDecl]) -> Result<(), LangError> {
        for v in variants {
            match &v.kind {
                VariantKind::Unit => {}
                VariantKind::Tuple(ts) => {
                    for t in ts {
                        self.ty_kind(t, v.span, OccurrenceKind::TupleVariantPayload)?;
                    }
                }
                VariantKind::Struct(fs) => {
                    for f in fs {
                        self.ty_kind(&f.ty, f.span, OccurrenceKind::TypeOnBinderSpan)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn tapes(&mut self, tapes: &[TapeDecl]) -> Result<(), LangError> {
        for t in tapes {
            if let TapeDecl::Spread { group, span } = t {
                self.visible(group, *span, &[Ns::Tapes])?;
                if let Some(ts) = self.decls.groups.get(group.as_str()) {
                    for f in *ts {
                        if let TapeDecl::Field {
                            name, span: fsp, ..
                        } = f
                        {
                            self.bind_name(name, *fsp)?;
                        }
                    }
                }
            }
            if let TapeDecl::Field { name, ty, span, .. } = t {
                self.ty(ty, *span)?;
                self.bind_name(name, *span)?;
            }
        }
        Ok(())
    }

    fn params(&mut self, params: &[Param]) -> Result<(), LangError> {
        for p in params {
            self.ty_kind(&p.ty, p.span, OccurrenceKind::TypeOnBinderSpan)?;
            self.bind_name(&p.name, p.span)?;
            self.record_binders(
                &p.name,
                p.span,
                vec![LocalBinderSite {
                    span: p.span,
                    is_field_shorthand: false,
                }],
            );
        }
        Ok(())
    }

    fn pattern(&self, pat: &Pat) -> Result<Vec<(String, Vec<LocalBinderSite>)>, LangError> {
        let mut names = Vec::new();
        super::usefulness::collect_binders(pat, &mut names, &mut false, &|p| match p {
            Pat::Ctor {
                enum_name, span, ..
            }
            | Pat::CtorStruct {
                enum_name, span, ..
            }
            | Pat::Struct {
                name: Some(enum_name),
                span,
                ..
            } => self.visible_kind(
                enum_name,
                *span,
                &[Ns::Type, Ns::Machine],
                OccurrenceKind::LeadingTypeOrNs,
            ),
            Pat::Struct { name: None, .. }
            | Pat::At(..)
            | Pat::Bits(..)
            | Pat::Or(..)
            | Pat::Bool(..)
            | Pat::Int(..)
            | Pat::BigInt(..)
            | Pat::Float(..)
            | Pat::Neg(..)
            | Pat::TupleList(..)
            | Pat::Str(..)
            | Pat::Var(..)
            | Pat::Wild(..)
            | Pat::Tuple(..)
            | Pat::Some(..)
            | Pat::None(..)
            | Pat::Ok(..)
            | Pat::Err(..)
            | Pat::ListCons { .. }
            | Pat::ListSingle(..)
            | Pat::ListEmpty(..) => Ok(()),
        })?;
        let mut sites: BTreeMap<String, Vec<LocalBinderSite>> = BTreeMap::new();
        collect_all_pat_binders(pat, &mut sites);
        let mut seen_names = BTreeSet::new();
        names
            .into_iter()
            .filter(|n| seen_names.insert(n.clone()))
            .map(|n| {
                let s = sites.remove(&n).unwrap_or_default();
                self.check_binder(&n, s.first().map_or_else(Span::default, |s| s.span))?;
                Ok((n, s))
            })
            .collect()
    }
    fn bind(&mut self, pat: &Pat) -> Result<(), LangError> {
        for (name, sites) in self.pattern(pat)? {
            let def_span = sites.first().map_or_else(Span::default, |s| s.span);
            self.locals.insert(name.clone(), def_span);
            if !sites.is_empty() {
                self.record_binders(&name, def_span, sites);
            }
        }
        Ok(())
    }
    fn state_pat(&mut self, p: &StatePat, span: Span) -> Result<(), LangError> {
        match p {
            StatePat::Unit(_) => Ok(()),
            StatePat::Tuple(_, ps) => ps.iter().try_for_each(|pat| self.bind(pat)),
            StatePat::Struct(_, fields) => self.bind(&Pat::Struct {
                name: None,
                fields: fields.clone(),
                span,
            }),
        }
    }

    fn opt(&self, e: Option<&Expr>) -> Result<(), LangError> {
        e.map_or(Ok(()), |e| self.expr(e))
    }

    fn all<'e>(&self, es: impl IntoIterator<Item = &'e Expr>) -> Result<(), LangError> {
        es.into_iter().try_for_each(|e| self.expr(e))
    }

    fn binds(&self, hbs: &[HookBind]) -> Result<(), LangError> {
        for hb in hbs {
            self.visible(&hb.hook, hb.span, &[Ns::Effect])?;
            self.all(&hb.args)?;
            self.expr(&hb.result)?;
        }
        Ok(())
    }

    fn state_expr(&self, se: &StateExpr) -> Result<(), LangError> {
        match se {
            StateExpr::Unit(_) => Ok(()),
            StateExpr::Tuple(_, es) => self.all(es),
            StateExpr::Struct(_, fs) => self.field_inits(fs),
            StateExpr::Match { scrutinee, arms } => {
                self.expr(scrutinee)?;
                for (p, st) in arms {
                    let mut arm = self.clone();
                    arm.bind(p)?;
                    arm.state_expr(st)?;
                }
                Ok(())
            }
            StateExpr::If {
                cond,
                then_st,
                else_st,
            } => {
                self.expr(cond)?;
                self.state_expr(then_st)?;
                self.state_expr(else_st)
            }
        }
    }

    /// Resolve an else arm in the scope of the rule's left-hand side plus the earlier clauses.
    fn else_arm(&mut self, arm: &crate::lang::ast::ElseArm) -> Result<(), LangError> {
        use crate::lang::ast::ElseItem;
        for item in &arm.items {
            match item {
                ElseItem::Let(p, e, _) => {
                    self.expr(e)?;
                    self.bind(p)?;
                }
                ElseItem::Emit(e, _) | ElseItem::Update(_, e, _) => self.expr(e)?,
                ElseItem::Goto(st, _) => self.state_expr(st)?,
            }
        }
        Ok(())
    }

    fn rule(&mut self, r: &RuleDecl) -> Result<(), LangError> {
        if r.ret_expr.is_none()
            && let Some((target, span)) = &r.delegate
        {
            self.visible(target, *span, &[Ns::Value, Ns::Query, Ns::Mapping, Ns::Grammar])?;
        }
        if r.delegate.is_none()
            && !r.infer_ret_ty
            && let Some(ty) = &r.ret_ty
        {
            self.ty(ty, r.span)?;
        }
        for (name, ty) in r.input.iter().chain(&r.extra_inputs) {
            if r.delegate.is_none() {
                self.ty(ty, r.span)?;
            }
            self.bind_name(name, r.span)?;
        }
        if let Some(st) = &r.state_trans {
            self.state_pat(&st.from, st.span)?;
        }
        for d in &r.diffs {
            self.bind(&d.pat)?;
        }
        for wc in &r.where_clauses {
            match wc {
                WhereClause::Let(p, e, _) => {
                    self.expr(e)?;
                    self.bind(p)?;
                }
                WhereClause::Requires(e, _) | WhereClause::Emit(e, _) => {
                    self.expr(e)?;
                }
                WhereClause::RequiresElse(e, arm, _) => {
                    self.expr(e)?;
                    self.clone().else_arm(arm)?;
                }
                WhereClause::LetElse(p, e, arm, _) => {
                    self.expr(e)?;
                    self.clone().else_arm(arm)?;
                    self.bind(p)?;
                }
            }
        }
        for d in &r.diffs {
            self.opt(d.after.as_ref())?;
        }
        self.opt(r.ret_expr.as_ref())?;
        if let Some(st) = &r.state_trans {
            self.state_expr(&st.to)?;
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_lines,
        clippy::large_stack_frames,
        reason = "exhaustive traversal over every `Expr` variant without a wildcard arm"
    )]
    fn expr(&self, e: &Expr) -> Result<(), LangError> {
        self.type_args(e.explicit_type_args(), e.span())?;
        match e {
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.expr(scrutinee)?;

                for (p, b) in arms {
                    let mut arm = self.clone();
                    arm.bind(p)?;
                    arm.expr(b)?;
                }
                Ok(())
            }
            Expr::Pipe { lhs: a, rhs: b, .. }
            | Expr::Tuple(a, b, _, _)
            | Expr::Binary { lhs: a, rhs: b, .. }
            | Expr::ListCons {
                head: a, tail: b, ..
            } => {
                self.expr(a)?;
                self.expr(b)
            }
            Expr::TupleList(es, _) => es.iter().try_for_each(|x| self.expr(x)),
            Expr::Let {
                pat,
                ty,
                value,
                body,
                span,
            } => {
                if let Some(ty) = ty {
                    self.ty(ty, *span)?;
                }
                self.expr(value)?;
                let mut sub = self.clone();
                sub.bind(pat)?;
                sub.expr(body)
            }
            Expr::IsPat { pat, expr, .. } => {
                self.pattern(pat)?;

                self.expr(expr)
            }
            Expr::Lambda { params, body, .. } => {
                let mut sub = self.clone();
                for p in params {
                    sub.bind(p)?;
                }
                sub.expr(body)
            }
            Expr::ListFold {
                list: a,
                init: b,
                body,
                acc_var,
                acc_span,
                elem_var,
                elem_span,
                explicit_type_args: _,
                span: _,
            } => {
                let mut sub = self.clone();
                sub.bind_name(acc_var, *acc_span)?;
                sub.bind_name(elem_var, *elem_span)?;
                sub.record_binders(
                    acc_var,
                    *acc_span,
                    vec![LocalBinderSite {
                        span: *acc_span,
                        is_field_shorthand: false,
                    }],
                );
                sub.record_binders(
                    elem_var,
                    *elem_span,
                    vec![LocalBinderSite {
                        span: *elem_span,
                        is_field_shorthand: false,
                    }],
                );
                sub.expr(body)?;
                self.expr(a)?;
                self.expr(b)
            }
            Expr::Forall {
                var,
                list_id,
                pred,
                span,
            }
            | Expr::Exists {
                var,
                list_id,
                pred,
                span,
            } => {
                self.local(list_id, *span)?;
                let mut sub = self.clone();
                sub.bind_name(var, *span)?;
                sub.expr(pred)
            }
            Expr::Some(a, _)
            | Expr::Ok(a, _)
            | Expr::Err(a, _)
            | Expr::Field { base: a, .. }
            | Expr::Try(a, _)
            | Expr::Unary { expr: a, .. }
            | Expr::Discard(a, _) => self.expr(a),
            Expr::If {
                cond: a,
                then_br: b,
                else_br: c,
                ..
            } => {
                self.expr(a)?;
                self.expr(b)?;
                self.expr(c)
            }
            Expr::TemporalMatch {
                trace,
                s1,
                mid,
                s2,
                clauses,
                then_br,
                else_br,
                span,
            } => {
                self.expr(trace)?;
                let mut sub = self.clone();
                for v in [s1, mid, s2] {
                    sub.bind_name(v, *span)?;
                }
                for c in clauses {
                    match c {
                        QueryClause::Requires(e, _) => sub.expr(e)?,
                        QueryClause::RequiresForall {
                            var,
                            list_id,
                            pred,
                            span,
                        } => {
                            sub.local(list_id, *span)?;
                            let mut inner = sub.clone();
                            inner.bind_name(var, *span)?;
                            inner.expr(pred)?;
                        }
                        QueryClause::Let(p, e, _) => {
                            sub.expr(e)?;
                            sub.bind(p)?;
                        }
                    }
                }
                sub.expr(then_br)?;
                self.expr(else_br)
            }
            Expr::MachineInit {
                fields,
                hook_binds,
                machine,
                span,
                ..
            } => {
                self.visible_kind(
                    machine,
                    *span,
                    &[Ns::Machine],
                    OccurrenceKind::LeadingTypeOrNs,
                )?;
                self.field_inits(fields)?;
                self.binds(hook_binds)
            }
            Expr::MachineRun {
                fields,
                handle_arms,
                hook_binds,
                machine,
                span,
                ..
            } => {
                self.visible_kind(
                    machine,
                    *span,
                    &[Ns::Machine],
                    OccurrenceKind::LeadingTypeOrNs,
                )?;
                self.field_inits(fields)?;
                for h in handle_arms {
                    let mut sub = self.clone();
                    sub.state_pat(&h.state_pat, h.span)?;
                    sub.expr(&h.arg)?;
                }
                self.binds(hook_binds)
            }
            Expr::QualCall {
                ns, op, args, span, ..
            } => {
                if self
                    .decls
                    .effects
                    .get(ns.as_str())
                    .is_some_and(|h| h.fns.iter().any(|f| f.name == *op))
                {
                    self.visible_kind(ns, *span, &[Ns::Effect], OccurrenceKind::LeadingTypeOrNs)?;
                } else {
                    self.visible_kind(
                        ns,
                        *span,
                        &[Ns::Type, Ns::Machine, Ns::Effect],
                        OccurrenceKind::LeadingTypeOrNs,
                    )?;
                }
                self.all(args.iter().flatten())
            }
            Expr::Call {
                callee, args, span, ..
            } => {
                let spaces: &[Ns] = if self.decls.functions.contains_key(callee.as_str()) {
                    &[Ns::Value]
                } else if self.decls.queries.contains_key(callee.as_str()) {
                    &[Ns::Query]
                } else if self.decls.relations.contains_key(callee.as_str()) {
                    &[Ns::Relation]
                } else {
                    &[Ns::Value, Ns::Law]
                };
                self.visible_kind(callee, *span, spaces, OccurrenceKind::CallCallee)?;
                self.all(args)
            }
            Expr::MethodCall { base, args, .. } => {
                self.expr(base)?;
                self.all(args)
            }
            Expr::HandleEffect {
                expr: inner,
                handlers,
                span,
            } => {
                self.expr(inner)?;
                for (effect, h) in handlers {
                    self.visible(effect, *span, &[Ns::Effect])?;
                    self.expr(h)?;
                }
                Ok(())
            }
            Expr::CtorStruct {
                enum_name,
                fields,
                span,
                ..
            } => {
                self.visible_kind(
                    enum_name,
                    *span,
                    &[Ns::Type, Ns::Machine],
                    OccurrenceKind::LeadingTypeOrNs,
                )?;
                self.field_inits(fields)
            }
            Expr::StructLit {
                name,
                base,
                fields,
                span,
                ..
            } => {
                self.visible_kind(name, *span, &[Ns::Type], OccurrenceKind::LeadingTypeOrNs)?;
                self.opt(base.as_deref())?;
                self.field_inits(fields)
            }
            Expr::List(es, _) => self.all(es),
            Expr::Assert { cond, rest, .. } => {
                self.expr(cond)?;
                self.opt(rest.as_deref())
            }
            Expr::Unit(_)
            | Expr::Int(_, _)
            | Expr::BigInt(_, _)
            | Expr::Float(_, _)
            | Expr::Bool(_, _)
            | Expr::Str(_, _)
            | Expr::None(_) => Ok(()),
            Expr::Var(name, span) => self.local(name, *span),
        }
    }
}

fn collect_all_pat_binders(pat: &Pat, out: &mut BTreeMap<String, Vec<LocalBinderSite>>) {
    match pat {
        Pat::Var(n, sp) => {
            out.entry(n.clone()).or_default().push(LocalBinderSite {
                span: *sp,
                is_field_shorthand: false,
            });
        }
        Pat::At(n, inner, sp) => {
            out.entry(n.clone()).or_default().push(LocalBinderSite {
                span: *sp,
                is_field_shorthand: false,
            });
            collect_all_pat_binders(inner, out);
        }
        Pat::Or(a, b, _)
        | Pat::Tuple(a, b, _, _)
        | Pat::ListCons {
            head: a, tail: b, ..
        } => {
            collect_all_pat_binders(a, out);
            collect_all_pat_binders(b, out);
        }
        Pat::Some(inner, _)
        | Pat::Ok(inner, _)
        | Pat::Err(inner, _)
        | Pat::Neg(inner, _)
        | Pat::ListSingle(inner, _) => collect_all_pat_binders(inner, out),
        Pat::TupleList(args, _) | Pat::Ctor { args, .. } => {
            for a in args {
                collect_all_pat_binders(a, out);
            }
        }
        Pat::CtorStruct { fields, span, .. } | Pat::Struct { fields, span, .. } => {
            for f in fields {
                match f {
                    super::ast::FieldPat::Named(_, p) => collect_all_pat_binders(p, out),
                    super::ast::FieldPat::Shorthand(n) => {
                        out.entry(n.clone()).or_default().push(LocalBinderSite {
                            span: *span,
                            is_field_shorthand: true,
                        });
                    }
                    super::ast::FieldPat::Rest => {}
                }
            }
        }
        Pat::Bits(bfs, _) => {
            for bf in bfs {
                if let super::ast::BitField::Var { name, span, .. } = bf {
                    out.entry(name.clone()).or_default().push(LocalBinderSite {
                        span: *span,
                        is_field_shorthand: false,
                    });
                }
            }
        }
        Pat::Wild(_)
        | Pat::Int(..)
        | Pat::BigInt(..)
        | Pat::Float(..)
        | Pat::Bool(..)
        | Pat::Str(..)
        | Pat::None(_)
        | Pat::ListEmpty(_) => {}
    }
}

#[doc(hidden)]
pub fn collect_pat_spans(pat: &Pat, out: &mut BTreeMap<String, Span>) {
    match pat {
        Pat::Var(n, sp) => {
            out.entry(n.clone()).or_insert(*sp);
        }
        Pat::At(n, inner, sp) => {
            out.entry(n.clone()).or_insert(*sp);
            collect_pat_spans(inner, out);
        }
        Pat::Or(a, b, _)
        | Pat::Tuple(a, b, _, _)
        | Pat::ListCons {
            head: a, tail: b, ..
        } => {
            collect_pat_spans(a, out);
            collect_pat_spans(b, out);
        }
        Pat::Some(inner, _)
        | Pat::Ok(inner, _)
        | Pat::Err(inner, _)
        | Pat::Neg(inner, _)
        | Pat::ListSingle(inner, _) => collect_pat_spans(inner, out),
        Pat::TupleList(args, _) | Pat::Ctor { args, .. } => {
            for a in args {
                collect_pat_spans(a, out);
            }
        }
        Pat::CtorStruct { fields, span, .. } | Pat::Struct { fields, span, .. } => {
            collect_field_pat_spans(fields, *span, out);
        }
        Pat::Bits(bfs, _) => {
            for bf in bfs {
                if let super::ast::BitField::Var { name, span, .. } = bf {
                    out.entry(name.clone()).or_insert(*span);
                }
            }
        }
        Pat::Wild(_)
        | Pat::Int(..)
        | Pat::BigInt(..)
        | Pat::Float(..)
        | Pat::Bool(..)
        | Pat::Str(..)
        | Pat::None(_)
        | Pat::ListEmpty(_) => {}
    }
}

/// Every name that `fields` bind, where a shorthand field takes the span of its enclosing pattern.
#[doc(hidden)]
pub fn collect_field_pat_spans(
    fields: &[super::ast::FieldPat],
    span: Span,
    out: &mut BTreeMap<String, Span>,
) {
    for f in fields {
        match f {
            super::ast::FieldPat::Named(_, p) => collect_pat_spans(p, out),
            super::ast::FieldPat::Shorthand(n) => {
                out.entry(n.clone()).or_insert(span);
            }
            super::ast::FieldPat::Rest => {}
        }
    }
}

/// On-disk multi-package workspaces for loader, digest and slice tests.
#[cfg(test)]
pub(crate) mod fixtures {
    use std::path::{Path, PathBuf};
    use std::sync::atomic::{AtomicUsize, Ordering};

    /// A temporary workspace directory removed on drop.
    pub(crate) struct TempWorkspace {
        pub(crate) root: PathBuf,
    }

    impl TempWorkspace {
        pub(crate) fn new(tag: &str) -> Self {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            let root = std::env::temp_dir().join(format!(
                "kayo-w2c-{tag}-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            let _ = std::fs::remove_dir_all(&root);
            std::fs::create_dir_all(&root).expect("create temp workspace");
            Self { root }
        }

        pub(crate) fn write(&self, rel: &str, text: &str) -> PathBuf {
            let path = self.root.join(rel);
            std::fs::create_dir_all(path.parent().unwrap_or(Path::new("."))).expect("mkdir");
            std::fs::write(&path, text).expect("write fixture");
            path
        }
    }

    impl Drop for TempWorkspace {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.root);
        }
    }

    pub(crate) const STDLIB_TOML: &str =
        "[package]\nname = \"stdlib\"\nversion = \"0.1.0\"\nentry = \"src/lib.kayo\"\n";
    pub(crate) const APP_TOML: &str = "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\
         edition = \"2026\"\nentry = \"main.kayo\"\n\n[dependencies]\nstdlib = { path = \"../stdlib\" }\n";

    /// `stdlib::math` with a used `add_wrapping`, an unused `sqrt` (with an ambient law) and an
    /// unused executable `Keccak::keccak256` hook.
    pub(crate) fn stdlib_math(
        add_body: &str,
        sqrt_body: &str,
        keccak_params: &str,
        keccak_call: &str,
    ) -> String {
        format!(
            "effect Keccak {{ fn keccak256({keccak_params}) -> U64; }}\n\
             pub fn add_wrapping(a: U64, b: U64) -> U64 {{ {add_body} }}\n\
             pub fn sqrt(x: U64) -> U64 {{ {sqrt_body} }}\n\
             pub fn digest(x: U64) -> U64 {{ Keccak::keccak256({keccak_call}) }}\n\
             law sqrt_bounded: forall x: U64. sqrt(x) <= x;\n"
        )
    }

    pub(crate) const APP_MAIN: &str = "import stdlib::math::{add_wrapping};\n\
         pub fn bump(x: U64) -> U64 { add_wrapping(x, 1) }\n\
         test bump_one { bump(1) }\n";

    /// Writes the two-package `app -> stdlib` workspace and returns the `app` entry path.
    pub(crate) fn two_package(ws: &TempWorkspace, math: &str, app_main: &str) -> PathBuf {
        ws.write("stdlib/kayo.toml", STDLIB_TOML);
        ws.write("stdlib/src/lib.kayo", "pub fn version() -> U64 { 1 }\n");
        ws.write("stdlib/src/math.kayo", math);
        ws.write("app/kayo.toml", APP_TOML);
        ws.write("app/main.kayo", app_main)
    }

    pub(crate) fn default_math() -> String {
        stdlib_math("a + b", "x / 2", "x: U64", "x")
    }
}

#[cfg(test)]
mod tests {
    use super::fixtures::{APP_MAIN, TempWorkspace, default_math, two_package};
    use super::*;
    use crate::lang::core_hash::QualKey;
    use crate::lang::load_and_elaborate_with_overrides;

    fn load(entry: &std::path::Path) -> Result<crate::lang::core_ir::CoreProgram, LangError> {
        load_and_elaborate_with_overrides(entry, &BTreeMap::new()).map(|(_, core)| core)
    }

    #[test]
    fn qualifies_module_ids_by_importer_package() {
        assert_eq!(qualified_module_id("main", None, "lib"), "lib");
        assert_eq!(
            qualified_module_id("main", Some("stdlib"), "math"),
            "stdlib::math"
        );
        assert_eq!(
            qualified_module_id("stdlib::math", None, "bits"),
            "stdlib::bits"
        );
        assert_eq!(
            qualified_module_id("stdlib::math", Some("base"), "x"),
            "base::x"
        );
    }

    #[test]
    fn cross_package_import_binds_names_only_and_records_qualified_provenance() {
        let ws = TempWorkspace::new("names");
        let entry = two_package(&ws, &default_math(), APP_MAIN);
        let core = load(&entry).expect("two-package workspace elaborates");
        let table = core.digest_table();
        let add = (Ns::Value, "add_wrapping".to_owned());
        assert_eq!(
            table.qual_key(&add),
            Some(&QualKey {
                pkg: "stdlib".to_owned(),
                module: "math".to_owned(),
                ns: Ns::Value,
                name: "add_wrapping".to_owned(),
            })
        );
        let bump = table
            .qual_key(&(Ns::Value, "bump".to_owned()))
            .expect("bump");
        assert_eq!(
            (bump.pkg.as_str(), bump.module.as_str()),
            (QualKey::ROOT_PKG, "main")
        );
        assert!(core.modules.iter().any(|m| m.id == "stdlib::math"));
        let main = core
            .modules
            .iter()
            .find(|m| m.id == "main")
            .expect("main module");
        assert_eq!(main.imports, ["stdlib::math"]);

        for (sneak, what) in [
            (
                "pub fn s(x: U64) -> U64 { sqrt(x) }\n",
                "an unimported pub fn",
            ),
            (
                "pub fn s(x: U64) -> U64 { Keccak::keccak256(x) }\n",
                "an ambient hook",
            ),
            (
                "pub fn s(x: U64) -> Bool { sqrt_bounded(x) }\n",
                "an ambient law",
            ),
        ] {
            let ws = TempWorkspace::new("sneak");
            let entry = two_package(&ws, &default_math(), &format!("{APP_MAIN}{sneak}"));
            let err = load(&entry).expect_err(what);
            assert_eq!(err.refusal_code(), Some("private-import"), "{what}: {err}");
        }
    }

    #[test]
    fn cross_package_import_enforces_pub_and_declared_dependencies() {
        let ws = TempWorkspace::new("private");
        let math = default_math().replace("pub fn sqrt", "fn sqrt");
        let entry = two_package(&ws, &math, "import stdlib::math::{sqrt};\n");
        let err = load(&entry).expect_err("private item");
        assert_eq!(err.refusal_code(), Some("private-import"), "{err}");

        let ws = TempWorkspace::new("undeclared");
        let entry = two_package(&ws, &default_math(), "import other::math::{sqrt};\n");
        let err = load(&entry).expect_err("undeclared dependency");
        assert!(
            err.to_string().contains("not a declared dependency"),
            "{err}"
        );
    }

    #[test]
    fn cross_package_dependency_cycle_is_refused() {
        let ws = TempWorkspace::new("cycle");
        let entry = two_package(&ws, &default_math(), APP_MAIN);
        ws.write(
            "stdlib/kayo.toml",
            &format!(
                "{}\n[dependencies]\napp = {{ path = \"../app\" }}\n",
                super::fixtures::STDLIB_TOML
            ),
        );
        let err = load(&entry).expect_err("package cycle");
        assert_eq!(err.refusal_code(), Some("import-cycle"), "{err}");
        assert!(err.to_string().contains("app -> stdlib -> app"), "{err}");
    }

    #[test]
    fn kayo_lock_is_never_a_digest_input() {
        let ws = TempWorkspace::new("lock");
        let entry = two_package(&ws, &default_math(), APP_MAIN);
        let before = load(&entry).expect("load").digest_table();
        let workspace = crate::lang::manifest::KayoWorkspace::load(
            crate::lang::manifest::KayoManifest::load(&ws.root.join("app")).expect("manifest"),
        )
        .expect("workspace");
        let mut lock = crate::lang::lockfile::KayoLock::from_workspace(&workspace).expect("lock");
        assert_eq!(lock.packages["stdlib"].source, "path+../stdlib");
        lock.min_checkpoint = Some(format!("3:{}", "ab".repeat(32)));
        lock.store(&workspace.packages["app"].manifest)
            .expect("store");
        let after = load(&entry).expect("reload").digest_table();
        assert_eq!(before, after);
        let roots = [(Ns::Value, "bump".to_owned())];
        assert_eq!(
            before.import_pins_for(&roots, "stdlib"),
            after.import_pins_for(&roots, "stdlib")
        );
    }

    #[test]
    fn point_free_delegation_does_not_require_reimporting_effect_types() {
        let ws = TempWorkspace::new("point-free-qual");
        ws.write(
            "impl_ide.kayo",
            r"
import kayo_ide::ide::{IdeDiag, IdeHover, IdeRef, IdeSymbol};

pub fn my_diag(files: List<(Str, Str)>) -> List<IdeDiag> { [] }
pub fn my_symbols(files: List<(Str, Str)>) -> List<IdeSymbol> { [] }
pub fn my_refs(files: List<(Str, Str)>) -> List<IdeRef> { [] }
pub fn my_hover(files: List<(Str, Str)>, uri: Str, off: U64) -> Option<IdeHover> { Option::None }
",
        );
        let entry = ws.write(
            "entry.kayo",
            r"
import impl_ide::{my_diag, my_hover, my_refs, my_symbols};
import kayo_ide::ide::{IdeCore, IdeHoverProvider};

struct IdeDiag { local_shadow: U64 }

pub machine MinimalIde : IdeCore, IdeHoverProvider {
    rule diag = my_diag;
    rule symbols = my_symbols;
    rule refs = my_refs;
    rule hover = my_hover;
}
",
        );
        let core = load(&entry)
            .expect("point-free delegation should compile without importing IdeDiag/IdeSymbol/IdeRef/IdeHover");
        assert!(
            core.fns
                .iter()
                .any(|f| f.name == crate::lang::core_ir::synthesized_tool_fn_name("MinimalIde", "diag"))
        );
        assert!(
            core.fns
                .iter()
                .any(|f| f.name == crate::lang::core_ir::synthesized_tool_fn_name("MinimalIde", "hover"))
        );

        let inferred_ret = ws.write(
            "inferred_ret.kayo",
            r"
import impl_ide::{my_diag, my_refs, my_symbols};
import kayo_ide::ide::{IdeCore};

pub machine InferredRetIde : IdeCore {
    rule diag(files: List<(Str, Str)>) = my_diag(files);
    rule symbols = my_symbols;
    rule refs = my_refs;
}
",
        );
        load(&inferred_ret)
            .expect("omitted return type rule should inherit IdeCore return type without re-importing IdeDiag");

        let explicit_missing_ret = ws.write(
            "explicit_missing_ret.kayo",
            r"
import impl_ide::{my_diag, my_refs, my_symbols};
import kayo_ide::ide::{IdeCore};

pub machine BadExplicitRet : IdeCore {
    rule diag(files: List<(Str, Str)>) -> List<IdeDiag> = my_diag(files);
    rule symbols = my_symbols;
    rule refs = my_refs;
}
",
        );
        let err = load(&explicit_missing_ret)
            .expect_err("explicitly written unimported return type must still be rejected");
        assert_eq!(err.refusal_code(), Some("private-import"), "{err}");

        let missing_iface_arg = ws.write(
            "missing_iface_arg.kayo",
            r"
import impl_ide::{my_diag};
import kayo_fmt::fmt::{Formatter};

pub machine BadGenericArg : Formatter<IdeDiag> {
    rule parse = my_diag;
    rule unparse = my_diag;
    rule fmt = my_diag;
}
",
        );
        let err = load(&missing_iface_arg)
            .expect_err("unimported type argument on machine interface must still be rejected");
        assert_eq!(err.refusal_code(), Some("private-import"), "{err}");
    }
}
