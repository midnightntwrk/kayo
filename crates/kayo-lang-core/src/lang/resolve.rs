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

/// Merge a module once, retaining ownership even for private helpers. `import` items stay in the
/// module's range so [`resolve`] can build each module's selective-import scope.
pub(super) fn merge(
    source: Vec<TopItem>,
    owner: &str,
    items: &mut Vec<TopItem>,
    owners: &mut super::ast::DeclModules,
) -> std::ops::Range<usize> {
    let start = items.len();
    for item in source {
        if let Some(key) = decl_key(&item) {
            owners.insert(key, owner.to_owned());
        }
        items.push(item);
    }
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
fn with_generated(key: &DeclKey) -> impl Iterator<Item = DeclKey> + '_ {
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
fn module_imports(program: &Program) -> BTreeMap<String, BTreeSet<DeclKey>> {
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

fn private(name: &str, module: &str, span: Span) -> LangError {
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
pub(super) fn decl_key(item: &TopItem) -> Option<DeclKey> {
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

/// Transitive closure of `machine M refines B`, built once per program before any checker
/// runs and shared read-only by every checker, so refinement never depends on item order,
/// chunking, or which checker visits the machine declaration.
#[derive(Debug, Default)]
pub(crate) struct RefinementClosure<'a> {
    parent: BTreeMap<&'a str, &'a str>,
    ancestors: BTreeMap<&'a str, BTreeSet<&'a str>>,
    cycle: Option<&'a str>,
    /// Refinements whose traces are not traces of their direct base: they declare a different
    /// `emits` type, a different `states` block, or `remove rule`.
    incompatible: BTreeSet<String>,
}

impl<'a> RefinementClosure<'a> {
    fn build(program: &'a Program) -> Self {
        let machines: BTreeMap<&'a str, &'a super::ast::MachineDecl> = program
            .items
            .iter()
            .filter_map(|item| match item {
                TopItem::Machine(m) => Some((m.name.as_str(), m)),
                _ => None,
            })
            .collect();
        let parent: BTreeMap<&'a str, &'a str> = machines
            .values()
            .filter_map(|&m| m.refines.as_deref().map(|b| (m.name.as_str(), b)))
            .collect();
        let effective_emits = |start: &'a str| -> Option<&'a TypeExpr> {
            let mut cur = start;
            for _ in 0..=parent.len() {
                let m = *machines.get(cur)?;
                if let Some(t) = &m.emits {
                    return Some(t);
                }
                cur = *parent.get(cur)?;
            }
            None
        };
        let effective_states = |start: &'a str| -> Vec<(&'a str, &'a VariantKind, bool)> {
            let mut cur = start;
            for _ in 0..=parent.len() {
                let Some(m) = machines.get(cur) else {
                    break;
                };
                if let Some(vs) = m.items.iter().find_map(|item| match item {
                    MachineItem::States(vs, _) if !vs.is_empty() => Some(vs),
                    _ => None,
                }) {
                    return vs
                        .iter()
                        .map(|v| (v.name.as_str(), &v.kind, v.is_terminal))
                        .collect();
                }
                let Some(&next) = parent.get(cur) else {
                    break;
                };
                cur = next;
            }
            Vec::new()
        };
        let incompatible = parent
            .iter()
            .filter(|&(&m, &base)| {
                machines.get(m).is_some_and(|decl| {
                    decl.items
                        .iter()
                        .any(|item| matches!(item, MachineItem::RemoveRule(..)))
                        || effective_states(m) != effective_states(base)
                        || effective_emits(m) != effective_emits(base)
                })
            })
            .map(|(&m, _)| m.to_owned())
            .collect();
        let mut cycle = None;
        let mut ancestors = BTreeMap::new();
        for &m in parent.keys() {
            let mut seen = BTreeSet::new();
            let mut cur = m;
            while let Some(&b) = parent.get(cur) {
                if b == m {
                    cycle.get_or_insert(m);
                    break;
                }
                if !seen.insert(b) {
                    break;
                }
                cur = b;
            }
            ancestors.insert(m, seen);
        }
        Self {
            parent,
            ancestors,
            cycle,
            incompatible,
        }
    }

    /// Whether `sub` refines `base` directly or transitively.
    #[must_use]
    pub(crate) fn refines(&self, sub: &str, base: &str) -> bool {
        self.ancestors.get(sub).is_some_and(|a| a.contains(base))
    }

    pub(crate) fn incompatible_names(&self) -> &BTreeSet<String> {
        &self.incompatible
    }

    pub(crate) fn extend_incompatible(&mut self, names: &BTreeSet<String>) {
        self.incompatible.extend(names.iter().cloned());
    }

    /// Whether `Trace<sub>` is a subtype of `Trace<base>`: `sub` refines `base` and no
    /// machine on the chain changes the `emits` type, the `states` block, or removes a rule.
    #[must_use]
    pub(crate) fn subsumes(&self, sub: &str, base: &str) -> bool {
        if !self.refines(sub, base) {
            return false;
        }
        let mut cur = sub;
        for _ in 0..=self.parent.len() {
            if cur == base {
                return true;
            }
            if self.incompatible.contains(cur) {
                return false;
            }
            let Some(&next) = self.parent.get(cur) else {
                return false;
            };
            cur = next;
        }
        false
    }

    /// A machine that lies on a `refines` cycle, if any.
    #[must_use]
    pub(crate) const fn cycle(&self) -> Option<&'a str> {
        self.cycle
    }

    /// `(machine, direct base)` pairs ordered so that every base precedes its refinements.
    fn inheritance_order(&self) -> Vec<(&'a str, &'a str)> {
        let mut order: Vec<_> = self.parent.iter().map(|(&m, &b)| (m, b)).collect();
        order.sort_by_key(|&(m, _)| (self.ancestors.get(m).map_or(0, BTreeSet::len), m));
        order
    }
}

#[derive(Default)]
pub(crate) struct Declarations<'a> {
    pub(crate) refinement: RefinementClosure<'a>,
    pub(crate) types: super::typed_ir::TypeTable,
    pub(crate) effects: BTreeMap<&'a str, &'a HookDecl>,
    pub(crate) records: BTreeMap<&'a str, &'a [FieldDecl]>,
    pub(crate) variants: BTreeMap<&'a str, &'a [VariantDecl]>,
    pub(crate) params: BTreeMap<&'a str, &'a [String]>,
    pub(crate) laws: BTreeMap<&'a str, &'a super::ast::LawBody>,
    pub(crate) machines: BTreeSet<&'a str>,
    pub(crate) rules: BTreeMap<(&'a str, &'a str), &'a RuleDecl>,
    pub(crate) functions: BTreeMap<&'a str, &'a super::ast::FnDecl>,
    pub(crate) generated: BTreeMap<String, (TypeExpr, TypeExpr)>,
    pub(crate) events: BTreeMap<&'a str, &'a TypeExpr>,
    pub(crate) queries: BTreeMap<&'a str, &'a QueryDecl>,
    pub(crate) constants: BTreeMap<&'a str, &'a TypeExpr>,
    pub(crate) methods: BTreeMap<(&'a str, &'a str), TypeExpr>,
    pub(crate) tapes: BTreeMap<(&'a str, &'a str), &'a TypeExpr>,
    pub(crate) groups: BTreeMap<&'a str, &'a [TapeDecl]>,
    /// Declared `abi` interfaces.
    pub(crate) abis: BTreeMap<&'a str, &'a HookDecl>,
    /// Declared `relation`s (callable as `Bool` predicates in `law` / `premise` bodies only).
    pub(crate) relations: BTreeMap<&'a str, &'a RelationDecl>,
    /// Generic parameters of generic machines.
    pub(crate) machine_generics: BTreeMap<&'a str, &'a [GenericParam]>,
}

pub(crate) fn unknown_type() -> TypeExpr {
    TypeExpr::Named(String::new(), vec![])
}

#[doc(hidden)]
pub fn substitute(t: &mut TypeExpr, params: &[String], args: &[TypeExpr]) {
    match t {
        TypeExpr::Named(n, ts) => {
            if ts.is_empty()
                && let Some(i) = params.iter().position(|p| p == n)
            {
                *t = args.get(i).cloned().unwrap_or_else(unknown_type);
            } else {
                for ty in ts {
                    substitute(ty, params, args);
                }
            }
        }
        TypeExpr::Option(x)
        | TypeExpr::List(x)
        | TypeExpr::Set(x)
        | TypeExpr::Pool(x)
        | TypeExpr::Trace(x) => substitute(x, params, args),
        TypeExpr::Result(x, y) | TypeExpr::Map(x, y) | TypeExpr::Tuple(x, y, ..) => {
            substitute(x, params, args);
            substitute(y, params, args);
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
            *t = substituted.map_or_else(unknown_type, TypeExpr::ConstNat);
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
}

impl<'a> Declarations<'a> {
    #[expect(clippy::too_many_lines, reason = "exhaustive TopItem registration")]
    pub(crate) fn new(program: &'a Program) -> Self {
        let mut this = Self {
            refinement: RefinementClosure::build(program),
            ..Self::default()
        };
        for item in &program.items {
            match item {
                TopItem::Struct(s) => {
                    this.params.insert(&s.name, &s.type_params);
                    this.records.insert(&s.name, &s.fields);
                }
                TopItem::Enum(e) => {
                    this.params.insert(&e.name, &e.type_params);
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
                            MachineItem::RemoveRule(..) => {}
                        }
                    }
                    if m.refines.is_none() {
                        this.methods
                            .entry((&m.name, "run"))
                            .or_insert_with(|| TypeExpr::Named(m.name.clone(), Vec::new()));
                    }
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
                TopItem::Grammar(_)
                | TopItem::TokensGroup { .. }
                | TopItem::Import { .. }
                | TopItem::LawGroup(_)
                | TopItem::UseLawGroup(_)
                | TopItem::Refinement(_) => {}
            }
        }
        for (name, base) in this.refinement.inheritance_order() {
            this.inherit(name, base);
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
            "unparse",
            ast.clone(),
            if bytes { T::Bytes } else { T::Str },
        );
        register("unparse_bytes", ast, T::Bytes);
        register("unparse_cst", cst, T::Str);
    }

    /// Copy the declarations of `base` (already inherited from its own ancestors) onto `name`.
    /// Declarations owned by `name` itself take precedence over inherited ones.
    fn inherit(&mut self, name: &'a str, base: &'a str) {
        if let Some(&t) = self.events.get(base) {
            self.events.entry(name).or_insert(t);
        }
        if let Some(&states) = self.variants.get(base) {
            self.variants.entry(name).or_insert(states);
        }
        let tapes = self
            .tapes
            .iter()
            .filter(|((owner, _), _)| *owner == base)
            .map(|((_, field), &t)| ((name, *field), t))
            .collect::<Vec<_>>();
        for (k, t) in tapes {
            self.tapes.entry(k).or_insert(t);
        }
        let methods = self
            .methods
            .iter()
            .filter(|((owner, _), _)| *owner == base)
            .map(|((_, method), t)| ((name, *method), t.clone()))
            .collect::<Vec<_>>();
        for (k, t) in methods {
            self.methods.entry(k).or_insert(t);
        }
        let rules = self
            .rules
            .iter()
            .filter(|((owner, _), _)| *owner == base)
            .map(|((_, method), &r)| ((name, *method), r))
            .collect::<Vec<_>>();
        for (k, r) in rules {
            self.rules.entry(k).or_insert(r);
        }
        self.methods
            .entry((name, "run"))
            .or_insert_with(|| TypeExpr::Named(name.to_owned(), Vec::new()));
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

    pub(crate) fn variant(&self, name: &str, v: &str) -> Option<&VariantKind> {
        self.variants
            .get(name)?
            .iter()
            .find(|d| d.name == v)
            .map(|d| &d.kind)
    }

    pub(crate) fn member_type(&self, owner: Option<&TypeExpr>, member: &TypeExpr) -> TypeExpr {
        let mut t = member.clone();
        if let Some(TypeExpr::Named(n, args)) = owner
            && let Some(params) = self.params.get(n.as_str())
            && !params.is_empty()
        {
            substitute(&mut t, params, args);
        }
        t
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

/// One resolved identifier reference at a source span.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedOccurrence {
    /// Source module containing this occurrence.
    pub module: String,
    /// Span of the reference in `module`.
    pub span: Span,
    /// Resolved target (local binder or top-level declaration).
    pub target: ResolvedTarget,
}

/// Complete scoped reference index produced by [`resolve`] for IDE / LSP navigation.
#[derive(Debug, Clone, Default)]
pub struct ResolvedIndex {
    /// Canonical definition `(module, span)` per `(namespace, name)`.
    pub decls: BTreeMap<(Ns, String), (String, Span)>,
    /// All resolved identifier occurrences (locals, calls, types, consts, machines, effects, etc.).
    pub occurrences: Vec<ResolvedOccurrence>,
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

fn item_span(item: &TopItem) -> Span {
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
    let context = |module| NameResolver {
        program,
        decls: &decls,
        table: &table,
        module,
        locals: BTreeMap::new(),
        occurrences: &occurrences,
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
    table.index
}

/// Synthesized callable suffixes generated for every `grammar` declaration.
/// Shared as the single source of truth between name resolution and Core-IR dependency hashing.
pub(crate) const GRAMMAR_SUFFIXES: &[&str] = &[
    "_parse",
    "_parse_str",
    "_parse_bytes",
    "_parse_cst",
    "_unparse",
    "_unparse_bytes",
    "_unparse_cst",
    "_lex",
    "_highlight",
];

/// Synthesized callable suffixes generated for every `mapping` declaration.
pub(crate) const MAPPING_SUFFIXES: &[&str] = &["_encode", "_decode"];

pub(crate) fn resolve<'a>(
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
            if k.1 == SPAN_OF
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
    if let Some(m) = decls.refinement.cycle() {
        let span = program
            .items
            .iter()
            .find_map(|item| match item {
                TopItem::Machine(d) if d.name == m => Some(d.span),
                _ => None,
            })
            .unwrap_or_default();
        return Err(LangError::refusal(
            "cyclic-refines",
            span,
            format!("machine `{m}` refines itself through a `refines` cycle"),
        ));
    }
    let occurrences = std::cell::RefCell::new(Vec::new());
    let context = |module| NameResolver {
        program,
        decls,
        table: &table,
        module,
        locals: BTreeMap::new(),
        occurrences: &occurrences,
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
    Ok(table)
}

#[derive(Clone)]
struct NameResolver<'a, 'o> {
    program: &'a Program,
    decls: &'a Declarations<'a>,
    table: &'a NameTable<'a>,
    module: &'a str,
    locals: BTreeMap<String, Span>,
    occurrences: &'o std::cell::RefCell<Vec<ResolvedOccurrence>>,
    strict: bool,
}

impl NameResolver<'_, '_> {
    fn record(&self, span: Span, target: ResolvedTarget) {
        if span.end > span.start {
            self.occurrences.borrow_mut().push(ResolvedOccurrence {
                module: self.module.to_owned(),
                span,
                target,
            });
        }
    }

    fn machine_header(
        &mut self,
        hooks: &[String],
        refines: Option<&str>,
        emits: Option<&TypeExpr>,
        span: Span,
    ) -> Result<(), LangError> {
        for h in hooks {
            self.visible(h, span, &[Ns::Effect])?;
        }
        if let Some(base) = refines {
            if self.table.lookup(Ns::Machine, base).is_none() && self.strict {
                return Err(LangError::refusal(
                    "unknown-refines-base",
                    span,
                    format!("unknown base machine {base}"),
                ));
            }
            self.visible(base, span, &[Ns::Machine])?;
            for (owner, name) in self.decls.tapes.keys() {
                if *owner == base {
                    self.locals.insert((*name).to_owned(), span);
                }
            }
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
                                inner.locals.insert(var.clone(), *span);
                            }
                            GrammarItem::TokVariant {
                                enum_name, vars, ..
                            } => {
                                self.visible(enum_name, *span, &[Ns::Type])?;
                                inner.locals.extend(vars.iter().map(|v| (v.clone(), *span)));
                            }
                            GrammarItem::ByteRead { var, len_expr, .. } => {
                                inner.opt(len_expr.as_deref())?;
                                inner.locals.insert(var.clone(), *span);
                            }
                            GrammarItem::TypedNonTerm {
                                var, nonterm, args, ..
                            } => {
                                self.visible(nonterm, *span, &[Ns::Mapping])?;
                                inner.all(args)?;
                                inner.locals.insert(var.clone(), *span);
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

    fn item(&mut self, item: &TopItem) -> Result<(), LangError> {
        match item {
            TopItem::Const {
                value, ty, span, ..
            } => {
                self.ty(ty, *span)?;
                self.expr(value)?;
            }
            TopItem::Struct(s) => {
                for f in &s.fields {
                    self.ty(&f.ty, f.span)?;
                }
            }
            TopItem::Enum(e) => self.variants(&e.variants)?,
            TopItem::Mapping(m) => {
                self.ty(&m.src_ty, m.span)?;
                self.ty(&m.dst_ty, m.span)?;
                for arm in &m.arms {
                    self.pattern(&arm.lhs)?;
                    self.pattern(&arm.rhs)?;
                }
            }
            TopItem::Fn(f) => {
                self.params(&f.params)?;
                self.ty(&f.ret_ty, f.span)?;
                self.opt(f.requires.as_ref())?;
                self.opt(f.decreases.as_ref())?;
                self.expr(&f.body)?;
            }
            TopItem::Machine(m) => {
                self.generic_params(&m.generic_params)?;
                if let Some(abi) = &m.abi {
                    self.abi_ref(abi, m.span)?;
                }
                self.machine_header(&m.hooks, m.refines.as_deref(), m.emits.as_ref(), m.span)?;
                self.locals.extend(
                    self.decls
                        .tapes
                        .keys()
                        .filter(|(owner, _)| *owner == m.name)
                        .map(|(_, n)| ((*n).to_owned(), m.span)),
                );
                for item in &m.items {
                    if let MachineItem::Tapes(ts, _) = item {
                        self.tapes(ts)?;
                    }
                }
                for mi in &m.items {
                    match mi {
                        MachineItem::Rule(r) => self.clone().rule(r)?,
                        MachineItem::States(vs, _) => self.variants(vs)?,
                        MachineItem::Tapes(..) | MachineItem::RemoveRule(..) => {}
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
                for l in &h.laws {
                    self.clone().law(l)?;
                }
                for f in &h.fns {
                    self.params(&f.params)?;
                    self.ty(&f.ret_ty, f.span)?;
                }
            }
            TopItem::TokensGroup { entries, .. } => {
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
            }
            TopItem::Abi(_)
            | TopItem::LawGroup(_)
            | TopItem::Relation(_)
            | TopItem::Refinement(_) => self.v2_item(item)?,
            TopItem::Import { .. } | TopItem::UseLawGroup(_) => {}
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

    fn law(&mut self, l: &super::ast::LawDecl) -> Result<(), LangError> {
        match &l.body {
            LawBody::ForallVal { params, body } => {
                self.params(params)?;
                self.expr(body)?;
            }
            LawBody::Expr(e) => self.expr(e)?,
            LawBody::Steps {
                machine,
                body,
                s1,
                s2,
                ..
            } => {
                self.visible(machine, l.span, &[Ns::Machine])?;
                self.locals
                    .extend([(s1.clone(), l.span), (s2.clone(), l.span)]);
                self.expr(body)?;
            }
            LawBody::Runs {
                machine,
                body,
                first,
                mid,
                last,
                ..
            } => {
                self.visible(machine, l.span, &[Ns::Machine])?;
                self.locals
                    .extend([(first.clone(), l.span), (last.clone(), l.span)]);
                self.locals.extend(mid.iter().map(|m| (m.clone(), l.span)));
                self.expr(body)?;
            }
        }
        Ok(())
    }

    /// Names absent from every loaded module fall through to the typechecker (prelude
    /// namespaces, `span_of`, unknown names); names declared in some module must be in the
    /// current module's scope.
    fn visible(&self, name: &str, span: Span, spaces: &[Ns]) -> Result<(), LangError> {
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
                self.record(
                    span,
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
        if let Some(&def_span) = self.locals.get(name) {
            self.record(
                span,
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
            self.visible(name, span, &[Ns::Constant])
        }
    }
    fn ty(&self, ty: &TypeExpr, span: Span) -> Result<(), LangError> {
        match ty {
            TypeExpr::Trace(t) | TypeExpr::Pool(t) => {
                if let TypeExpr::Named(n, _) = t.as_ref() {
                    self.visible(n, span, &[Ns::Machine])
                } else {
                    self.ty(t, span)
                }
            }
            TypeExpr::Named(n, args) => {
                self.visible(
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
                )?;
                args.iter().try_for_each(|a| self.ty(a, span))
            }
            TypeExpr::List(t) | TypeExpr::Option(t) | TypeExpr::Set(t) => self.ty(t, span),
            TypeExpr::Result(a, b) | TypeExpr::Tuple(a, b, ..) | TypeExpr::Map(a, b) => {
                self.ty(a, span)?;
                self.ty(b, span)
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
                        self.ty(t, v.span)?;
                    }
                }
                VariantKind::Struct(fs) => {
                    for f in fs {
                        self.ty(&f.ty, f.span)?;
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
                            self.locals.insert(name.clone(), *fsp);
                        }
                    }
                }
            }
            if let TapeDecl::Field { name, ty, span, .. } = t {
                self.ty(ty, *span)?;
                self.locals.insert(name.clone(), *span);
            }
        }
        Ok(())
    }

    fn params(&mut self, params: &[Param]) -> Result<(), LangError> {
        for p in params {
            self.ty(&p.ty, p.span)?;
            self.locals.insert(p.name.clone(), p.span);
        }
        Ok(())
    }

    fn pattern(&self, pat: &Pat) -> Result<Vec<(String, Span)>, LangError> {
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
            } => self.visible(enum_name, *span, &[Ns::Type, Ns::Machine]),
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
        let mut spans = BTreeMap::new();
        collect_pat_spans(pat, &mut spans);
        Ok(names
            .into_iter()
            .map(|n| {
                let sp = spans.get(&n).copied().unwrap_or_default();
                (n, sp)
            })
            .collect())
    }
    fn bind(&mut self, pat: &Pat) -> Result<(), LangError> {
        self.locals.extend(self.pattern(pat)?);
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
            StateExpr::Struct(_, fs) => self.all(fs.iter().map(|(_, e)| e)),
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
        if let Some(ty) = &r.ret_ty {
            self.ty(ty, r.span)?;
        }
        for (name, ty) in r.input.iter().chain(&r.extra_inputs) {
            self.ty(ty, r.span)?;
            self.locals.insert(name.clone(), r.span);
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
        reason = "exhaustive traversal over every `Expr` variant without a wildcard arm"
    )]
    fn expr(&self, e: &Expr) -> Result<(), LangError> {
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
                elem_var,
                span,
            } => {
                let mut sub = self.clone();
                sub.locals
                    .extend([(acc_var.clone(), *span), (elem_var.clone(), *span)]);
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
                sub.locals.insert(var.clone(), *span);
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
                sub.locals.extend([
                    (s1.clone(), *span),
                    (mid.clone(), *span),
                    (s2.clone(), *span),
                ]);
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
                            inner.locals.insert(var.clone(), *span);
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
            } => {
                self.visible(machine, *span, &[Ns::Machine])?;
                self.all(fields.iter().map(|(_, v)| v))?;
                self.binds(hook_binds)
            }
            Expr::MachineRun {
                fields,
                handle_arms,
                hook_binds,
                machine,
                span,
            } => {
                self.visible(machine, *span, &[Ns::Machine])?;
                self.all(fields.iter().map(|(_, v)| v))?;
                for h in handle_arms {
                    let mut sub = self.clone();
                    sub.state_pat(&h.state_pat, h.span)?;
                    sub.expr(&h.arg)?;
                }
                self.binds(hook_binds)
            }
            Expr::QualCall { ns, op, args, span } => {
                if self
                    .decls
                    .effects
                    .get(ns.as_str())
                    .is_some_and(|h| h.fns.iter().any(|f| f.name == *op))
                {
                    self.visible(ns, *span, &[Ns::Effect])?;
                } else {
                    self.visible(ns, *span, &[Ns::Type, Ns::Machine, Ns::Effect])?;
                }
                self.all(args.iter().flatten())
            }
            Expr::Call { callee, args, span } => {
                let spaces: &[Ns] = if self.decls.functions.contains_key(callee.as_str()) {
                    &[Ns::Value]
                } else if self.decls.queries.contains_key(callee.as_str()) {
                    &[Ns::Query]
                } else if self.decls.relations.contains_key(callee.as_str()) {
                    &[Ns::Relation]
                } else {
                    &[Ns::Value, Ns::Law]
                };
                self.visible(callee, *span, spaces)?;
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
                self.visible(enum_name, *span, &[Ns::Type, Ns::Machine])?;
                self.all(fields.iter().map(|(_, v)| v))
            }
            Expr::StructLit {
                name,
                base,
                fields,
                span,
            } => {
                self.visible(name, *span, &[Ns::Type])?;
                self.opt(base.as_deref())?;
                self.all(fields.iter().map(|(_, v)| v))
            }
            Expr::List(es, _) => self.all(es),
            Expr::Assert { cond, rest, .. } => {
                self.expr(cond)?;
                self.opt(rest.as_deref())
            }
            Expr::Unconstrained(ty, span) => self.ty(ty, *span),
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

fn collect_pat_spans(pat: &Pat, out: &mut BTreeMap<String, Span>) {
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
            for f in fields {
                match f {
                    super::ast::FieldPat::Named(_, p) => collect_pat_spans(p, out),
                    super::ast::FieldPat::Shorthand(n) => {
                        out.entry(n.clone()).or_insert(*span);
                    }
                    super::ast::FieldPat::Rest => {}
                }
            }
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
}
