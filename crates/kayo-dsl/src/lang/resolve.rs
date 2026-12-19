#![forbid(unsafe_code)]
//! Module ownership, declaration namespaces and lexical visibility.

use super::ast::DeclNamespace as Ns;
use super::ast::{
    DeclKey, Expr, FieldDecl, HookBind, HookDecl, LawBody, MachineItem, Param, Pat, Program,
    QueryClause, QueryDecl, RuleDecl, StateExpr, StatePat, TapeDecl, TopItem, TypeExpr,
    VariantDecl, VariantKind, WhereClause,
};
use super::{LangError, Span};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) const SPAN_OF: &str = "span_of";

/// Merge a module once, retaining ownership even for private helpers.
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
            items.push(item);
        }
    }
    start..items.len()
}

/// A module opts into explicit exports with its first `pub` item. Selective
/// imports name a spelling, so references still check the chosen namespace.
pub(super) fn check_import(
    target: &super::ast::ModuleInfo,
    names: &[String],
    span: Span,
) -> Result<(), LangError> {
    if !target.exports.is_empty() {
        for name in names {
            if !target.exports.iter().any(|(_, n)| n == name) {
                return Err(private(name, &target.id, span));
            }
        }
    }
    Ok(())
}

fn private(name: &str, module: &str, span: Span) -> LangError {
    LangError::refusal(
        "private-import",
        span,
        format!("item `{name}` is private in module `{module}`"),
    )
}

pub(super) fn decl_key(item: &TopItem) -> Option<DeclKey> {
    let (ns, name) = match item {
        TopItem::Import { .. } => return None,
        TopItem::Const { name, .. } => (Ns::Constant, name),
        TopItem::TapesGroup { name, .. } => (Ns::Tapes, name),
        TopItem::TokensGroup { name, .. } => (Ns::Tokens, name),
        TopItem::Struct(s) => (Ns::Type, &s.name),
        TopItem::Enum(e) => (Ns::Type, &e.name),
        TopItem::Fn(f) => (Ns::Value, &f.name),
        TopItem::Effect(h) => (Ns::Effect, &h.name),
        TopItem::Law(l) => (Ns::Law, &l.name),
        TopItem::Mapping(m) => (Ns::Mapping, &m.name),
        TopItem::Grammar(g) => (Ns::Grammar, &g.name),
        TopItem::Machine(m) => (Ns::Machine, &m.name),
        TopItem::Query(q) => (Ns::Query, &q.name),
    };
    Some((ns, name.clone()))
}

#[derive(Default)]
pub(crate) struct Declarations<'a> {
    pub(crate) types: super::typed_ir::TypeTable,
    pub(crate) effects: BTreeMap<&'a str, &'a HookDecl>,
    pub(crate) records: BTreeMap<&'a str, &'a [FieldDecl]>,
    pub(crate) variants: BTreeMap<&'a str, &'a [VariantDecl]>,
    pub(crate) params: BTreeMap<&'a str, &'a [String]>,
    pub(crate) laws: BTreeMap<&'a str, &'a super::ast::LawBody>,
    pub(crate) rules: BTreeMap<(&'a str, &'a str), &'a RuleDecl>,
    pub(crate) functions: BTreeMap<&'a str, &'a super::ast::FnDecl>,
    pub(crate) generated: BTreeMap<String, (TypeExpr, TypeExpr)>,
    pub(crate) events: BTreeMap<&'a str, &'a TypeExpr>,
    pub(crate) queries: BTreeMap<&'a str, &'a QueryDecl>,
    pub(crate) constants: BTreeMap<&'a str, &'a TypeExpr>,
    pub(crate) methods: BTreeMap<(&'a str, &'a str), TypeExpr>,
    pub(crate) tapes: BTreeMap<(&'a str, &'a str), &'a TypeExpr>,
    pub(crate) groups: BTreeMap<&'a str, &'a [TapeDecl]>,
}

pub(crate) fn unknown_type() -> TypeExpr {
    TypeExpr::Named(String::new(), vec![])
}

pub(super) fn substitute(t: &mut TypeExpr, params: &[String], args: &[TypeExpr]) {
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
        TypeExpr::Bool
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::U256
        | TypeExpr::I64
        | TypeExpr::Int
        | TypeExpr::Unit
        | TypeExpr::Str
        | TypeExpr::Bytes => {}
    }
}

impl<'a> Declarations<'a> {
    pub(crate) fn new(program: &'a Program) -> Self {
        let mut this = Self::default();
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
                    this.inherit(&m.name, m.refines.as_deref());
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
                TopItem::Grammar(_) | TopItem::TokensGroup { .. } | TopItem::Import { .. } => {}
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
        let ast = T::Named(g.ast_ty.clone(), vec![]);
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

    fn inherit(&mut self, name: &'a str, refines: Option<&str>) {
        let Some(base) = refines else { return };
        if let Some(&t) = self.events.get(base) {
            self.events.insert(name, t);
        }
        if let Some(&states) = self.variants.get(base) {
            self.variants.insert(name, states);
        }
        let tapes = self
            .tapes
            .iter()
            .filter(|((owner, _), _)| *owner == base)
            .map(|((_, field), &t)| ((name, *field), t))
            .collect::<Vec<_>>();
        self.tapes.extend(tapes);
        let methods = self
            .methods
            .iter()
            .filter(|((owner, _), _)| *owner == base)
            .map(|((_, method), t)| ((name, *method), t.clone()))
            .collect::<Vec<_>>();
        self.methods.extend(methods);
        let rules = self
            .rules
            .iter()
            .filter(|((owner, _), _)| *owner == base)
            .map(|((_, method), &r)| ((name, *method), r))
            .collect::<Vec<_>>();
        self.rules.extend(rules);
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

/// Declaration index for a single import closure.
#[derive(Default)]
pub struct NameTable<'a> {
    items: BTreeMap<DeclKey, ResolvedRef<'a>>,
    private: BTreeSet<usize>,
    by_module: BTreeMap<(&'a str, Ns, String), usize>,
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
    let mut table = NameTable::default();
    let mut callables = BTreeSet::new();
    let owner = |id| program.modules.iter().find(|m| m.items.contains(&id));
    for (id, item) in program.items.iter().enumerate() {
        let Some(key) = decl_key(item) else { continue };
        let module = owner(id).map_or("main", |m| m.id.as_str());
        let entry = ResolvedRef {
            module,
            namespace: key.0,
            id,
        };
        let hidden = owner(id).is_some_and(|m| !m.exports.is_empty() && !m.exports.contains(&key));
        let suffixes: &[&str] = match key.0 {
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
            | Ns::Law => &[],
        };
        for k in suffixes
            .iter()
            .map(|s| (Ns::Value, format!("{}{s}", key.1)))
            .chain(std::iter::once(key.clone()))
        {
            if hidden {
                table.private.insert(id);
            }
            table.by_module.insert((module, k.0, k.1.clone()), id);
            if k.1 == SPAN_OF
                || (k.0 == Ns::Constant && decls.generated.contains_key(&k.1))
                || (matches!(k.0, Ns::Value | Ns::Query | Ns::Law)
                    && !callables.insert(k.1.clone()))
                || table.items.insert(k.clone(), entry).is_some()
            {
                let span = match item {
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
                    TopItem::Effect(d) => d.span,
                };
                return Err(LangError::refusal(
                    "duplicate-declaration",
                    span,
                    format!("duplicate {:?} declaration `{}` in {module}", k.0, k.1),
                ));
            }
        }
    }
    let context = |module| NameResolver {
        decls,
        table: &table,
        module,
        locals: BTreeSet::new(),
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
    Ok(table)
}

#[derive(Clone)]
struct NameResolver<'a> {
    decls: &'a Declarations<'a>,
    table: &'a NameTable<'a>,
    module: &'a str,
    locals: BTreeSet<String>,
}

impl NameResolver<'_> {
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
            if self.table.lookup(Ns::Machine, base).is_none() {
                return Err(LangError::refusal(
                    "unknown-refines-base",
                    span,
                    format!("unknown base machine {base}"),
                ));
            }
            self.visible(base, span, &[Ns::Machine])?;
            for (owner, name) in self.decls.tapes.keys() {
                if *owner == base {
                    self.locals.insert((*name).to_owned());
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
                                inner.locals.insert(var.clone());
                            }
                            GrammarItem::TokVariant {
                                enum_name, vars, ..
                            } => {
                                self.visible(enum_name, *span, &[Ns::Type])?;
                                inner.locals.extend(vars.iter().cloned());
                            }
                            GrammarItem::ByteRead { var, len_expr, .. } => {
                                inner.opt(len_expr.as_deref())?;
                                inner.locals.insert(var.clone());
                            }
                            GrammarItem::TypedNonTerm {
                                var, nonterm, args, ..
                            } => {
                                self.visible(nonterm, *span, &[Ns::Mapping])?;
                                inner.all(args)?;
                                inner.locals.insert(var.clone());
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
                self.machine_header(&m.hooks, m.refines.as_deref(), m.emits.as_ref(), m.span)?;
                self.locals.extend(
                    self.decls
                        .tapes
                        .keys()
                        .filter(|(owner, _)| *owner == m.name)
                        .map(|(_, n)| (*n).to_owned()),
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
            TopItem::Import { .. } => {}
        }
        Ok(())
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
                self.locals.extend([s1.clone(), s2.clone()]);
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
                self.locals.extend([first.clone(), last.clone()]);
                self.locals.extend(mid.iter().cloned());
                self.expr(body)?;
            }
        }
        Ok(())
    }

    fn visible(&self, name: &str, span: Span, spaces: &[Ns]) -> Result<(), LangError> {
        if let Some(r) = spaces.iter().find_map(|ns| self.table.lookup(*ns, name))
            && self.module != r.module
            && self.table.private.contains(&r.id)
        {
            return Err(private(name, r.module, span));
        }
        Ok(())
    }
    fn local(&self, name: &str, span: Span) -> Result<(), LangError> {
        if self.locals.contains(name) {
            Ok(())
        } else {
            if self.table.lookup(Ns::Constant, name).is_none() {
                return Err(LangError::refusal(
                    "unresolved-name",
                    span,
                    format!("unknown variable `{name}`"),
                ));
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
            TypeExpr::Bool
            | TypeExpr::U8
            | TypeExpr::U16
            | TypeExpr::U32
            | TypeExpr::U64
            | TypeExpr::U256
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
                        if let TapeDecl::Field { name, .. } = f {
                            self.locals.insert(name.clone());
                        }
                    }
                }
            }
            if let TapeDecl::Field { name, ty, span, .. } = t {
                self.ty(ty, *span)?;
                self.locals.insert(name.clone());
            }
        }
        Ok(())
    }

    fn params(&mut self, params: &[Param]) -> Result<(), LangError> {
        for p in params {
            self.ty(&p.ty, p.span)?;
            self.locals.insert(p.name.clone());
        }
        Ok(())
    }

    fn pattern(&self, pat: &Pat) -> Result<Vec<String>, LangError> {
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
        Ok(names)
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

    fn rule(&mut self, r: &RuleDecl) -> Result<(), LangError> {
        if let Some(ty) = &r.ret_ty {
            self.ty(ty, r.span)?;
        }
        for (name, ty) in r.input.iter().chain(&r.extra_inputs) {
            self.ty(ty, r.span)?;
            self.locals.insert(name.clone());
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
            Expr::Tuple(a, b, _, _)
            | Expr::Binary { lhs: a, rhs: b, .. }
            | Expr::ListCons {
                head: a, tail: b, ..
            } => {
                self.expr(a)?;
                self.expr(b)
            }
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
                ..
            } => {
                let mut sub = self.clone();
                sub.locals.extend([acc_var.clone(), elem_var.clone()]);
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
                sub.locals.insert(var.clone());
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
                ..
            } => {
                self.expr(trace)?;
                let mut sub = self.clone();
                sub.locals.extend([s1.clone(), mid.clone(), s2.clone()]);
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
                            inner.locals.insert(var.clone());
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
            | Expr::Bool(_, _)
            | Expr::Str(_, _)
            | Expr::None(_) => Ok(()),
            Expr::Var(name, span) => self.local(name, *span),
        }
    }
}
