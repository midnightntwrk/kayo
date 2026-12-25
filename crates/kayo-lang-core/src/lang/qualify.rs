#![forbid(unsafe_code)]
//! Per-module declaration identity for multi-module programs.
//!
//! Every source module is its own namespace. The merged [`Program`] and every later stage key
//! declarations by `(DeclNamespace, String)`, so this pass gives each declaration a program-unique
//! canonical name before resolution: a spelling declared by several modules keeps its source form
//! in the root module and is qualified by its owner everywhere else. References are rewritten in
//! the scope of the module that wrote them (its own declarations plus its selective imports).

use super::ast::DeclNamespace as Ns;
use super::ast::{
    DeclKey, DeclModules, ElseArm, ElseItem, Expr, FieldPat, FormatDirective, FormatTarget,
    GenericParam, GrammarDeclBlock, GrammarItem, GrammarItemDecl, GrammarRhs, HookBind, HookDecl,
    LawBody, LawDecl, MachineDecl, MachineItem, ModuleInfo, Param, Pat, QueryClause, RuleDecl,
    StateExpr, StatePat, TapeDecl, TestDecl, TokenGroupEntry, TopItem, TypeExpr, UsingLawGroup,
    VariantDecl, VariantKind, WhereClause,
};
use super::const_index::nat_positions;
use super::core_hash::QualKey;
use super::desugar::Applied;
use super::resolve::{collect_pat_spans, decl_key, qualified_module_id, with_generated};
use super::span::{LangError, Span};
use std::collections::{BTreeMap, BTreeSet};

/// Declarations whose spellings must be pairwise distinct within one program.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Class {
    Callable,
    TypeLike,
    /// A constant and a generated `grammar` / `mapping` callable never share a spelling.
    ConstOrGenerated,
    Only(Ns),
}

fn classes(key: &DeclKey, generated: bool) -> &'static [Class] {
    match key.0 {
        Ns::Value if generated => &[Class::Callable, Class::ConstOrGenerated],
        Ns::Value | Ns::Query | Ns::Law | Ns::Relation => &[Class::Callable],
        Ns::Constant => &[Class::Only(Ns::Constant), Class::ConstOrGenerated],
        Ns::Type | Ns::Machine | Ns::Effect | Ns::Abi => &[Class::TypeLike],
        Ns::Grammar => &[Class::Only(Ns::Grammar)],
        Ns::Mapping => &[Class::Only(Ns::Mapping)],
        Ns::Tapes => &[Class::Only(Ns::Tapes)],
        Ns::Tokens => &[Class::Only(Ns::Tokens)],
        Ns::Refinement => &[Class::Only(Ns::Refinement)],
        Ns::LawGroup => &[Class::Only(Ns::LawGroup)],
    }
}

/// Every `(class, spelling)` a declaration occupies, including its generated callables.
fn occupied(key: &DeclKey) -> impl Iterator<Item = (Class, String)> + '_ {
    with_generated(key).flat_map(move |k| {
        let generated = k != *key;
        classes(&k, generated)
            .iter()
            .map(move |c| (*c, k.1.clone()))
    })
}

fn sanitize(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

/// `Step` of module `types` in package `pa` becomes `Step_p2pa5types`.
fn qualified_name(name: &str, module_id: &str) -> String {
    let (pkg, module) = QualKey::split_module_id(module_id);
    let module = sanitize(module);
    if pkg == QualKey::ROOT_PKG {
        format!("{name}_m{}{module}", module.len())
    } else {
        let pkg = sanitize(pkg);
        format!("{name}_p{}{pkg}{}{module}", pkg.len(), module.len())
    }
}

/// An import scope conflict attributed to the module that wrote it.
pub(super) struct ScopeError {
    pub(super) module: String,
    pub(super) error: LangError,
}

/// Canonical name of `key` once its base declaration `base` is renamed to `canonical`.
fn derived(base: &str, key: &str, canonical: &str) -> String {
    key.strip_prefix(base).map_or_else(
        || canonical.to_owned(),
        |suffix| format!("{canonical}{suffix}"),
    )
}

/// Makes every declaration name of `items` program-unique and rewrites all references.
///
/// `modules` must be in load order with the root module last; `tests` belong to the root module.
/// Returns the owner of every declaration and the source spelling of every renamed one.
pub(super) fn qualify(
    items: &mut [TopItem],
    tests: &mut [TestDecl],
    modules: &mut [ModuleInfo],
) -> Result<DeclModules, ScopeError> {
    let keys: Vec<Vec<DeclKey>> = modules
        .iter()
        .map(|m| {
            items
                .get(m.items.clone())
                .into_iter()
                .flatten()
                .filter_map(decl_key)
                .collect()
        })
        .collect();
    let renamed = plan_renames(items, modules, &keys);
    let canonical = |module: usize, name: &str| -> String {
        renamed
            .get(module)
            .and_then(|r| r.get(name))
            .cloned()
            .unwrap_or_else(|| name.to_owned())
    };

    let mut owners = DeclModules::default();
    record_owners(&mut owners, modules, &keys, &canonical);

    let mut scopes = Vec::with_capacity(modules.len());
    for idx in 0..modules.len() {
        scopes.push(module_scope(idx, items, modules, &keys, &canonical)?);
    }
    let foreign = |class: Class| -> Vec<BTreeSet<String>> {
        (0..keys.len())
            .map(|idx| spelled_elsewhere(idx, &keys, &canonical, class))
            .collect()
    };
    let (foreign_types, foreign_callables) = (foreign(Class::TypeLike), foreign(Class::Callable));
    let groups = group_members(items, modules, &scopes, Ns::Tapes, tape_members);
    let token_names = group_members(items, modules, &scopes, Ns::Tokens, token_members);
    let machine_consts = machine_const_params(items, modules, &foreign_types, &canonical);
    let nat_params = NatPositions::new(items, modules, &canonical);
    let renames_consts = machine_consts.values().flatten().any(|(from, to)| from != to);

    for (idx, m) in modules.iter().enumerate() {
        let module_items = items.get_mut(m.items.clone()).unwrap_or_default();
        if !renames_consts
            && !needs_rewrite(
                module_items,
                &scopes[idx],
                &foreign_types[idx],
                &foreign_callables[idx],
            )
        {
            continue;
        }
        let rewriter = Renamer {
            scope: &scopes[idx],
            foreign_types: &foreign_types[idx],
            foreign_callables: &foreign_callables[idx],
            groups: &groups,
            token_names: &token_names,
            locals: BTreeSet::new(),
            type_params: BTreeMap::new(),
            const_params: BTreeSet::new(),
            machine_consts: &machine_consts,
            nat_params: &nat_params,
            effect: None,
        };
        let position = |id: &str| modules.iter().position(|m| m.id == id);
        for item in module_items {
            rewriter.top_item(item, |name| canonical(idx, name));
            match item {
                TopItem::UseLawGroup(u) => {
                    let target = qualified_module_id(&m.id, u.package.as_deref(), &u.module);
                    if let Some(t) = position(&target) {
                        u.name = canonical(t, &u.name);
                    }
                }
                TopItem::Import {
                    package,
                    module,
                    names,
                    ..
                } => {
                    let target = qualified_module_id(&m.id, package.as_deref(), module);
                    let Some(t) = position(&target) else {
                        continue;
                    };
                    for n in names {
                        let origin = modules[t]
                            .reexports
                            .iter()
                            .find(|(k, _)| k.1 == *n)
                            .and_then(|(_, id)| position(id))
                            .unwrap_or(t);
                        *n = canonical(origin, n);
                    }
                }
                _ => {}
            }
        }
        if idx + 1 == modules.len() {
            rewriter.tests(tests);
        }
    }
    canonicalize_exports(modules, &canonical);
    Ok(owners)
}

/// Rewrites every export (and re-export) to the canonical name of its declaring module.
fn canonicalize_exports(modules: &mut [ModuleInfo], canonical: &impl Fn(usize, &str) -> String) {
    let origins: Vec<BTreeMap<DeclKey, usize>> = (0..modules.len())
        .map(|idx| {
            modules[idx]
                .reexports
                .keys()
                .map(|k| (k.clone(), export_origin(modules, idx, k)))
                .collect()
        })
        .collect();
    for (idx, m) in modules.iter_mut().enumerate() {
        let origin = |key: &DeclKey| origins[idx].get(key).copied().unwrap_or(idx);
        m.exports = std::mem::take(&mut m.exports)
            .into_iter()
            .map(|k| (k.0, canonical(origin(&k), &k.1)))
            .collect();
        m.reexports = std::mem::take(&mut m.reexports)
            .into_iter()
            .map(|(k, id)| ((k.0, canonical(origin(&k), &k.1)), id))
            .collect();
    }
}

/// Module declaring `key`, exported by module `target`: `target` unless it re-exports `key`.
fn export_origin(modules: &[ModuleInfo], target: usize, key: &DeclKey) -> usize {
    modules[target]
        .reexports
        .get(key)
        .and_then(|id| modules.iter().position(|m| m.id == *id))
        .unwrap_or(target)
}

/// Per module, the source spelling of every declaration that needs an owner-qualified name.
fn plan_renames(
    items: &[TopItem],
    modules: &[ModuleInfo],
    keys: &[Vec<DeclKey>],
) -> Vec<BTreeMap<String, String>> {
    let mut declared: BTreeMap<(Class, String), BTreeSet<usize>> = BTreeMap::new();
    let mut taken: BTreeSet<String> = BTreeSet::new();
    for (idx, ks) in keys.iter().enumerate() {
        for key in ks {
            taken.extend(with_generated(key).map(|k| k.1));
            for slot in occupied(key) {
                declared.entry(slot).or_default().insert(idx);
            }
        }
    }
    let root = modules.len().saturating_sub(1);
    let builtin_uses = builtin_type_uses(items, modules, keys);
    let mut renamed = vec![BTreeMap::new(); modules.len()];
    for (idx, ks) in keys.iter().enumerate().filter(|(idx, _)| *idx != root) {
        for key in ks {
            let collides = occupied(key)
                .any(|slot| declared.get(&slot).is_some_and(|owners| owners.len() > 1))
                || (classes(key, false).contains(&Class::TypeLike)
                    && builtin_uses
                        .get(&key.1)
                        .is_some_and(|users| users.iter().any(|user| *user != idx)));
            if !collides || renamed[idx].contains_key(&key.1) {
                continue;
            }
            let mut name = qualified_name(&key.1, &modules[idx].id);
            while !taken.insert(name.clone()) {
                name.push('_');
            }
            renamed[idx].insert(key.1.clone(), name);
        }
    }
    renamed
}

/// Modules that name a built-in type (`Span`, `Cst`) without declaring or importing it.
fn builtin_type_uses(
    items: &[TopItem],
    modules: &[ModuleInfo],
    keys: &[Vec<DeclKey>],
) -> BTreeMap<String, BTreeSet<usize>> {
    let mut out: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    for builtin in ["Span", "Cst", "SyntaxArena"] {
        if !keys.iter().flatten().any(|k| k.1 == builtin) {
            continue;
        }
        for (idx, m) in modules.iter().enumerate() {
            let own = keys[idx].iter().any(|k| k.1 == builtin);
            let imported = items.get(m.items.clone()).into_iter().flatten().any(|i| {
                matches!(i, TopItem::Import { names, .. } if names.iter().any(|n| n == builtin))
            });
            if !own && !imported {
                out.entry(builtin.to_owned()).or_default().insert(idx);
            }
        }
    }
    out
}

type Bindings = BTreeMap<DeclKey, String>;

/// Names visible in module `idx`: its own declarations and its selective imports.
fn module_scope(
    idx: usize,
    items: &[TopItem],
    modules: &[ModuleInfo],
    keys: &[Vec<DeclKey>],
    canonical: &impl Fn(usize, &str) -> String,
) -> Result<Bindings, ScopeError> {
    let mut scope = Bindings::new();
    let mut slots: BTreeMap<(Class, String), String> = BTreeMap::new();
    for key in &keys[idx] {
        let to = canonical(idx, &key.1);
        for k in with_generated(key) {
            let name = derived(&key.1, &k.1, &to);
            scope.insert(k, name);
        }
        for slot in occupied(key) {
            slots.insert(slot, format!("{}::{}", modules[idx].id, key.1));
        }
    }
    let module_items = items.get(modules[idx].items.clone()).unwrap_or_default();
    let mut import = |target: usize, key: &DeclKey, span: Span| -> Result<(), ScopeError> {
        let origin = format!("{}::{}", modules[target].id, key.1);
        for slot in occupied(key) {
            if let Some(prior) = slots.get(&slot)
                && *prior != origin
            {
                return Err(ScopeError {
                    module: modules[idx].id.clone(),
                    error: LangError::refusal(
                        "duplicate-declaration",
                        span,
                        format!(
                            "`{}` is already bound to `{prior}` in module `{}` and cannot also name `{origin}`",
                            slot.1, modules[idx].id
                        ),
                    ),
                });
            }
            slots.insert(slot, origin.clone());
        }
        let to = canonical(target, &key.1);
        for k in with_generated(key) {
            let name = derived(&key.1, &k.1, &to);
            scope.insert(k, name);
        }
        Ok(())
    };
    let find = |package: Option<&str>, module: &str| {
        let id = qualified_module_id(&modules[idx].id, package, module);
        modules.iter().position(|m| m.id == id)
    };
    for item in module_items {
        match item {
            TopItem::Import {
                package,
                module,
                names,
                span,
                ..
            } => {
                if let Some(target) = find(package.as_deref(), module) {
                    for key in modules[target]
                        .exports
                        .iter()
                        .filter(|(_, n)| names.contains(n))
                    {
                        import(export_origin(modules, target, key), key, *span)?;
                    }
                }
            }
            TopItem::UseLawGroup(u) => {
                if let Some(target) = find(u.package.as_deref(), &u.module) {
                    import(target, &(Ns::LawGroup, u.name.clone()), u.span)?;
                }
            }
            _ => {}
        }
    }
    Ok(scope)
}

/// Canonical names of `class` declared by modules other than `idx`.
fn spelled_elsewhere(
    idx: usize,
    keys: &[Vec<DeclKey>],
    canonical: &impl Fn(usize, &str) -> String,
    class: Class,
) -> BTreeSet<String> {
    keys.iter()
        .enumerate()
        .filter(|(other, _)| *other != idx)
        .flat_map(|(other, ks)| {
            ks.iter()
                .filter(move |k| classes(k, false).contains(&class))
                .map(move |k| canonical(other, &k.1))
        })
        .collect()
}

/// Members of each group declaration, by canonical group name: `member` yields a member name or the
/// source spelling of a spread group.
fn group_members(
    items: &[TopItem],
    modules: &[ModuleInfo],
    scopes: &[Bindings],
    ns: Ns,
    member: impl Fn(&TopItem) -> Option<(&str, Vec<Result<&str, &str>>)>,
) -> BTreeMap<String, BTreeSet<String>> {
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (m, scope) in modules.iter().zip(scopes) {
        let canonical = |n: &str| {
            scope
                .get(&(ns, n.to_owned()))
                .cloned()
                .unwrap_or_else(|| n.to_owned())
        };
        for item in items.get(m.items.clone()).into_iter().flatten() {
            let Some((name, entries)) = member(item) else {
                continue;
            };
            let mut members = BTreeSet::new();
            for e in entries {
                match e {
                    Ok(n) => {
                        members.insert(n.to_owned());
                    }
                    Err(group) => {
                        members.extend(out.get(&canonical(group)).cloned().unwrap_or_default());
                    }
                }
            }
            out.entry(canonical(name)).or_default().extend(members);
        }
    }
    out
}

fn tape_members(item: &TopItem) -> Option<(&str, Vec<Result<&str, &str>>)> {
    let TopItem::TapesGroup { name, decls, .. } = item else {
        return None;
    };
    let entries = decls
        .iter()
        .map(|d| match d {
            TapeDecl::Field { name, .. } => Ok(name.as_str()),
            TapeDecl::Spread { group, .. } => Err(group.as_str()),
        })
        .collect();
    Some((name, entries))
}

fn token_members(item: &TopItem) -> Option<(&str, Vec<Result<&str, &str>>)> {
    let TopItem::TokensGroup { name, entries, .. } = item else {
        return None;
    };
    let entries = entries
        .iter()
        .map(|e| match e {
            TokenGroupEntry::Token(t) => Ok(t.name.as_str()),
            TokenGroupEntry::Spread { group, .. } => Err(group.as_str()),
        })
        .collect();
    Some((name, entries))
}

/// Records the module of every declaration by its canonical name.
fn record_owners(
    owners: &mut DeclModules,
    modules: &[ModuleInfo],
    keys: &[Vec<DeclKey>],
    canonical: &impl Fn(usize, &str) -> String,
) {
    for (idx, m) in modules.iter().enumerate() {
        for key in &keys[idx] {
            let name = canonical(idx, &key.1);
            if name != key.1 {
                owners.record_spelling(name.clone(), key.1.clone());
            }
            owners.insert((key.0, name), m.id.clone());
        }
    }
}

/// For every generic declaration, by canonical name, which of its parameters are const `Nat`s.
#[derive(Default)]
struct NatPositions {
    types: BTreeMap<String, Vec<bool>>,
    callables: BTreeMap<String, Vec<bool>>,
}

impl NatPositions {
    fn new(
        items: &[TopItem],
        modules: &[ModuleInfo],
        canonical: &impl Fn(usize, &str) -> String,
    ) -> Self {
        let mut out = Self::default();
        for (idx, m) in modules.iter().enumerate() {
            for item in items.get(m.items.clone()).unwrap_or_default() {
                let (name, params, owners) = match item {
                    TopItem::Struct(d) => (&d.name, &d.generic_params, &mut out.types),
                    TopItem::Enum(d) => (&d.name, &d.generic_params, &mut out.types),
                    TopItem::Machine(d) => (&d.name, &d.generic_params, &mut out.types),
                    TopItem::Abi(d) | TopItem::Effect(d) => (&d.name, &d.generic_params, &mut out.types),
                    TopItem::Fn(d) => (&d.name, &d.generic_params, &mut out.callables),
                    _ => continue,
                };
                let positions = nat_positions(params);
                if positions.contains(&true) {
                    owners.insert(canonical(idx, name), positions);
                }
            }
        }
        out
    }

    fn get(&self, applied: Applied<'_>) -> Option<&Vec<bool>> {
        match applied {
            Applied::Type(n) => self.types.get(n),
            Applied::Callable(n) => self.callables.get(n),
        }
    }
}

/// Source and final names of the const `Nat` parameters of every machine, by canonical name.
fn machine_const_params(
    items: &[TopItem],
    modules: &[ModuleInfo],
    foreign_types: &[BTreeSet<String>],
    canonical: &impl Fn(usize, &str) -> String,
) -> BTreeMap<String, Vec<(String, String)>> {
    let mut out = BTreeMap::new();
    for (idx, m) in modules.iter().enumerate() {
        for item in items.get(m.items.clone()).unwrap_or_default() {
            let TopItem::Machine(m) = item else { continue };
            let consts: Vec<_> = m
                .generic_params
                .iter()
                .filter(|p| matches!(p, GenericParam::ConstNat { .. }))
                .map(|p| (p.name().to_owned(), uncaptured(p.name(), &foreign_types[idx])))
                .collect();
            if !consts.is_empty() {
                out.insert(canonical(idx, &m.name), consts);
            }
        }
    }
    out
}

/// `name`, or its first spelling with trailing underscores that no type of another module has.
fn uncaptured(name: &str, foreign_types: &BTreeSet<String>) -> String {
    let mut name = name.to_owned();
    while foreign_types.contains(&name) {
        name.push('_');
    }
    name
}

/// Whether any name written in `items` can change or be captured from another module.
fn needs_rewrite(
    items: &[TopItem],
    scope: &Bindings,
    foreign_types: &BTreeSet<String>,
    foreign_callables: &BTreeSet<String>,
) -> bool {
    let captured = |p: &GenericParam| foreign_types.contains(p.name());
    scope.iter().any(|((_, from), to)| from != to)
        || items.iter().any(|item| match item {
            TopItem::Struct(s) => s.generic_params.iter().any(captured),
            TopItem::Enum(e) => e.generic_params.iter().any(captured),
            TopItem::Fn(f) => f.generic_params.iter().any(captured),
            TopItem::Machine(m) => m.generic_params.iter().any(captured),
            TopItem::Refinement(r) => r.generic_params.iter().any(captured),
            TopItem::Effect(h) | TopItem::Abi(h) => {
                h.generic_params.iter().any(captured)
                    || h.fns.iter().any(|f| foreign_callables.contains(&f.name))
            }
            _ => false,
        })
}

const TYPE_SPACES: &[Ns] = &[Ns::Type, Ns::Effect, Ns::Abi, Ns::Machine];
const CTOR_SPACES: &[Ns] = &[Ns::Type, Ns::Machine];
const CALL_SPACES: &[Ns] = &[Ns::Value, Ns::Query, Ns::Relation, Ns::Law];

/// Rewrites the references of one module to canonical names.
#[derive(Clone)]
struct Renamer<'s> {
    scope: &'s Bindings,
    foreign_types: &'s BTreeSet<String>,
    foreign_callables: &'s BTreeSet<String>,
    groups: &'s BTreeMap<String, BTreeSet<String>>,
    token_names: &'s BTreeMap<String, BTreeSet<String>>,
    locals: BTreeSet<String>,
    type_params: BTreeMap<String, String>,
    /// Source names of the `type_params` that are const `Nat` parameters, readable as values.
    const_params: BTreeSet<String>,
    /// Source and final names of the const `Nat` parameters of each canonical machine.
    machine_consts: &'s BTreeMap<String, Vec<(String, String)>>,
    nat_params: &'s NatPositions,
    /// Canonical name and operations of the `effect` whose laws are being rewritten.
    effect: Option<(String, BTreeSet<String>)>,
}

impl Renamer<'_> {
    fn tests(&self, tests: &mut [TestDecl]) {
        for t in tests {
            self.hook_binds(&mut t.hook_binds);
            self.expr(&mut t.body);
        }
    }

    fn name(&self, name: &mut String, spaces: &[Ns]) {
        let mut key = (Ns::Type, std::mem::take(name));
        for &ns in spaces {
            key.0 = ns;
            if let Some(to) = self.scope.get(&key) {
                name.clone_from(to);
                return;
            }
        }
        *name = key.1;
    }

    fn local_or_const(&self, name: &mut String) {
        if self.locals.contains(name.as_str()) {
            return;
        }
        if self.const_params.contains(name.as_str())
            && let Some(to) = self.type_params.get(name.as_str())
        {
            name.clone_from(to);
        } else {
            self.name(name, &[Ns::Constant]);
        }
    }

    fn ty(&self, t: &mut TypeExpr) {
        match t {
            TypeExpr::Named(n, args) => {
                if let Some(to) = self.type_params.get(n.as_str()) {
                    n.clone_from(to);
                } else {
                    self.name(n, TYPE_SPACES);
                }
                self.type_args(Applied::Type(n), args);
            }
            TypeExpr::Option(x)
            | TypeExpr::List(x)
            | TypeExpr::Set(x)
            | TypeExpr::Pool(x)
            | TypeExpr::Trace(x)
            | TypeExpr::MachineStates(x, _) => self.ty(x),
            TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
                self.ty(a);
                self.ty(b);
            }
            TypeExpr::ConstNat(e) => {
                if let Some(renamed) = e.rename_vars(|v| {
                    self.type_params
                        .get(v)
                        .or_else(|| self.scope.get(&(Ns::Constant, v.to_owned())))
                        .cloned()
                        .unwrap_or_else(|| v.to_owned())
                }) {
                    *e = renamed;
                }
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
            | TypeExpr::Bytes => {}
        }
    }

    /// Renames the generic arguments of `applied`, whose name is already canonical. A lone name in
    /// a const `Nat` position denotes a parameter or a constant, never a type.
    fn type_args(&self, applied: Applied<'_>, args: &mut [TypeExpr]) {
        let positions = self.nat_params.get(applied);
        for (i, t) in args.iter_mut().enumerate() {
            if positions.and_then(|p| p.get(i)) == Some(&true)
                && let TypeExpr::Named(n, inner) = t
                && inner.is_empty()
                && !self.type_params.contains_key(n.as_str())
                && let Some(to) = self.scope.get(&(Ns::Constant, n.clone()))
            {
                n.clone_from(to);
            } else {
                self.ty(t);
            }
        }
    }

    /// Binds a generic parameter. One that shares its spelling with a type of another module is
    /// alpha-renamed, so no declaration outside this module can capture it.
    fn type_param(&mut self, name: &mut String) {
        let source = name.clone();
        *name = uncaptured(name, self.foreign_types);
        self.type_params.insert(source, name.clone());
    }

    fn generics(&mut self, params: &mut [GenericParam]) {
        for p in &mut *params {
            if let GenericParam::ConstNat { name, .. } = p {
                self.const_params.insert(name.clone());
            }
            match p {
                GenericParam::Type { name, .. }
                | GenericParam::ConstNat { name, .. }
                | GenericParam::RefBound { name, .. } => self.type_param(name),
            }
        }
        for p in params {
            match p {
                GenericParam::Type {
                    abi_bound: Some(t), ..
                } => self.ty(t),
                GenericParam::RefBound {
                    impl_ty, spec_ty, ..
                } => {
                    self.ty(impl_ty);
                    self.ty(spec_ty);
                }
                GenericParam::Type {
                    abi_bound: None, ..
                }
                | GenericParam::ConstNat { .. } => {}
            }
        }
    }

    fn params(&mut self, params: &mut [Param]) {
        for p in params {
            self.ty(&mut p.ty);
            self.locals.insert(p.name.clone());
        }
    }

    fn variants(&self, vs: &mut [VariantDecl]) {
        for v in vs {
            match &mut v.kind {
                VariantKind::Unit => {}
                VariantKind::Tuple(ts) => ts.iter_mut().for_each(|t| self.ty(t)),
                VariantKind::Struct(fs) => fs.iter_mut().for_each(|f| self.ty(&mut f.ty)),
            }
        }
    }

    fn tapes(&mut self, ts: &mut [TapeDecl]) {
        for t in ts {
            match t {
                TapeDecl::Field { name, ty, .. } => {
                    self.ty(ty);
                    self.locals.insert(name.clone());
                }
                TapeDecl::Spread { group, .. } => {
                    self.name(group, &[Ns::Tapes]);
                    self.locals.extend(
                        self.groups
                            .get(group.as_str())
                            .into_iter()
                            .flatten()
                            .cloned(),
                    );
                }
            }
        }
    }

    fn top_item(&self, item: &mut TopItem, rename: impl Fn(&str) -> String) {
        let mut cx = self.clone();
        match item {
            TopItem::Import { .. } | TopItem::UseLawGroup(_) => {}
            TopItem::Const {
                name, ty, value, ..
            } => {
                *name = rename(name);
                cx.ty(ty);
                cx.expr(value);
            }
            TopItem::Struct(s) => {
                s.name = rename(&s.name);
                cx.generics(&mut s.generic_params);
                s.fields.iter_mut().for_each(|f| cx.ty(&mut f.ty));
            }
            TopItem::Enum(e) => {
                e.name = rename(&e.name);
                cx.generics(&mut e.generic_params);
                cx.variants(&mut e.variants);
            }
            TopItem::Fn(f) => {
                f.name = rename(&f.name);
                cx.generics(&mut f.generic_params);
                cx.params(&mut f.params);
                cx.ty(&mut f.ret_ty);
                for e in f.requires.iter_mut().chain(&mut f.decreases) {
                    cx.expr(e);
                }
                cx.expr(&mut f.body);
            }
            TopItem::TapesGroup { name, decls, .. } => {
                *name = rename(name);
                cx.tapes(decls);
            }
            TopItem::TokensGroup { name, entries, .. } => {
                *name = rename(name);
                for e in entries {
                    match e {
                        TokenGroupEntry::Spread { group, .. } => cx.name(group, &[Ns::Tokens]),
                        TokenGroupEntry::Token(t) => t.ty.iter_mut().for_each(|t| cx.ty(t)),
                    }
                }
            }
            TopItem::Effect(h) | TopItem::Abi(h) => {
                h.name = rename(&h.name);
                cx.iface(h);
            }
            TopItem::Law(l) => {
                l.name = rename(&l.name);
                cx.law(l);
            }
            TopItem::LawGroup(g) => {
                g.name = rename(&g.name);
                for l in &mut g.laws {
                    cx.clone().law(l);
                }
            }
            TopItem::Relation(r) => {
                r.name = rename(&r.name);
                cx.params(&mut r.params);
            }
            TopItem::Refinement(r) => {
                r.name = rename(&r.name);
                cx.generics(&mut r.generic_params);
                cx.ty(&mut r.impl_ty);
                cx.ty(&mut r.spec_ty);
                match &mut r.map_expr {
                    Some(Expr::Var(name, _)) => cx.name(name, &[Ns::Relation, Ns::Value]),
                    Some(e) => cx.expr(e),
                    None => {}
                }
                cx.using(&mut r.using_groups);
            }
            TopItem::Mapping(m) => {
                m.name = rename(&m.name);
                cx.ty(&mut m.src_ty);
                cx.ty(&mut m.dst_ty);
                for arm in &mut m.arms {
                    cx.pat(&mut arm.lhs);
                    cx.pat(&mut arm.rhs);
                }
            }
            TopItem::Grammar(g) => {
                g.name = rename(&g.name);
                cx.grammar(g);
            }
            TopItem::Machine(m) => {
                m.name = rename(&m.name);
                cx.machine(m);
            }
            TopItem::Query(q) => {
                q.name = rename(&q.name);
                cx.params(&mut q.params);
                cx.ty(&mut q.ret_ty);
                cx.expr(&mut q.body);
            }
        }
    }

    fn iface(&mut self, h: &mut HookDecl) {
        self.generics(&mut h.generic_params);
        for f in &mut h.fns {
            self.clone().params(&mut f.params);
            self.ty(&mut f.ret_ty);
        }
        for r in &mut h.rules {
            self.clone().params(&mut r.params);
            r.ret_ty.iter_mut().for_each(|t| self.ty(t));
        }
        if h.kind == super::ast::IfaceKind::Effect {
            let ops = h.fns.iter().map(|f| f.name.clone()).collect();
            self.effect = Some((h.name.clone(), ops));
        }
        for l in &mut h.laws {
            self.clone().law(l);
        }
    }

    fn using(&self, groups: &mut [UsingLawGroup]) {
        for u in groups {
            self.name(&mut u.group, &[Ns::LawGroup]);
        }
    }

    /// A law over a generic machine reads the const parameters of the machine by name.
    fn enter_machine_consts(&mut self, machine: &str) {
        for (from, to) in self.machine_consts.get(machine).into_iter().flatten() {
            self.const_params.insert(from.clone());
            self.type_params.insert(from.clone(), to.clone());
        }
    }

    fn law(&mut self, l: &mut LawDecl) {
        self.using(&mut l.using_groups);
        match &mut l.body {
            LawBody::Expr(e) => self.expr(e),
            LawBody::ForallVal { params, body } => {
                self.params(params);
                self.expr(body);
            }
            LawBody::Steps {
                s1,
                s2,
                machine,
                explicit_type_args,
                body,
                ..
            } => {
                self.name(machine, &[Ns::Machine]);
                self.type_args(Applied::Type(machine), explicit_type_args);
                self.enter_machine_consts(machine);
                self.locals.extend([s1.clone(), s2.clone()]);
                self.expr(body);
            }
            LawBody::Runs {
                first,
                mid,
                last,
                machine,
                explicit_type_args,
                body,
                ..
            } => {
                self.name(machine, &[Ns::Machine]);
                self.type_args(Applied::Type(machine), explicit_type_args);
                self.enter_machine_consts(machine);
                self.locals.extend([first.clone(), last.clone()]);
                self.locals.extend(mid.iter().cloned());
                self.expr(body);
            }
        }
    }

    fn machine(&mut self, m: &mut MachineDecl) {
        self.generics(&mut m.generic_params);
        m.ifaces.iter_mut().for_each(|t| self.ty(t));
        for h in &mut m.hooks {
            self.name(h, &[Ns::Effect]);
        }
        m.emits.iter_mut().for_each(|t| self.ty(t));
        for s in &mut m.stuck {
            self.name(&mut s.enum_name, CTOR_SPACES);
        }
        for item in &mut m.items {
            if let MachineItem::Tapes(ts, _) = item {
                self.tapes(ts);
            }
        }
        for item in &mut m.items {
            match item {
                MachineItem::Tapes(..) => {}
                MachineItem::States(vs, _) => self.variants(vs),
                MachineItem::Rule(r) => self.clone().rule(r),
            }
        }
    }

    fn rule(&mut self, r: &mut RuleDecl) {
        if let Some((target, _)) = &mut r.delegate {
            self.name(target, CALL_SPACES);
        }
        r.ret_ty.iter_mut().for_each(|t| self.ty(t));
        for (name, t) in r.input.iter_mut().chain(&mut r.extra_inputs) {
            self.ty(t);
            self.locals.insert(name.clone());
        }
        if let Some(st) = &mut r.state_trans {
            self.state_pat(&mut st.from);
        }
        for d in &mut r.diffs {
            self.bind(&mut d.pat);
        }
        for wc in &mut r.where_clauses {
            match wc {
                WhereClause::Requires(e, _) | WhereClause::Emit(e, _) => self.expr(e),
                WhereClause::Let(p, e, _) => {
                    self.expr(e);
                    self.bind(p);
                }
                WhereClause::RequiresElse(e, arm, _) => {
                    self.expr(e);
                    self.clone().else_arm(arm);
                }
                WhereClause::LetElse(p, e, arm, _) => {
                    self.expr(e);
                    self.clone().else_arm(arm);
                    self.bind(p);
                }
            }
        }
        for d in &mut r.diffs {
            d.after.iter_mut().for_each(|e| self.expr(e));
        }
        r.ret_expr.iter_mut().for_each(|e| self.expr(e));
        if let Some(st) = &mut r.state_trans {
            self.state_expr(&mut st.to);
        }
    }

    fn else_arm(&mut self, arm: &mut ElseArm) {
        for item in &mut arm.items {
            match item {
                ElseItem::Let(p, e, _) => {
                    self.expr(e);
                    self.bind(p);
                }
                ElseItem::Emit(e, _) | ElseItem::Update(_, e, _) => self.expr(e),
                ElseItem::Goto(st, _) => self.state_expr(st),
            }
        }
    }

    fn state_expr(&self, se: &mut StateExpr) {
        match se {
            StateExpr::Unit(_) => {}
            StateExpr::Tuple(_, es) => self.all(es),
            StateExpr::Struct(_, fs) => fs.iter_mut().for_each(|(_, e)| self.expr(e)),
            StateExpr::If {
                cond,
                then_st,
                else_st,
            } => {
                self.expr(cond);
                self.state_expr(then_st);
                self.state_expr(else_st);
            }
            StateExpr::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                for (p, st) in arms {
                    let mut arm = self.clone();
                    arm.bind(p);
                    arm.state_expr(st);
                }
            }
        }
    }

    fn state_pat(&mut self, sp: &mut StatePat) {
        match sp {
            StatePat::Unit(_) => {}
            StatePat::Tuple(_, ps) => ps.iter_mut().for_each(|p| self.bind(p)),
            StatePat::Struct(_, fs) => self.bind_fields(fs),
        }
    }

    fn bind_fields(&mut self, fs: &mut [FieldPat]) {
        for f in fs {
            match f {
                FieldPat::Named(_, p) => self.bind(p),
                FieldPat::Shorthand(n) => {
                    self.locals.insert(n.clone());
                }
                FieldPat::Rest => {}
            }
        }
    }

    fn bind(&mut self, p: &mut Pat) {
        self.pat(p);
        let mut binders = BTreeMap::new();
        collect_pat_spans(p, &mut binders);
        self.locals.extend(binders.into_keys());
    }

    fn pat(&self, p: &mut Pat) {
        match p {
            Pat::Ctor {
                enum_name, args, ..
            } => {
                self.name(enum_name, CTOR_SPACES);
                for a in args.iter_mut() {
                    self.pat(a);
                }
            }
            Pat::CtorStruct {
                enum_name, fields, ..
            } => {
                self.name(enum_name, CTOR_SPACES);
                self.field_pats(fields);
            }
            Pat::Struct { name, fields, .. } => {
                for n in name.iter_mut() {
                    self.name(n, CTOR_SPACES);
                }
                self.field_pats(fields);
            }
            Pat::At(_, x, _)
            | Pat::Some(x, _)
            | Pat::Ok(x, _)
            | Pat::Err(x, _)
            | Pat::Neg(x, _)
            | Pat::ListSingle(x, _) => self.pat(x),
            Pat::Or(a, b, _)
            | Pat::Tuple(a, b, _, _)
            | Pat::ListCons {
                head: a, tail: b, ..
            } => {
                self.pat(a);
                self.pat(b);
            }
            Pat::TupleList(ps, _) => ps.iter_mut().for_each(|p| self.pat(p)),
            Pat::Wild(_)
            | Pat::Int(..)
            | Pat::BigInt(..)
            | Pat::Float(..)
            | Pat::Bool(..)
            | Pat::Str(..)
            | Pat::Var(..)
            | Pat::None(_)
            | Pat::Bits(..)
            | Pat::ListEmpty(_) => {}
        }
    }

    fn field_pats(&self, fs: &mut [FieldPat]) {
        for f in fs {
            if let FieldPat::Named(_, p) = f {
                self.pat(p);
            }
        }
    }

    fn grammar(&self, g: &mut GrammarDeclBlock) {
        if !matches!(g.source.as_str(), "Str" | "Bytes") {
            self.name(&mut g.source, &[Ns::Tokens, Ns::Machine]);
        }
        let mut symbols: BTreeSet<String> = self
            .token_names
            .get(g.source.as_str())
            .cloned()
            .unwrap_or_default();
        for item in &g.items {
            match item {
                GrammarItemDecl::NonTermBlock { name, .. } => {
                    symbols.insert(name.clone());
                }
                GrammarItemDecl::InlineToken(t) => {
                    symbols.insert(t.name.clone());
                }
                GrammarItemDecl::Precedence { .. }
                | GrammarItemDecl::Format { .. }
                | GrammarItemDecl::Rule { .. } => {}
            }
        }
        self.name(&mut g.ast_ty, &[Ns::Type]);
        self.grammar_items(&mut g.items, &symbols);
    }

    fn grammar_items(&self, items: &mut [GrammarItemDecl], symbols: &BTreeSet<String>) {
        for item in items {
            match item {
                GrammarItemDecl::InlineToken(t) => t.ty.iter_mut().for_each(|t| self.ty(t)),
                GrammarItemDecl::Precedence { levels, .. } => {
                    for (enum_name, _) in levels.iter_mut().flat_map(|l| &mut l.ctors) {
                        self.name(enum_name, &[Ns::Type]);
                    }
                }
                GrammarItemDecl::Format { directives, .. } => {
                    for d in directives.iter_mut() {
                        self.format(d);
                    }
                }
                GrammarItemDecl::NonTermBlock {
                    params,
                    ast_ty,
                    items,
                    ..
                } => {
                    self.name(ast_ty, &[Ns::Type]);
                    let mut inner = self.clone();
                    inner.params(params);
                    inner.grammar_items(items, symbols);
                }
                GrammarItemDecl::Rule {
                    items, rhs, guard, ..
                } => {
                    let mut inner = self.clone();
                    for sym in items {
                        inner.grammar_symbol(sym, symbols);
                    }
                    match rhs {
                        GrammarRhs::Ctor { enum_name, .. }
                        | GrammarRhs::UnitCtor { enum_name, .. } => {
                            self.name(enum_name, CTOR_SPACES);
                        }
                        GrammarRhs::BracketVar(_) => {}
                    }
                    for e in guard.iter_mut() {
                        inner.expr(e);
                    }
                }
            }
        }
    }

    fn grammar_symbol(&mut self, sym: &mut GrammarItem, symbols: &BTreeSet<String>) {
        match sym {
            GrammarItem::Lit(_) => {}
            GrammarItem::TokCap { var, .. } | GrammarItem::NonTerm(var) => {
                self.locals.insert(var.clone());
            }
            GrammarItem::TokVariant {
                enum_name, vars, ..
            } => {
                self.name(enum_name, &[Ns::Type]);
                self.locals.extend(vars.iter().cloned());
            }
            GrammarItem::ByteRead { var, len_expr, .. } => {
                for e in len_expr.iter_mut() {
                    self.expr(e);
                }
                self.locals.insert(var.clone());
            }
            GrammarItem::TypedNonTerm {
                var, nonterm, args, ..
            } => {
                if !symbols.contains(nonterm.as_str()) {
                    self.name(nonterm, &[Ns::Mapping]);
                }
                self.all(args);
                self.locals.insert(var.clone());
            }
        }
    }

    fn format(&self, d: &mut FormatDirective) {
        match d {
            FormatDirective::Tight(ts)
            | FormatDirective::Line(ts)
            | FormatDirective::SoftLine(ts)
            | FormatDirective::BlankLine(ts)
            | FormatDirective::Chain(ts)
            | FormatDirective::Group(ts)
            | FormatDirective::Block(ts)
            | FormatDirective::Inline(ts)
            | FormatDirective::Indent(ts)
            | FormatDirective::Steerable { targets: ts, .. }
            | FormatDirective::Verbatim(ts) => self.format_targets(ts),
            FormatDirective::Scoped {
                scopes, directives, ..
            } => {
                self.format_targets(scopes);
                for d in directives.iter_mut() {
                    self.format(d);
                }
            }
            FormatDirective::TightBefore(_)
            | FormatDirective::TightAfter(_)
            | FormatDirective::TightAround(_)
            | FormatDirective::SpaceBefore(_)
            | FormatDirective::SpaceAfter(_)
            | FormatDirective::TightInside { .. }
            | FormatDirective::SpaceInside { .. } => {}
        }
    }

    fn format_targets(&self, ts: &mut [FormatTarget]) {
        for t in ts {
            match t {
                FormatTarget::Ctor { enum_name, .. }
                | FormatTarget::CtorField { enum_name, .. } => {
                    self.name(enum_name, CTOR_SPACES);
                }
                FormatTarget::NonTerm(_) => {}
            }
        }
    }

    fn all(&self, es: &mut [Expr]) {
        for e in es.iter_mut() {
            self.expr(e);
        }
    }

    fn hook_binds(&self, hbs: &mut [HookBind]) {
        for hb in hbs {
            self.name(&mut hb.hook, &[Ns::Effect]);
            self.all(&mut hb.args);
            self.expr(&mut hb.result);
        }
    }

    fn with_locals<const N: usize>(&self, names: [&String; N]) -> Self {
        let mut sub = self.clone();
        sub.locals.extend(names.into_iter().cloned());
        sub
    }

    /// A bare effect operation in an `effect` law is spelled out when another module declares a
    /// callable of the same name, so that declaration cannot capture it.
    fn effect_call(&self, e: &mut Expr) {
        if let Expr::Call {
            callee, args, span, ..
        } = e
            && let Some((effect, ops)) = &self.effect
            && ops.contains(callee.as_str())
            && self.foreign_callables.contains(callee.as_str())
            && !CALL_SPACES
                .iter()
                .any(|ns| self.scope.contains_key(&(*ns, callee.clone())))
        {
            *e = Expr::QualCall {
                ns: effect.clone(),
                op: std::mem::take(callee),
                explicit_type_args: Vec::new(),
                args: Some(std::mem::take(args)),
                span: *span,
            };
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive traversal over every `Expr` variant without a wildcard arm"
    )]
    fn expr(&self, e: &mut Expr) {
        self.effect_call(e);
        match e {
            Expr::Unconstrained(t, _) => self.ty(t),
            Expr::Unit(_)
            | Expr::Int(..)
            | Expr::BigInt(..)
            | Expr::Float(..)
            | Expr::Bool(..)
            | Expr::Str(..)
            | Expr::None(_) => {}
            Expr::Var(n, _) => self.local_or_const(n),
            Expr::Pipe { lhs: a, rhs: b, .. }
            | Expr::Tuple(a, b, _, _)
            | Expr::ListCons {
                head: a, tail: b, ..
            }
            | Expr::Binary { lhs: a, rhs: b, .. } => {
                self.expr(a);
                self.expr(b);
            }
            Expr::TupleList(es, _) | Expr::List(es, _) => self.all(es),
            Expr::Forall {
                var, list_id, pred, ..
            }
            | Expr::Exists {
                var, list_id, pred, ..
            } => {
                self.local_or_const(list_id);
                self.with_locals([var]).expr(pred);
            }
            Expr::Some(x, _)
            | Expr::Ok(x, _)
            | Expr::Err(x, _)
            | Expr::Try(x, _)
            | Expr::Discard(x, _)
            | Expr::Field { base: x, .. }
            | Expr::Unary { expr: x, .. } => self.expr(x),
            Expr::MachineInit {
                machine,
                explicit_type_args,
                fields,
                hook_binds,
                ..
            } => {
                self.name(machine, &[Ns::Machine]);
                self.type_args(Applied::Type(machine), explicit_type_args);
                for (_, e) in fields.iter_mut() {
                    self.expr(e);
                }
                self.hook_binds(hook_binds);
            }
            Expr::MachineRun {
                machine,
                explicit_type_args,
                fields,
                handle_arms,
                hook_binds,
                ..
            } => {
                self.name(machine, &[Ns::Machine]);
                self.type_args(Applied::Type(machine), explicit_type_args);
                for (_, e) in fields.iter_mut() {
                    self.expr(e);
                }
                for arm in handle_arms {
                    let mut sub = self.clone();
                    sub.state_pat(&mut arm.state_pat);
                    sub.expr(&mut arm.arg);
                }
                self.hook_binds(hook_binds);
            }
            Expr::ListFold {
                list,
                init,
                acc_var,
                elem_var,
                body,
                explicit_type_args,
                ..
            } => {
                self.type_args(Applied::Type("List"), explicit_type_args);
                self.expr(list);
                self.expr(init);
                self.with_locals([acc_var, elem_var]).expr(body);
            }
            Expr::QualCall {
                ns,
                explicit_type_args,
                args,
                ..
            } => {
                self.name(ns, &[Ns::Type, Ns::Machine, Ns::Effect]);
                self.type_args(Applied::Type(ns), explicit_type_args);
                for es in args.iter_mut() {
                    self.all(es);
                }
            }
            Expr::CtorStruct {
                enum_name,
                explicit_type_args,
                fields,
                ..
            } => {
                self.name(enum_name, CTOR_SPACES);
                self.type_args(Applied::Type(enum_name), explicit_type_args);
                for (_, e) in fields.iter_mut() {
                    self.expr(e);
                }
            }
            Expr::StructLit {
                name,
                explicit_type_args,
                base,
                fields,
                ..
            } => {
                self.name(name, &[Ns::Type]);
                self.type_args(Applied::Type(name), explicit_type_args);
                for b in base.iter_mut() {
                    self.expr(b);
                }
                for (_, e) in fields.iter_mut() {
                    self.expr(e);
                }
            }
            Expr::Call {
                callee,
                explicit_type_args,
                args,
                ..
            } => {
                self.name(callee, CALL_SPACES);
                self.type_args(Applied::Callable(callee), explicit_type_args);
                self.all(args);
            }
            Expr::MethodCall { base, args, .. } => {
                self.expr(base);
                self.all(args);
            }
            Expr::Assert { cond, rest, .. } => {
                self.expr(cond);
                for r in rest.iter_mut() {
                    self.expr(r);
                }
            }
            Expr::Let {
                pat,
                ty,
                value,
                body,
                ..
            } => {
                for t in ty.iter_mut() {
                    self.ty(t);
                }
                self.expr(value);
                let mut sub = self.clone();
                sub.bind(pat);
                sub.expr(body);
            }
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } => {
                self.expr(cond);
                self.expr(then_br);
                self.expr(else_br);
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.expr(scrutinee);
                for (p, body) in arms {
                    let mut arm = self.clone();
                    arm.bind(p);
                    arm.expr(body);
                }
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
                self.expr(trace);
                let mut sub = self.with_locals([s1, mid, s2]);
                for c in clauses {
                    match c {
                        QueryClause::Requires(e, _) => sub.expr(e),
                        QueryClause::RequiresForall {
                            var, list_id, pred, ..
                        } => {
                            sub.local_or_const(list_id);
                            sub.with_locals([var]).expr(pred);
                        }
                        QueryClause::Let(p, e, _) => {
                            sub.expr(e);
                            sub.bind(p);
                        }
                    }
                }
                sub.expr(then_br);
                self.expr(else_br);
            }
            Expr::IsPat { expr, pat, .. } => {
                self.pat(pat);
                self.expr(expr);
            }
            Expr::Lambda { params, body, .. } => {
                let mut sub = self.clone();
                for p in params.iter_mut() {
                    sub.bind(p);
                }
                sub.expr(body);
            }
            Expr::HandleEffect { expr, handlers, .. } => {
                self.expr(expr);
                for (effect, h) in handlers {
                    self.name(effect, &[Ns::Effect]);
                    self.expr(h);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::lang::ast::DeclNamespace as Ns;
    use crate::lang::core_ir::CoreProgram;
    use crate::lang::resolve::fixtures::TempWorkspace;
    use crate::lang::slice::SliceProfile;
    use crate::lang::{LangError, load_and_elaborate_with_overrides};
    use std::collections::BTreeMap;
    use std::path::{Path, PathBuf};

    fn load(entry: &Path) -> Result<CoreProgram, LangError> {
        load_and_elaborate_with_overrides(entry, &BTreeMap::new()).map(|(_, c)| c)
    }

    fn package(ws: &TempWorkspace, name: &str, version: &str, deps: &[&str], src: &str) -> PathBuf {
        let deps = deps
            .iter()
            .map(|d| format!("{d} = {{ path = \"../{d}\" }}\n"))
            .collect::<Vec<_>>()
            .concat();
        ws.write(
            &format!("{name}/kayo.toml"),
            &format!(
                "[package]\nname = \"{name}\"\nversion = \"{version}\"\nentry = \"m.kayo\"\n\n[dependencies]\n{deps}"
            ),
        );
        ws.write(&format!("{name}/m.kayo"), src)
    }

    fn step_package(step: &str) -> String {
        format!(
            "const K: U64 = {step};\n\
             fn helper(x: U64) -> U64 {{ x + K }}\n\
             pub struct Step {{ n: U64 }}\n\
             pub enum Op {{ Go(Step), Stop }}\n\
             pub fn STEP_step(s: Step) -> Step {{ new Step {{ n: helper(s.n) }} }}\n\
             pub fn STEP_run(o: Op) -> U64 {{ match o {{ Op::Go(s) => STEP_step(s).n, Op::Stop => 0 }} }}\n\
             pub law_group ring@\"1.0.0\" {{\n\
                 law helper_ge: forall x: U64. x < 100 ==> helper(x) >= x;\n\
                 premise extra: forall s: Step. STEP_step(s).n >= s.n;\n\
             }}\n"
        )
    }

    fn two_step_packages(ws: &TempWorkspace) {
        package(
            ws,
            "pa",
            "1.0.0",
            &[],
            &step_package("1").replace("STEP", "pa"),
        );
        package(
            ws,
            "pb",
            "2.0.0",
            &[],
            &step_package("2").replace("STEP", "pb"),
        );
    }

    #[test]
    fn packages_with_equal_private_and_public_names_elaborate_together() {
        let ws = TempWorkspace::new("q-two");
        two_step_packages(&ws);
        let entry = package(
            &ws,
            "app",
            "0.1.0",
            &["pa", "pb"],
            "import pa::m::{Step, pa_step};\n\
             import pb::m::{pb_run};\n\
             use law_group pa::m::ring@\"1.0.0\";\n\
             fn helper(x: U64) -> U64 { x * 3 }\n\
             fn go(s: Step) -> U64 { helper(pa_step(s).n) }\n\
             law go_le: forall s: Step. go(s) >= s.n using ring@\"1.0.0\" except { helper_ge };\n\
             test t { go(new Step { n: 4 }) }\n",
        );
        let core = load(&entry).expect("both packages elaborate together");
        for (ns, spelling) in [
            (Ns::Value, "helper"),
            (Ns::Type, "Step"),
            (Ns::LawGroup, "ring"),
        ] {
            let table = core.digest_table();
            let mut owners: Vec<(&str, &str)> = table
                .qual_keys
                .values()
                .filter(|q| q.ns == ns && q.name == spelling)
                .map(|q| (q.pkg.as_str(), q.module.as_str()))
                .collect();
            owners.sort_unstable();
            let want: &[(&str, &str)] = if ns == Ns::Value {
                &[("", "m"), ("pa", "m"), ("pb", "m")]
            } else {
                &[("pa", "m"), ("pb", "m")]
            };
            assert_eq!(owners, want, "{spelling}");
        }
        assert!(
            core.fns.iter().any(|f| f.name == "helper"),
            "root declarations keep their source names"
        );

        let used = &core
            .laws
            .iter()
            .find(|l| l.name == "go_le")
            .expect("law")
            .using_groups[0];
        assert!(core.law_groups.iter().any(|g| g.name == used.group));
        assert_eq!(
            core.decl_modules
                .get(Ns::LawGroup, &used.group)
                .map(String::as_str),
            Some("pa::m")
        );
        let z3 = core
            .try_slice(&[(Ns::Law, "go_le".to_owned())], SliceProfile::Z3)
            .expect("slice");
        assert_eq!(
            z3.law_groups.len(),
            1,
            "only the activated `ring` is sliced"
        );
        assert_eq!(z3.structs.len(), 1, "`pb::Step` is not reachable");
    }

    #[test]
    fn private_dependency_helpers_never_break_a_downstream_build() {
        let ws = TempWorkspace::new("q-private");
        for (extra, what) in [
            ("fn local_helper(x: U64) -> U64 { x }\n", "function"),
            (
                "struct T { x: U64 }\n",
                "type spelled like a generic parameter",
            ),
            ("const n: U64 = 9;\n", "constant spelled like a local"),
            ("law l: true;\n", "law"),
        ] {
            package(
                &ws,
                "pa",
                "1.0.0",
                &[],
                &format!("{extra}pub fn one() -> U64 {{ 1 }}\npub struct Out {{ v: U64 }}\n"),
            );
            let entry = package(
                &ws,
                "app",
                "0.1.0",
                &["pa"],
                "import pa::m::{one};\n\
                 struct Cell<T> { v: T }\n\
                 fn keep<T>(x: T) -> T { x }\n\
                 fn local_helper(n: U64) -> U64 { keep(n) + one() }\n\
                 law l: local_helper(1) == 2;\n",
            );
            load(&entry).unwrap_or_else(|e| panic!("private {what} leaked downstream: {e}"));
        }
        package(&ws, "pa", "1.0.0", &[], "pub fn id<T>(x: T) -> T { x }\n");
        let entry = package(
            &ws,
            "app",
            "0.1.0",
            &["pa"],
            "import pa::m::{id};\nstruct T { a: U64 }\nfn f(t: T) -> T { id(t) }\n",
        );
        load(&entry).expect("a root type never captures a dependency's generic parameter");
    }

    #[test]
    fn colliding_grammars_mappings_and_machines_keep_their_generated_callables() {
        let ws = TempWorkspace::new("q-gen");
        let lib = |v: &str| {
            format!(
                "enum E {{ A, B }}\n\
                 mapping codec : U8 <-> E {{ 0 <-> E::A, {v} <-> E::B, }}\n\
                 machine M {{ tapes {{ n: U8 }} rule step() {{ n: x => U8::wrapping_add(x, {v}) }} }}\n\
                 pub fn NAME(x: U8) -> U8 {{ match codec_decode(x) {{ Option::Some(e) => codec_encode(e), Option::None => 7 }} }}\n"
            )
        };
        package(&ws, "pa", "1.0.0", &[], &lib("1").replace("NAME", "ra"));
        package(&ws, "pb", "1.0.0", &[], &lib("2").replace("NAME", "rb"));
        let entry = package(
            &ws,
            "app",
            "0.1.0",
            &["pa", "pb"],
            "import pa::m::{ra};\nimport pb::m::{rb};\nfn f(x: U8) -> U8 { U8::wrapping_add(ra(x), rb(x)) }\n",
        );
        let core = load(&entry).expect("generated callables are qualified with their mapping");
        assert_eq!(core.mappings.len(), 2);
        assert_eq!(core.machines.len(), 2);
    }

    #[test]
    fn ambiguous_imports_are_refused_and_diagnostics_use_source_names() {
        let ws = TempWorkspace::new("q-ambiguous");
        two_step_packages(&ws);
        for main in [
            "import pa::m::{Step};\nimport pb::m::{Step};\n",
            "import pa::m::{Step};\nstruct Step { z: U8 }\n",
            "use law_group pa::m::ring@\"1.0.0\";\nuse law_group pb::m::ring@\"1.0.0\";\n",
        ] {
            let entry = package(&ws, "app", "0.1.0", &["pa", "pb"], main);
            let err = load(&entry).expect_err("ambiguous binding");
            assert_eq!(
                err.refusal_code(),
                Some("duplicate-declaration"),
                "{main}: {err}"
            );
            assert!(
                err.source_path().is_some_and(|p| p.ends_with("app/m.kayo")),
                "{err}"
            );
        }
        let entry = package(
            &ws,
            "app",
            "0.1.0",
            &["pa", "pb"],
            "import pa::m::{pa_step};\nimport pb::m::{Step};\nfn f(s: Step) -> U64 { pa_step(s).n }\n",
        );
        let err = load(&entry).expect_err("`pa::Step` and `pb::Step` are distinct types");
        let text = err.to_string();
        assert_eq!(err.refusal_code(), Some("type-mismatch"), "{text}");
        assert!(
            text.contains("pa::m::Step") && text.contains("pb::m::Step"),
            "{text}"
        );
    }

    #[test]
    fn same_module_duplicates_are_still_refused() {
        let ws = TempWorkspace::new("q-dup");
        package(
            &ws,
            "pa",
            "1.0.0",
            &[],
            "fn f() -> U64 { 1 }\nfn f() -> U64 { 2 }\npub fn g() -> U64 { 1 }\n",
        );
        let entry = package(
            &ws,
            "app",
            "0.1.0",
            &["pa"],
            "import pa::m::{g};\nfn f() -> U64 { g() }\n",
        );
        let err = load(&entry).expect_err("duplicate in one module");
        assert_eq!(err.refusal_code(), Some("duplicate-declaration"), "{err}");
    }

    #[test]
    fn declaration_digests_do_not_depend_on_the_compilation_root_or_on_siblings() {
        let ws = TempWorkspace::new("q-digest");
        two_step_packages(&ws);
        let as_root = load(&ws.root.join("pa/m.kayo"))
            .expect("pa as root")
            .digest_table();
        let entry = package(
            &ws,
            "app",
            "0.1.0",
            &["pa", "pb"],
            "import pa::m::{pa_run};\nimport pb::m::{pb_run};\n\
             fn helper() -> U64 { 1 }\nfn f() -> U64 { helper() }\n",
        );
        let as_dep = load(&entry).expect("pa as dependency").digest_table();
        let mut compared = 0;
        for (key, qual) in as_dep.qual_keys.iter().filter(|(_, q)| q.pkg == "pa") {
            let (root_key, _) = as_root
                .qual_keys
                .iter()
                .find(|(_, q)| q.decl_path() == qual.decl_path())
                .expect("same declarations");
            assert_eq!(
                as_dep.defs[key],
                as_root.defs[root_key],
                "{}",
                qual.decl_path()
            );
            compared += 1;
        }
        assert_eq!(compared, as_root.defs.len());

        let digest = |table: &crate::lang::core_hash::CoreDigestTable, pkg: &str| {
            let (key, _) = table
                .qual_keys
                .iter()
                .find(|(_, q)| q.pkg == pkg && q.name == "Step")
                .expect("Step");
            table.defs[key]
        };
        assert_eq!(
            digest(&as_dep, "pa").semantic,
            digest(&as_dep, "pb").semantic
        );
        assert_ne!(
            digest(&as_dep, "pa").transitive,
            digest(&as_dep, "pb").transitive,
            "equal declarations of distinct packages keep distinct identities"
        );
        package(
            &ws,
            "pa",
            "1.0.1",
            &[],
            &step_package("1").replace("STEP", "pa"),
        );
        let bumped = load(&ws.root.join("pa/m.kayo"))
            .expect("bumped")
            .digest_table();
        assert_ne!(
            digest(&bumped, "").transitive,
            digest(&as_root, "").transitive
        );
    }

    #[test]
    fn literals_equal_to_a_mangled_name_keep_distinct_digests() {
        let ws = TempWorkspace::new("q-literal");
        ws.write("lib.kayo", "pub fn helper() -> U8 { 1 }\n");
        let program = |text: &str| {
            let entry = ws.write(
                "main.kayo",
                &format!(
                    "import lib::{{}};\nfn helper() -> U8 {{ 2 }}\n\
                     pub fn a() -> Str {{ \"{text}\" }}\n\
                     pub transparent fn t() -> Str {{ \"{text}\" }}\n\
                     pub struct R {{ {text}: U8 }}\n"
                ),
            );
            let core = load(&entry).expect("loads");
            assert!(
                core.decl_modules.renamed().contains_key("helper_m3lib"),
                "lib::helper is renamed"
            );
            core.digest_table()
        };
        let x = program("helper_m3lib");
        let y = program("helper");
        assert_ne!(x.world1_digest, y.world1_digest);
        for (ns, name) in [(Ns::Value, "a"), (Ns::Value, "t"), (Ns::Type, "R")] {
            let key = (ns, name.to_owned());
            let (dx, dy) = (x.defs[&key], y.defs[&key]);
            assert_ne!(dx.semantic, dy.semantic, "{name} semantic");
            assert_ne!(dx.transitive, dy.transitive, "{name} transitive");
            if name != "a" {
                assert_ne!(dx.interface, dy.interface, "{name} interface");
            }
        }
        let helper = (Ns::Value, "helper".to_owned());
        assert_eq!(x.defs[&helper], y.defs[&helper]);
    }

    #[test]
    fn const_parameters_are_read_across_modules() {
        let ws = TempWorkspace::new("q-const-param");
        ws.write("other.kayo", "pub struct N { x: U8 }\npub const M: Int = 1;\n");
        ws.write(
            "lib.kayo",
            "pub machine C<const N: Nat> { tapes { n: Int } rule step() { n: x => x + N } }\n\
             pub fn width<const N: Nat>() -> Int { N }\n",
        );
        let entry = ws.write(
            "main.kayo",
            "import other::{};\nimport lib::{C, width};\nconst M: Int = 5;\n\
             fn own<const M: Nat>() -> Int { M + width::<M>() }\n\
             law up: forall [a, b] in C::steps. a.tapes.n + N == b.tapes.n + width::<N + 1>();\n\
             test t { own::<3>() + M }\ntest u { C::<2>::init({ n: 1 }).last.tapes.n }\n",
        );
        let core = load(&entry).expect("loads");
        let exe = core.executable().expect("closes");
        let fns: Vec<_> = exe.fns.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(fns, ["width__3", "own__3"]);
        assert_eq!(exe.laws.len(), 1);
    }

    #[test]
    fn use_law_group_privacy_reads_the_target_module_exports() {
        let ws = TempWorkspace::new("q-exports");
        ws.write(
            "a.kayo",
            "law_group g@\"1\" { law t: true; }\npub fn fa() -> U8 { 1 }\n",
        );
        ws.write("b.kayo", "pub law_group g@\"1\" { law t: true; }\n");
        let entry = ws.write(
            "main.kayo",
            "import a::{fa};\nuse law_group b::g@\"1\";\nlaw x: fa() == 1 using g@\"1\";\n",
        );
        load(&entry).expect("the exported group");
        let entry = ws.write("main.kayo", "import b::{g};\nuse law_group a::g@\"1\";\n");
        let err = load(&entry).expect_err("a::g is private, or ambiguous with b::g");
        assert_eq!(err.refusal_code(), Some("duplicate-declaration"), "{err}");
        let entry = ws.write("main.kayo", "use law_group a::g@\"1\";\n");
        ws.write(
            "c.kayo",
            "pub law_group g@\"1\" { law t: true; }\npub fn fc() -> U8 { 1 }\n",
        );
        let err = load(&entry).expect_err("private");
        assert_eq!(err.refusal_code(), Some("private-import"), "{err}");
        let entry = ws.write(
            "main.kayo",
            "import c::{fc};\nuse law_group a::g@\"1\";\nfn f() -> U8 { fc() }\n",
        );
        let err = load(&entry).expect_err("an export of `c` never publishes `a::g`");
        assert_eq!(err.refusal_code(), Some("private-import"), "{err}");
    }
}
