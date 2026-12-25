#![forbid(unsafe_code)]
//! Resolution of named `const` items inside const `Nat` type positions.
//!
//! The pass runs between desugaring and type checking. A name in a const `Nat` position denotes, in
//! this order, a generic parameter in scope or a top-level linear `Int` constant. A constant is
//! checked for visibility, recorded in the `type_refs` of the enclosing declaration, and replaced
//! by its literal value, so every later stage sees closed or parametric indices only.

use super::ast::DeclNamespace as Ns;
use super::ast::{
    ConstNatExpr, DeclKey, GenericParam, GrammarItem, GrammarItemDecl, HookDecl, LawBody, LawDecl,
    MachineDecl, MachineItem, Param, Program, TapeDecl, TestDecl, TokenGroupEntry, TopItem,
    TypeExpr,
};
use super::const_eval::{ConstTable, const_nat};
use super::core_ir::{CoreProgramData, FnOrigin};
use super::desugar::{Applied, Edits, edit_expr, edit_hook_binds, edit_rule_exprs, edit_variants};
use super::resolve::{ConstNatOutOfRange, decl_key, item_span, module_imports, private};
use super::span::{LangError, Span};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};

type Refs = BTreeSet<String>;

/// Generic parameters by name, and whether each one is a const `Nat`.
type ParamKinds = BTreeMap<String, bool>;

/// Constants that the type indices of a program name.
#[derive(Debug, Default)]
pub(crate) struct TypeRefs {
    decls: BTreeMap<DeclKey, Refs>,
    tests: Refs,
}

impl TypeRefs {
    /// Stores the references on the Core declarations that carry `type_refs`, and the remaining ones
    /// in [`CoreProgramData::other_type_refs`].
    pub(crate) fn attach(mut self, core: &mut CoreProgramData) {
        if self.decls.is_empty() && self.tests.is_empty() {
            return;
        }
        for f in &mut core.fns {
            if let FnOrigin::Mapping { mapping, .. } = &f.origin
                && let Some(refs) = self.decls.get(&(Ns::Mapping, mapping.clone()))
            {
                f.type_refs.clone_from(refs);
            }
        }
        let mut take = |ns: Ns, name: &str| -> Refs {
            self.decls.remove(&(ns, name.to_owned())).unwrap_or_default()
        };
        for d in &mut core.structs {
            d.type_refs = take(Ns::Type, &d.name);
        }
        for d in &mut core.enums {
            d.type_refs = take(Ns::Type, &d.name);
        }
        for d in &mut core.consts {
            d.type_refs = take(Ns::Constant, &d.name);
        }
        for d in &mut core.fns {
            d.type_refs.append(&mut take(Ns::Value, &d.name));
        }
        for d in &mut core.machines {
            d.type_refs = take(Ns::Machine, &d.name);
        }
        for d in &mut core.refinements {
            d.type_refs = take(Ns::Refinement, &d.name);
        }
        for d in &mut core.queries {
            d.type_refs = take(Ns::Query, &d.name);
        }
        for d in &mut core.laws {
            d.type_refs = take(Ns::Law, &d.name);
        }
        for (ns, ifaces) in [(Ns::Effect, &mut core.hooks), (Ns::Abi, &mut core.abis)] {
            for d in ifaces {
                d.type_refs = take(ns, &d.name);
                for l in &mut d.laws {
                    l.type_refs = take(ns, &member(&d.name, &l.name));
                }
            }
        }
        for g in &mut core.law_groups {
            for l in &mut g.laws {
                l.type_refs = take(Ns::LawGroup, &member(&g.name, &l.name));
            }
        }
        core.other_type_refs = self.tests;
        core.other_type_refs.extend(self.decls.into_values().flatten());
    }
}

/// Key of the law `law` declared inside `owner`; `::` never occurs in a declaration name.
fn member(owner: &str, law: &str) -> String {
    format!("{owner}::{law}")
}

/// Replaces every named constant in a const `Nat` position of a desugared program by its value.
///
/// # Errors
/// Returns `cyclic-const` for cyclic constants, `private-import` for a constant that the module does
/// not import, `private-in-public` or `transparent-private-ref` for a private constant that a public
/// declaration shows, `const-nat-out-of-range` for a constant or an index outside `0..=i64::MAX`,
/// and `type-mismatch` for a constant that is not a linear `Int`.
pub(crate) fn resolve_const_indices(program: &mut Program) -> Result<TypeRefs, LangError> {
    let mut table = ConstTable::new(program)?;
    let index = ConstIndex::new(program, &table);
    let owners: Vec<String> = (0..program.items.len())
        .map(|i| module_of(program, i).to_owned())
        .collect();
    let mut groups: BTreeMap<String, Refs> = BTreeMap::new();
    for (item, module) in program.items.iter_mut().zip(&owners) {
        let Some(key) = decl_key(item) else { continue };
        // A `tapes` group shows its types through the machines that spread it.
        let is_pub = key.0 != Ns::Tapes && index.public.contains(&key);
        let site = Site::new(&index, module, &key.1, item_span(item), is_pub);
        let mut laws = BTreeMap::new();
        site.item(item, &groups, &mut laws);
        let refs = site.finish()?;
        if key.0 == Ns::Tapes {
            groups.insert(key.1.clone(), refs.clone());
        }
        let owned = laws.into_iter().map(|(l, refs)| ((key.0, member(&key.1, &l)), refs));
        for (key, mut refs) in owned.chain([(key.clone(), refs)]) {
            if !refs.is_empty() {
                table.type_refs.entry(key).or_default().append(&mut refs);
            }
        }
    }
    let root = program.modules.last().map_or("main", |m| m.id.as_str()).to_owned();
    let mut tests = Refs::new();
    for t in &mut program.tests {
        let name = t.name.clone();
        let site = Site::new(&index, &root, &name, t.span, false);
        site.test(t);
        tests.append(&mut site.finish()?);
    }
    Ok(TypeRefs {
        decls: table.type_refs,
        tests,
    })
}

fn module_of(program: &Program, item: usize) -> &str {
    program
        .modules
        .iter()
        .find(|m| m.items.contains(&item))
        .map_or("main", |m| m.id.as_str())
}

/// How a constant behaves in a const `Nat` position.
#[derive(Clone, Copy)]
enum Atom {
    Nat(u64),
    OutOfRange,
    NonLinear,
}

struct ConstDecl {
    atom: Atom,
    module: String,
}

/// Program-wide facts that the resolution of one type needs.
struct ConstIndex {
    decls: BTreeMap<String, ConstDecl>,
    public: BTreeSet<DeclKey>,
    imports: BTreeMap<String, BTreeSet<DeclKey>>,
    types: BTreeMap<String, Vec<bool>>,
    callables: BTreeMap<String, Vec<bool>>,
    machine_params: BTreeMap<String, ParamKinds>,
}

/// For each of `params`, whether it is a const `Nat`.
pub(super) fn nat_positions(params: &[GenericParam]) -> Vec<bool> {
    params.iter().map(|p| matches!(p, GenericParam::ConstNat { .. })).collect()
}

fn kinds(params: &[GenericParam]) -> impl Iterator<Item = (String, bool)> + '_ {
    params
        .iter()
        .map(|p| (p.name().to_owned(), matches!(p, GenericParam::ConstNat { .. })))
}

impl ConstIndex {
    fn new(program: &Program, table: &ConstTable) -> Self {
        let mut out = Self {
            decls: BTreeMap::new(),
            public: program.pub_decls.clone(),
            imports: module_imports(program),
            types: BTreeMap::new(),
            callables: BTreeMap::new(),
            machine_params: BTreeMap::new(),
        };
        for (i, item) in program.items.iter().enumerate() {
            let (name, params) = match item {
                TopItem::Const { name, .. } => {
                    let atom = match table.values.get(name) {
                        Some(Some(v)) => const_nat(v).map_or(Atom::OutOfRange, Atom::Nat),
                        Some(None) | None => Atom::NonLinear,
                    };
                    let module = module_of(program, i).to_owned();
                    out.decls.insert(name.clone(), ConstDecl { atom, module });
                    continue;
                }
                TopItem::Struct(d) => (&d.name, &d.generic_params),
                TopItem::Enum(d) => (&d.name, &d.generic_params),
                TopItem::Abi(d) | TopItem::Effect(d) => (&d.name, &d.generic_params),
                TopItem::Machine(d) => {
                    out.machine_params.insert(d.name.clone(), kinds(&d.generic_params).collect());
                    (&d.name, &d.generic_params)
                }
                TopItem::Fn(d) => {
                    out.callables.insert(d.name.clone(), nat_positions(&d.generic_params));
                    continue;
                }
                _ => continue,
            };
            out.types.insert(name.clone(), nat_positions(params));
        }
        out
    }

    fn in_scope(&self, module: &str, name: &str, owner: &str) -> bool {
        owner == module
            || self
                .imports
                .get(module)
                .is_some_and(|scope| scope.contains(&(Ns::Constant, name.to_owned())))
    }
}

/// Which readers see the type under resolution.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shown {
    /// The declaring module only.
    Private,
    /// Every importer, through a `pub` signature.
    Signature,
    /// Every importer, through the body of a `pub transparent fn`.
    TransparentBody,
}

/// Resolution state of one top-level declaration.
struct Site<'i> {
    index: &'i ConstIndex,
    module: &'i str,
    name: &'i str,
    span: Span,
    is_pub: bool,
    shown: Cell<Shown>,
    params: RefCell<ParamKinds>,
    refs: RefCell<Refs>,
    error: RefCell<Option<LangError>>,
}

impl<'i> Site<'i> {
    fn new(
        index: &'i ConstIndex,
        module: &'i str,
        name: &'i str,
        span: Span,
        is_pub: bool,
    ) -> Self {
        Self {
            index,
            module,
            name,
            span,
            is_pub,
            shown: Cell::new(Shown::Private),
            params: RefCell::default(),
            refs: RefCell::default(),
            error: RefCell::default(),
        }
    }

    fn finish(self) -> Result<Refs, LangError> {
        self.error.into_inner().map_or_else(|| Ok(self.refs.into_inner()), Err)
    }

    fn refuse(&self, e: LangError) {
        self.error.borrow_mut().get_or_insert(e);
    }

    /// Refuses a constant that the readers of this position cannot name.
    fn check_visible(&self, name: &str) -> Result<(), LangError> {
        if self.index.public.contains(&(Ns::Constant, name.to_owned())) {
            return Ok(());
        }
        match self.shown.get() {
            Shown::Private => Ok(()),
            Shown::Signature => Err(LangError::refusal(
                "private-in-public",
                self.span,
                format!("the interface of `pub` declaration `{}` names private `{name}`", self.name),
            )),
            Shown::TransparentBody => Err(LangError::refusal(
                "transparent-private-ref",
                self.span,
                format!("the body of `pub transparent fn {}` names private `{name}`", self.name),
            )),
        }
    }

    /// The constant `name`, which the readers of this position can name; `None` when `name` is a
    /// parameter or no constant.
    fn visible(&self, name: &str) -> Result<Option<Atom>, LangError> {
        if self.params.borrow().contains_key(name) {
            return Ok(None);
        }
        let Some(c) = self.index.decls.get(name) else {
            return Ok(None);
        };
        if !self.index.in_scope(self.module, name, &c.module) {
            return Err(private(name, &c.module, self.span));
        }
        self.check_visible(name)?;
        Ok(Some(c.atom))
    }

    /// Value of the constant `name`.
    fn value(&self, name: &str, atom: Atom) -> Result<ConstNatExpr, LangError> {
        let out_of_range = || ConstNatOutOfRange::value(&format!("`{name}`")).at(self.span);
        match atom {
            Atom::Nat(n) => {
                let value = ConstNatExpr::lit(n).ok_or_else(out_of_range)?;
                self.refs.borrow_mut().insert(name.to_owned());
                Ok(value)
            }
            Atom::OutOfRange => Err(out_of_range()),
            Atom::NonLinear => Err(LangError::refusal(
                "type-mismatch",
                self.span,
                format!(
                    "`const {name}` cannot index a type: its type must be `Int` and its initializer may only use integer literals, `+`, `-`, `*` and other such constants"
                ),
            )),
        }
    }

    fn constant(&self, name: &str) -> Result<Option<ConstNatExpr>, LangError> {
        self.visible(name)?.map(|atom| self.value(name, atom)).transpose()
    }

    /// The value of `e`; `None` when `e` already holds it.
    ///
    /// Every constant is checked for visibility before the value of any constant is.
    fn linear(&self, e: &ConstNatExpr) -> Result<Option<ConstNatExpr>, LangError> {
        let form = e.widen();
        let mut atoms = Vec::new();
        for name in form.names() {
            atoms.extend(self.visible(name)?.map(|atom| (name, atom)));
        }
        if atoms.is_empty() && e.written().is_none() {
            return Ok(None);
        }
        let mut values = BTreeMap::new();
        for (name, atom) in atoms {
            values.insert(name, self.value(name, atom)?.widen());
        }
        let value = form
            .subst(|name| values.get(name).cloned())
            .narrow()
            .ok_or_else(|| ConstNatOutOfRange::value(&format!("`{e}`")).at(self.span))?;
        for name in form.cancelled().filter(|n| !values.contains_key(n)) {
            if self.params.borrow().get(name) != Some(&true) {
                return Err(LangError::refusal(
                    "type-mismatch",
                    self.span,
                    format!("unknown const parameter `{name}`"),
                ));
            }
        }
        Ok(Some(value))
    }

    fn ty(&self, t: &mut TypeExpr, is_nat: bool) {
        match t {
            TypeExpr::Named(name, args) if args.is_empty() => {
                if is_nat {
                    match self.constant(name) {
                        Ok(Some(value)) => *t = TypeExpr::ConstNat(value),
                        Ok(None) => {}
                        Err(e) => self.refuse(e),
                    }
                }
            }
            TypeExpr::Named(name, args) => self.args(Applied::Type(name), args),
            TypeExpr::ConstNat(e) => match self.linear(e) {
                Ok(Some(value)) => *e = value,
                Ok(None) => {}
                Err(e) => self.refuse(e),
            },
            TypeExpr::Option(x)
            | TypeExpr::List(x)
            | TypeExpr::Set(x)
            | TypeExpr::Pool(x)
            | TypeExpr::Trace(x)
            | TypeExpr::MachineStates(x, _) => self.ty(x, false),
            TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
                self.ty(a, false);
                self.ty(b, false);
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

    fn args(&self, applied: Applied<'_>, args: &mut [TypeExpr]) {
        let positions = match applied {
            Applied::Type(n) => self.index.types.get(n),
            Applied::Callable(n) => self.index.callables.get(n),
        };
        for (i, a) in args.iter_mut().enumerate() {
            let is_nat = positions.and_then(|p| p.get(i)).copied().unwrap_or(false);
            self.ty(a, is_nat);
        }
    }

    /// Resolves types that the interface of the declaration shows.
    fn signature<'t>(&self, types: impl IntoIterator<Item = &'t mut TypeExpr>) {
        let shown = if self.is_pub { Shown::Signature } else { Shown::Private };
        let outer = self.shown.replace(shown);
        types.into_iter().for_each(|t| self.ty(t, false));
        self.shown.set(outer);
    }

    fn param_types(&self, params: &mut [Param]) {
        self.signature(params.iter_mut().map(|p| &mut p.ty));
    }

    fn generics(&self, params: &mut [GenericParam]) {
        self.params.borrow_mut().extend(kinds(params));
        for p in params {
            match p {
                GenericParam::Type { abi_bound, .. } => self.signature(abi_bound),
                GenericParam::RefBound { impl_ty, spec_ty, .. } => {
                    self.signature([impl_ty, spec_ty]);
                }
                GenericParam::ConstNat { .. } => {}
            }
        }
    }

    fn with_edits(&self, f: impl FnOnce(&Edits<'_>)) {
        let ty = |t: &mut TypeExpr| self.ty(t, false);
        let args = |applied: Applied<'_>, ts: &mut [TypeExpr]| self.args(applied, ts);
        f(&Edits {
            ty: &ty,
            args: Some(&args),
            variable: &|_| {},
        });
    }

    fn exprs<'e>(&self, es: impl IntoIterator<Item = &'e mut super::ast::Expr>) {
        self.with_edits(|edits| es.into_iter().for_each(|e| edit_expr(e, edits)));
    }

    fn test(&self, t: &mut TestDecl) {
        self.with_edits(|edits| edit_hook_binds(&mut t.hook_binds, edits));
        self.exprs([&mut t.body]);
    }

    /// Resolves a law and returns the constants that it names.
    fn law(&self, l: &mut LawDecl) -> Refs {
        let outer = self.refs.take();
        let params = self.params.borrow().clone();
        match &mut l.body {
            LawBody::Expr(e) => self.exprs([e]),
            LawBody::ForallVal { params, body } => {
                for p in params {
                    self.ty(&mut p.ty, false);
                }
                self.exprs([body]);
            }
            LawBody::Steps { machine, explicit_type_args, body, .. }
            | LawBody::Runs { machine, explicit_type_args, body, .. } => {
                self.args(Applied::Type(machine), explicit_type_args);
                if let Some(own) = self.index.machine_params.get(machine) {
                    self.params.borrow_mut().extend(own.clone());
                }
                self.exprs([body]);
            }
        }
        self.params.replace(params);
        self.refs.replace(outer)
    }

    fn laws(&self, laws: &mut [LawDecl], out: &mut BTreeMap<String, Refs>) {
        for l in laws {
            let mut refs = self.law(l);
            out.entry(l.name.clone()).or_default().append(&mut refs);
        }
    }

    fn iface(&self, h: &mut HookDecl, laws: &mut BTreeMap<String, Refs>) {
        self.generics(&mut h.generic_params);
        for f in &mut h.fns {
            self.param_types(&mut f.params);
            self.signature([&mut f.ret_ty]);
        }
        for r in &mut h.rules {
            self.param_types(&mut r.params);
            self.signature(&mut r.ret_ty);
        }
        self.laws(&mut h.laws, laws);
    }

    fn tapes(&self, tapes: &mut [TapeDecl], groups: &BTreeMap<String, Refs>) {
        for t in tapes {
            match t {
                TapeDecl::Field { ty, .. } => self.signature([ty]),
                TapeDecl::Spread { group, .. } => {
                    for name in groups.get(group.as_str()).into_iter().flatten() {
                        self.shown.set(if self.is_pub { Shown::Signature } else { Shown::Private });
                        if let Err(e) = self.check_visible(name) {
                            self.refuse(e);
                        }
                        self.shown.set(Shown::Private);
                        self.refs.borrow_mut().insert(name.clone());
                    }
                }
            }
        }
    }

    fn machine(&self, m: &mut MachineDecl, groups: &BTreeMap<String, Refs>) {
        self.generics(&mut m.generic_params);
        self.signature(m.ifaces.iter_mut().chain(&mut m.emits));
        for item in &mut m.items {
            match item {
                MachineItem::Tapes(ts, _) => self.tapes(ts, groups),
                MachineItem::States(vs, _) => edit_variants(vs, &|t| self.signature([t])),
                MachineItem::Rule(r) => {
                    self.signature(
                        r.input.iter_mut().chain(&mut r.extra_inputs).map(|(_, t)| t),
                    );
                    self.signature(&mut r.ret_ty);
                    self.with_edits(|edits| edit_rule_exprs(r, edits));
                }
            }
        }
    }

    fn grammar(&self, items: &mut [GrammarItemDecl]) {
        for item in items {
            match item {
                GrammarItemDecl::InlineToken(t) => self.signature(&mut t.ty),
                GrammarItemDecl::NonTermBlock { params, items, .. } => {
                    for p in params {
                        self.ty(&mut p.ty, false);
                    }
                    self.grammar(items);
                }
                GrammarItemDecl::Rule { items, guard, .. } => {
                    for i in items {
                        match i {
                            GrammarItem::ByteRead { len_expr, .. } => {
                                self.exprs(len_expr.as_deref_mut());
                            }
                            GrammarItem::TypedNonTerm { args, .. } => self.exprs(args),
                            GrammarItem::Lit(_)
                            | GrammarItem::TokCap { .. }
                            | GrammarItem::TokVariant { .. }
                            | GrammarItem::NonTerm(_) => {}
                        }
                    }
                    self.exprs(guard.as_deref_mut());
                }
                GrammarItemDecl::Precedence { .. } | GrammarItemDecl::Format { .. } => {}
            }
        }
    }

    fn item(
        &self,
        item: &mut TopItem,
        groups: &BTreeMap<String, Refs>,
        laws: &mut BTreeMap<String, Refs>,
    ) {
        match item {
            TopItem::Import { .. } | TopItem::UseLawGroup(_) => {}
            TopItem::Const { ty, value, .. } => {
                self.signature([ty]);
                self.exprs([value]);
            }
            TopItem::Struct(s) => {
                self.generics(&mut s.generic_params);
                self.signature(s.fields.iter_mut().map(|f| &mut f.ty));
            }
            TopItem::Enum(e) => {
                self.generics(&mut e.generic_params);
                edit_variants(&mut e.variants, &|t| self.signature([t]));
            }
            TopItem::Fn(f) => {
                self.generics(&mut f.generic_params);
                self.param_types(&mut f.params);
                self.signature([&mut f.ret_ty]);
                if self.is_pub && f.is_transparent {
                    self.shown.set(Shown::TransparentBody);
                }
                self.exprs(f.requires.iter_mut().chain(&mut f.decreases).chain([&mut f.body]));
            }
            TopItem::TapesGroup { decls, .. } => self.tapes(decls, groups),
            TopItem::TokensGroup { entries, .. } => {
                for e in entries {
                    if let TokenGroupEntry::Token(t) = e {
                        t.ty.iter_mut().for_each(|t| self.ty(t, false));
                    }
                }
            }
            TopItem::Effect(h) | TopItem::Abi(h) => self.iface(h, laws),
            TopItem::Law(l) => {
                let refs = self.law(l);
                self.refs.borrow_mut().extend(refs);
            }
            TopItem::LawGroup(g) => self.laws(&mut g.laws, laws),
            TopItem::Relation(r) => self.param_types(&mut r.params),
            TopItem::Refinement(r) => {
                self.generics(&mut r.generic_params);
                self.signature([&mut r.impl_ty, &mut r.spec_ty]);
                self.exprs(&mut r.map_expr);
            }
            TopItem::Mapping(m) => self.signature([&mut m.src_ty, &mut m.dst_ty]),
            TopItem::Grammar(g) => self.grammar(&mut g.items),
            TopItem::Machine(m) => self.machine(m, groups),
            TopItem::Query(q) => {
                self.param_types(&mut q.params);
                self.signature([&mut q.ret_ty]);
                self.exprs([&mut q.body]);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::lang::LangError;
    use crate::lang::ast::{ConstNatExpr, DeclKey, DeclNamespace as Ns, TypeExpr};
    use crate::lang::core_ir::{CoreProgram, CoreTy, Expr};
    use crate::lang::resolve::fixtures::TempWorkspace;
    use crate::lang::slice::SliceProfile;
    use kayo_cas_core::v2::EdgeSet;
    use std::collections::{BTreeMap, BTreeSet};
    use std::path::Path;

    const WORD: &str = "pub struct Word<const N: Nat> { v: Int }\n";
    const CELL: &str = "machine Cell<const N: Nat> { tapes { n: Int } rule bump() { n: v => v + N } }\n";

    fn elaborate(src: &str) -> Result<CoreProgram, LangError> {
        crate::lang::elaborate_spec(src)
    }

    #[track_caller]
    fn accept(src: &str) -> CoreProgram {
        elaborate(src).unwrap_or_else(|e| panic!("{e}\n{src}"))
    }

    fn code(result: Result<CoreProgram, LangError>) -> String {
        match result {
            Ok(_) => "accepted".to_owned(),
            Err(e) => e.refusal_code().map_or_else(|| format!("no code: {e}"), str::to_owned),
        }
    }

    #[track_caller]
    fn refused(cases: &[(&str, &str)]) {
        for (src, want) in cases {
            assert_eq!(code(elaborate(&format!("{WORD}{src}"))), *want, "{src}");
        }
    }

    fn load(entry: &Path) -> Result<CoreProgram, LangError> {
        crate::lang::load_and_elaborate_with_overrides(entry, &BTreeMap::new()).map(|(_, c)| c)
    }

    fn word(n: u64) -> TypeExpr {
        TypeExpr::Named(
            "Word".to_owned(),
            vec![TypeExpr::ConstNat(ConstNatExpr::lit(n).expect("literal"))],
        )
    }

    fn refs(names: &[&str]) -> BTreeSet<String> {
        names.iter().map(|n| (*n).to_owned()).collect()
    }

    fn func<'c>(core: &'c CoreProgram, name: &str) -> &'c crate::lang::core_ir::FnDecl {
        core.fns.iter().find(|f| f.name == name).expect("fn")
    }

    fn nat_value(core: &CoreProgram, name: &str) -> Option<u64> {
        core.consts.iter().find(|c| c.name == name).expect("const").nat_value
    }

    fn key(ns: Ns, name: &str) -> DeclKey {
        (ns, name.to_owned())
    }

    #[test]
    fn named_consts_index_types_and_calls() {
        let core = accept(&format!(
            "{WORD}{CELL}const W: Int = 2 * 4;
             fn a(w: Word<W>) -> Word<8> {{ w }}
             fn b(w: Word<2 * W - 1>) -> Word<15> {{ w }}
             fn c<const N: Nat>(w: Word<W + N>) -> Word<N + 8> {{ w }}
             fn width<const N: Nat>() -> Int {{ N }}
             fn d() -> Int {{ width::<W>() + width::<W + 1>() }}
             fn e() -> Int {{ let w: Word<W> = new Word::<W> {{ v: 1 }}; w.v }}
             test t {{ let m = Cell::<W>::init({{ n: 1 }}); d() }}\n"
        ));
        assert_eq!(func(&core, "a").params[0].ty, word(8));
        assert_eq!(func(&core, "b").params[0].ty, word(15));
        for f in ["a", "b", "c", "d", "e"] {
            assert_eq!(func(&core, f).type_refs, refs(&["W"]), "{f}");
        }
        assert!(func(&core, "width").type_refs.is_empty());
        assert_eq!(core.other_type_refs, refs(&["W"]));
    }

    #[test]
    fn every_kind_of_declaration_keeps_its_type_refs() {
        let core = accept(&format!(
            "{WORD}const W: Int = 8;
             struct S {{ w: Word<W> }}
             enum E {{ A(Word<W>), B {{ w: Word<W> }} }}
             effect H {{ fn op(w: Word<W>) -> Int; }}
             abi A<const N: Nat> {{ rule go(w: Word<W>); }}
             machine M : A<W> {{ tapes {{ w: Word<W> }} rule go(x: Word<W>) {{ w: y => y }} }}
             machine Sp : A<W> {{ tapes {{ w: Word<W> }} rule go(x: Word<W>) {{ w: y => y }} }}
             refinement R : M => Sp {{ }}
             relation r(w: Word<W>);
             law l: forall w: Word<W>. w == w;
             law_group g@\"1.0.0\" {{ law gl: forall w: Word<W>. w == w; }}
             query q(w: Word<W>) -> Int {{ w.v }}
             tapes T {{ t: Word<W> }}
             machine Spread {{ tapes {{ ..T }} rule go() {{ t: x => x }} }}\n"
        ));
        let want = refs(&["W"]);
        assert_eq!(core.structs.iter().find(|s| s.name == "S").expect("S").type_refs, want);
        assert_eq!(core.enums.iter().find(|s| s.name == "E").expect("E").type_refs, want);
        assert_eq!(core.hooks[0].type_refs, want);
        assert_eq!(core.abis[0].type_refs, want);
        for m in &core.machines {
            assert_eq!(m.type_refs, want, "{}", m.name);
        }
        assert_eq!(core.laws[0].type_refs, want);
        assert_eq!(core.law_groups[0].laws[0].type_refs, want);
        assert_eq!(core.queries[0].type_refs, want);
        assert!(core.other_type_refs.contains("W"));
        let table = core.digest_table();
        for (ns, name) in [
            (Ns::Type, "S"),
            (Ns::Type, "E"),
            (Ns::Effect, "H"),
            (Ns::Abi, "A"),
            (Ns::Machine, "M"),
            (Ns::Machine, "Spread"),
            (Ns::Law, "l"),
            (Ns::LawGroup, "g"),
        ] {
            let edge = table.edge(&key(ns, name), &key(Ns::Constant, "W"));
            assert_eq!(edge, EdgeSet::IFACE, "{name}");
        }
    }

    #[test]
    fn refinement_sides_resolve_consts() {
        let src = format!(
            "{WORD}const W: Int = 8;
             machine M<const N: Nat> {{ tapes {{ n: Int }} rule go() {{ n: y => y }} }}
             machine Sp<const N: Nat> {{ tapes {{ n: Int }} rule go() {{ n: y => y }} }}
             refinement R : M<W> => Sp<W> {{ }}\n"
        );
        let core = accept(&src);
        assert_eq!(core.refinements[0].type_refs, refs(&["W"]));
        assert_eq!(core.refinements[0].impl_ty, accept(&src.replace("<W>", "<8>")).refinements[0].impl_ty);
    }

    #[test]
    fn const_chains_evaluate_in_any_order() {
        let core = accept(&format!(
            "{WORD}const A: Int = B + 1;\nconst B: Int = 3;\nconst NEG: Int = -1;\n\
             const FIVE: Int = NEG + 6;\nconst MAX: Int = 9223372036854775807;\n\
             const OVER: Int = MAX + 1;\nconst BYTE: U8 = 3;\n\
             fn f(a: Word<A>, b: Word<FIVE>, c: Word<A - B>) -> Int {{ NEG }}\n\
             fn g(a: Word<MAX>) -> Int {{ OVER }}\n"
        ));
        let types: Vec<_> = func(&core, "f").params.iter().map(|p| p.ty.clone()).collect();
        assert_eq!(types, [word(4), word(5), word(1)]);
        for (name, want) in [
            ("A", Some(4)),
            ("B", Some(3)),
            ("NEG", None),
            ("FIVE", Some(5)),
            ("MAX", Some(i64::MAX.unsigned_abs())),
            ("OVER", None),
            ("BYTE", None),
        ] {
            assert_eq!(nat_value(&core, name), want, "{name}");
        }
    }

    #[test]
    fn generic_parameters_shadow_consts() {
        let core = accept(&format!(
            "{WORD}const W: Int = 99;
             fn f<const W: Nat>(w: Word<W>) -> Word<W + 0> {{ w }}
             fn g<W>(x: W) -> W {{ x }}
             struct P<const W: Nat> {{ w: Word<W> }}
             machine M<const W: Nat> {{ tapes {{ w: Word<W> }} rule go() {{ w: x => x }} }}\n"
        ));
        let open = TypeExpr::Named(
            "Word".to_owned(),
            vec![TypeExpr::ConstNat(ConstNatExpr::var("W".to_owned()))],
        );
        assert_eq!(func(&core, "f").params[0].ty, open);
        assert!(core.type_index_consts().is_empty());
        refused(&[
            ("const T: Int = 8;\nfn f<T>(x: T, w: Word<T>) -> Int { 1 }", "type-mismatch"),
        ]);
    }

    #[test]
    fn unusable_consts_are_refused_in_types() {
        refused(&[
            ("const A: Int = B;\nconst B: Int = A;\n", "cyclic-const"),
            ("const A: Int = B + 1;\nconst B: Int = A;\nfn f(w: Word<A>) -> Int { 1 }", "cyclic-const"),
            ("const A: Int = A;\nfn f(w: Word<A>) -> Int { 1 }", "cyclic-const"),
            ("const N: Int = -1;\nfn f(w: Word<N>) -> Int { 1 }", "const-nat-out-of-range"),
            ("const N: Int = -1;\nfn f(w: Word<N + 5>) -> Int { 1 }", "const-nat-out-of-range"),
            ("const OFF: Int = 1;\nfn f(w: Word<OFF - 2>) -> Int { 1 }", "const-nat-out-of-range"),
            ("const OFF: Int = 1;\nfn f(w: Word<OFF - 2 + 5>) -> Int { 1 }", "const-nat-out-of-range"),
            ("const X: Int = 9223372036854775808;\nfn f(w: Word<X>) -> Int { 1 }", "const-nat-out-of-range"),
            ("const X: Int = 9223372036854775807;\nfn f(w: Word<X + 1>) -> Int { 1 }", "const-nat-out-of-range"),
            (
                "const X: Int = 170141183460469231731687303715884105727;\nconst Y: Int = X * X;\n\
                 fn f(w: Word<Y>) -> Int { 1 }",
                "const-nat-out-of-range",
            ),
            ("const X: Str = \"a\";\nfn f(w: Word<X>) -> Int { 1 }", "type-mismatch"),
            ("const X: Bool = true;\nfn f(w: Word<X>) -> Int { 1 }", "type-mismatch"),
            ("const X: U8 = 8;\nfn f(w: Word<X + 1>) -> Int { 1 }", "type-mismatch"),
            (
                "fn eight() -> Int { 8 }\nconst X: Int = eight();\nfn f(w: Word<X>) -> Int { 1 }",
                "type-mismatch",
            ),
            ("const X: Int = 16 / 2;\nfn f(w: Word<X>) -> Int { 1 }", "type-mismatch"),
            ("const X: Int = if true { 8 } else { 9 };\nfn f(w: Word<X>) -> Int { 1 }", "type-mismatch"),
            ("fn f(w: Word<MISSING>) -> Int { 1 }", "type-mismatch"),
            ("fn f(w: Word<MISSING + 1>) -> Int { 1 }", "type-mismatch"),
        ]);
    }

    #[test]
    fn public_interfaces_never_name_private_consts() {
        let private = "private-in-public";
        refused(&[
            ("const W: Int = 8;\npub fn f(w: Word<W>) -> Int { 1 }", private),
            ("const W: Int = 8;\npub fn f() -> Word<W + 1> { new Word { v: 1 } }", private),
            ("const W: Int = 8;\npub struct S { w: Word<W> }", private),
            ("const W: Int = 8;\npub enum E { A(Word<W>) }", private),
            ("const W: Int = 8;\npub abi A { rule go(w: Word<W>); }", private),
            ("const W: Int = 8;\npub machine M { tapes { w: Word<W> } rule go() { w: x => x } }", private),
            (
                "const W: Int = 8;\ntapes T { w: Word<W> }\n\
                 pub machine M { tapes { ..T } rule go() { w: x => x } }",
                private,
            ),
            (
                "const W: Int = 8;\nmachine M<const N: Nat> { tapes { n: Int } rule go() { n: x => x } }\n\
                 pub refinement R : M<W> => M<W> { }",
                private,
            ),
            ("const W: Int = -1;\npub fn f(w: Word<W>) -> Int { 1 }", private),
            (
                "const W: Int = 8;\npub fn n<const N: Nat>() -> Int { N }\n\
                 pub transparent fn f() -> Int { n::<W>() }",
                "transparent-private-ref",
            ),
            ("pub const W: Int = 8;\npub fn f(w: Word<W>) -> Int { 1 }", "accepted"),
            ("const W: Int = 8;\nfn f(w: Word<W>) -> Int { 1 }", "accepted"),
            (
                "const W: Int = 8;\nfn n<const N: Nat>() -> Int { N }\n\
                 pub fn f() -> Int { n::<W>() }\ntest t { n::<W>() }",
                "accepted",
            ),
        ]);
    }

    #[test]
    fn consts_resolve_across_modules() {
        let ws = TempWorkspace::new("const-index");
        let base = format!("{WORD}pub const W: Int = 2 * HALF;\nconst HALF: Int = 4;\n");
        ws.write("base.kayo", &base);
        ws.write("mid.kayo", "pub import base::{W, Word};\n");
        let user = "import mid::{W, Word};\npub fn f(w: Word<W>) -> Word<W + 1> { new Word { v: w.v } }\n";
        let entry = ws.write("main.kayo", user);
        let core = load(&entry).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(func(&core, "f").params[0].ty, word(8));
        assert_eq!(func(&core, "f").type_refs, refs(&["W"]));

        // A second `W` renames the imported one, and each module keeps its own.
        ws.write("other.kayo", "import base::{Word};\nconst W: Int = 3;\npub fn g(w: Word<3>) -> Int { h(w) }\nfn h(w: Word<W>) -> Int { w.v }\n");
        let entry = ws.write("main.kayo", &format!("import other::{{g}};\n{user}"));
        let core = load(&entry).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(func(&core, "h").params[0].ty, word(3));
        assert_eq!(func(&core, "f").params[0].ty, word(8));
        let (f, h) = (&func(&core, "f").type_refs, &func(&core, "h").type_refs);
        assert!(f.len() == 1 && h.len() == 1 && f != h, "{f:?} {h:?}");
        let consts: BTreeSet<&str> = core.consts.iter().map(|c| c.name.as_str()).collect();
        assert!(f.iter().chain(h).all(|n| consts.contains(n.as_str())), "{consts:?}");

        // A constant of another module that is not imported is not in scope.
        let entry = ws.write(
            "main.kayo",
            "import base::{Word};\nfn f(w: Word<W>) -> Int { w.v }\n",
        );
        assert_eq!(code(load(&entry)), "private-import");

        ws.write(
            "leak.kayo",
            "import base::{Word};\nconst K: Int = 3;\npub fn g(w: Word<K>) -> Int { w.v }\n",
        );
        ws.write("mid.kayo", "pub import leak::{g};\n");
        let entry = ws.write("main.kayo", "import mid::{g};\ntest t { 1 }\n");
        assert_eq!(code(load(&entry)), "private-in-public");
    }

    #[test]
    fn an_index_is_exact_and_only_its_value_is_bounded() {
        const N: &str = "fn n<const N: Nat>() -> Int { N }\n";
        let max = i64::MAX;
        let wide = i128::MAX;
        let consts = format!(
            "{N}const A: Int = {max};\nconst B: Int = {wide};\nconst C: Int = B * B + 1 - B * B;\nconst NEG: Int = -1;\n"
        );
        for (index, want) in [
            ("A + 1 - 1".to_owned(), "accepted"),
            (format!("{max} + 1 - 1"), "accepted"),
            (format!("{wide}0 - {wide}0 + C"), "accepted"),
            ("2 * A - 1 - A".to_owned(), "accepted"),
            ("A + 1".to_owned(), "const-nat-out-of-range"),
            (format!("{max} + 1"), "const-nat-out-of-range"),
            (format!("{wide}0"), "const-nat-out-of-range"),
            ("NEG - NEG".to_owned(), "const-nat-out-of-range"),
            ("Q - Q".to_owned(), "type-mismatch"),
        ] {
            let src = format!("{consts}test t {{ n::<{index}>() }}\n");
            assert_eq!(code(elaborate(&src)), want, "{index}");
        }
        let message = elaborate(&format!("{N}test t {{ n::<{max} + 1>() }}\n"))
            .expect_err("out of range")
            .to_string();
        assert!(message.contains("`9223372036854775808` is outside"), "{message}");
    }

    #[test]
    fn visibility_is_checked_before_every_value() {
        refused(&[(
            "pub const A: Int = -1;\nconst P: Int = 3;\npub fn f(w: Word<A + P>) -> Int { 1 }",
            "private-in-public",
        )]);
        let ws = TempWorkspace::new("const-index-tapes");
        ws.write("lib.kayo", &format!("{WORD}const P: Int = 3;\npub tapes G {{ w: Word<P> }}\n"));
        let entry = ws.write(
            "main.kayo",
            "import lib::{G, Word};\npub machine M { tapes { ..G } rule go() { w: y => y } }\n",
        );
        assert_eq!(code(load(&entry)), "private-in-public");
    }

    #[test]
    fn a_type_and_a_const_may_share_a_renamed_spelling() {
        let ws = TempWorkspace::new("const-index-ns");
        ws.write(
            "lib.kayo",
            &format!("{WORD}struct W {{ x: Int }}\nconst W: Int = 5;\npub fn g(w: Word<5>) -> Int {{ h(w) }}\nfn h(w: Word<W>) -> Int {{ w.v }}\n"),
        );
        let entry = ws.write(
            "main.kayo",
            "import lib::{g};\nstruct W { y: Int }\nconst W: Int = 6;\ntest t { W }\n",
        );
        let core = load(&entry).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(func(&core, "h").params[0].ty, word(5));
    }

    fn s5(value: &str) -> CoreProgram {
        accept(&format!(
            "{WORD}const W: Int = {value};\n\
             fn f(w: Word<W>) -> Word<W> {{ w }}\n\
             fn user(w: Word<8>) -> Int {{ 1 }}\n\
             fn g() -> Int {{ W }}\n\
             law l: forall w: Word<W>. f(w) == w;\n"
        ))
    }

    #[test]
    fn only_the_value_of_an_index_const_reaches_its_users() {
        let (product, eight) = (s5("2 * 4"), s5("8"));
        let sixteen = accept(&format!(
            "{WORD}const W: Int = 16;\nfn f(w: Word<W>) -> Word<W> {{ w }}\nfn g() -> Int {{ W }}\n\
             law l: forall w: Word<W>. f(w) == w;\n"
        ));
        let (of_product, of_eight) = (product.digest_table(), eight.digest_table());
        let of_sixteen = sixteen.digest_table();
        let w = key(Ns::Constant, "W");
        assert_eq!(nat_value(&product, "W"), Some(8));
        assert_eq!(of_product.defs[&w].interface, of_eight.defs[&w].interface);
        assert_ne!(of_product.defs[&w].semantic, of_eight.defs[&w].semantic);
        assert_ne!(of_eight.defs[&w].interface, of_sixteen.defs[&w].interface);
        for user in [key(Ns::Value, "f"), key(Ns::Law, "l")] {
            assert_eq!(of_product.defs[&user], of_eight.defs[&user], "{user:?}");
            assert_ne!(of_eight.defs[&user].transitive, of_sixteen.defs[&user].transitive, "{user:?}");
            assert_eq!(of_product.edge(&user, &w), EdgeSet::IFACE, "{user:?}");
        }
        let g = key(Ns::Value, "g");
        assert_eq!(of_product.edge(&g, &w), EdgeSet::SEM);
        assert_ne!(of_product.defs[&g].transitive, of_eight.defs[&g].transitive);
    }

    #[test]
    fn import_pins_follow_the_value_of_an_index_const() {
        let ws = TempWorkspace::new("const-index-pins");
        ws.write("dep/kayo.toml", "[package]\nname = \"dep\"\nversion = \"0.1.0\"\nentry = \"src/lib.kayo\"\n");
        ws.write(
            "app/kayo.toml",
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\nentry = \"main.kayo\"\n\n[dependencies]\ndep = { path = \"../dep\" }\n",
        );
        ws.write("dep/src/lib.kayo", "pub fn version() -> U64 { 1 }\n");
        let entry = ws.write(
            "app/main.kayo",
            "import dep::word::{W, Word};\npub fn f(w: Word<W>) -> Int { w.v }\n",
        );
        let pins = |value: &str| {
            ws.write("dep/src/word.kayo", &format!("{WORD}pub const W: Int = {value};\n"));
            let core = load(&entry).unwrap_or_else(|e| panic!("{e}"));
            core.digest_table().import_pins_for(&[key(Ns::Value, "f")], "dep")
        };
        let product = pins("2 * 4");
        assert!(product.iter().any(|p| p.decl_path == "word::W#const" && p.def_semantic.is_none()));
        assert_eq!(product, pins("8"));
        assert_ne!(product, pins("16"));
    }

    #[test]
    fn a_literal_index_differs_from_a_named_one_only_in_its_edges() {
        let core = s5("8");
        let table = core.digest_table();
        let w = key(Ns::Constant, "W");
        assert!(table.edge(&key(Ns::Value, "user"), &w).is_empty());
        assert_eq!(func(&core, "user").params[0].ty, func(&core, "f").params[0].ty);
        assert!(func(&core, "user").type_refs.is_empty());
    }

    #[test]
    fn reseal_recomputes_values_and_protects_index_consts() {
        let core = accept(&format!(
            "{WORD}const B: Int = 3;\nconst W: Int = B + 5;\nconst FREE: Int = 2;\nconst TWICE: Int = 2 * FREE;\n\
             fn f(w: Word<W>) -> Int {{ FREE }}\n"
        ));
        let set = |name: &'static str, n: i128| {
            move |d: &mut crate::lang::core_ir::CoreProgramData| {
                let c = d.consts.iter_mut().find(|c| c.name == name).expect("const");
                c.value = Expr::Int(n, CoreTy::Int(crate::lang::core_ir::IntWidth::Int));
                c.nat_value = Some(777);
            }
        };
        let full = core.try_reseal(set("FREE", 6)).expect("free const");
        let delta = core.reseal_delta(set("FREE", 6)).expect("free const");
        assert_eq!(full, delta);
        assert_eq!(full.digest_table(), delta.digest_table());
        assert_eq!((nat_value(&full, "FREE"), nat_value(&full, "TWICE")), (Some(6), Some(12)));
        assert_eq!(func(&full, "f").type_refs, refs(&["W"]));
        for (name, value) in [("W", 9), ("W", -1), ("B", 4)] {
            assert_eq!(code(core.try_reseal(set(name, value))), "invalid-core", "{name}");
            assert_eq!(code(core.reseal_delta(set(name, value))), "invalid-core", "{name}");
            assert_eq!(
                code(core.try_reseal_without_smt_plan(set(name, value))),
                "invalid-core",
                "{name}"
            );
        }
        core.try_reseal(set("W", 8)).expect("an equal value keeps every index");
    }

    #[test]
    fn slices_and_closed_programs_keep_type_refs() {
        let core = accept(&format!(
            "{WORD}const B: Int = 3;\nconst W: Int = B + 5;\nfn n<const N: Nat>(w: Word<N>) -> Int {{ N }}\n\
             fn f(w: Word<W>) -> Int {{ n::<W>(w) }}\nfn cold() -> Int {{ 1 }}\n"
        ));
        for profile in [
            SliceProfile::Eval,
            SliceProfile::Native,
            SliceProfile::Z3,
            SliceProfile::Lean,
            SliceProfile::TrustLedger,
        ] {
            let slice = core.try_slice(&[key(Ns::Value, "f")], profile).expect("slice");
            if profile != SliceProfile::TrustLedger {
                assert_eq!(func(&slice, "f").type_refs, refs(&["W"]), "{profile:?}");
                assert_eq!(nat_value(&slice, "W"), Some(8), "{profile:?}");
            }
        }
        let closed = core.executable().expect("closed");
        assert_eq!(func(closed, "f").type_refs, refs(&["W"]));
        assert_eq!(nat_value(closed, "W"), Some(8));
    }
}
