//! Structural traversals for canonical values and equality. A recursive
//! field such as List (Option T) introduces one helper per container in the
//! same mutual block as T. Lean can then follow every recursive call through
//! constructor fields of the decreasing argument.

use super::{
    DataItem, WithTypeParams, collect_named_types, const_nat_names, emit_lean_variant,
    is_const_nat, lean_canon_binders, lean_ident, lean_implicit_binders, lean_type, lean_type_app,
    lean_type_params,
};
use crate::lang::core_ir::{CoreGenericParam, CoreProgram, TypeExpr, VariantKind};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

type Fields<'a> = Vec<(Option<&'a str>, &'a TypeExpr)>;

pub(super) fn constructors<'a>(item: &'a DataItem<'a>) -> Vec<(&'a str, Fields<'a>)> {
    match item {
        DataItem::Struct(s) => vec![(
            "mk",
            s.fields
                .iter()
                .map(|f| (Some(f.name.as_str()), &f.ty))
                .collect(),
        )],
        DataItem::Enum(e) => e
            .variants
            .iter()
            .map(|v| {
                (
                    v.name.as_str(),
                    match &v.kind {
                        VariantKind::Unit => vec![],
                        VariantKind::Tuple(ts) => ts.iter().map(|t| (None, t)).collect(),
                        VariantKind::Struct(fs) => {
                            fs.iter().map(|f| (Some(f.name.as_str()), &f.ty)).collect()
                        }
                    },
                )
            })
            .collect(),
    }
}

pub(super) fn params(item: &DataItem<'_>) -> Vec<String> {
    match item {
        DataItem::Struct(s) => s.generic_param_names(),
        DataItem::Enum(e) => e.generic_param_names(),
    }
}

pub(super) fn generics<'a>(item: &DataItem<'a>) -> &'a [CoreGenericParam] {
    match item {
        DataItem::Struct(s) => &s.generic_params,
        DataItem::Enum(e) => &e.generic_params,
    }
}

pub(super) fn emit(
    out: &mut String,
    core: &CoreProgram,
    scc: &[&str],
    items: &BTreeMap<&str, DataItem<'_>>,
    recursive: bool,
) {
    emit_decls(out, core, scc, items);
    emit_traversal(out, core, scc, items, recursive, TraversalKind::Cmp);
    emit_traversal(out, core, scc, items, recursive, TraversalKind::Canon);
}

pub(super) fn emit_decls(
    out: &mut String,
    core: &CoreProgram,
    scc: &[&str],
    items: &BTreeMap<&str, DataItem<'_>>,
) {
    if scc.len() > 1 {
        out.push_str("mutual\n");
    }
    for &name in scc {
        let ps = params(&items[name]);
        let gs = generics(&items[name]);
        let tps = lean_type_params(gs);
        let scope = WithTypeParams { scope: core, params: gs };
        match items[name] {
            DataItem::Struct(s) => {
                let _ = writeln!(out, "structure {name}{tps} where");
                for f in &s.fields {
                    let _ = writeln!(
                        out,
                        "  {} : {}",
                        lean_ident(&f.name),
                        lean_type(&scope, &f.ty)
                    );
                }
            }
            DataItem::Enum(e) => {
                let _ = writeln!(out, "inductive {name}{tps} where");
                for v in &e.variants {
                    emit_lean_variant(out, &scope, v, name, &ps);
                }
            }
        }
    }
    if scc.len() > 1 {
        out.push_str("end\n");
    }
    emit_casts(out, core, scc, items);
}

/// Whether `ty` mentions one of the const `Nat` parameters `nats`.
pub(super) fn mentions_nat(ty: &TypeExpr, nats: &BTreeSet<&str>) -> bool {
    match ty {
        TypeExpr::ConstNat(e) => e.terms().keys().any(|n| nats.contains(n.as_str())),
        TypeExpr::Named(n, args) => {
            (args.is_empty() && nats.contains(n.as_str()))
                || args.iter().any(|a| mentions_nat(a, nats))
        }
        TypeExpr::Option(t)
        | TypeExpr::List(t)
        | TypeExpr::Set(t)
        | TypeExpr::Trace(t)
        | TypeExpr::Pool(t)
        | TypeExpr::MachineStates(t, _) => mentions_nat(t, nats),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, ..) => {
            mentions_nat(a, nats) || mentions_nat(b, nats)
        }
        _ => false,
    }
}

/// Index transport of one const-generic type: its binders, hypotheses and both applications.
struct Cast<'a> {
    name: &'a str,
    item: &'a DataItem<'a>,
    nats: BTreeSet<&'a str>,
    /// Implicit binders of the type parameters.
    types: String,
    /// The type at its own parameters.
    app: String,
    /// The type at primed const `Nat` parameters.
    target: String,
}

const SUBST_PROOF: &str = "(by subst_vars; rfl)";

/// Index transport `T.__kayo_cast` of a const-generic type `T`.
pub(super) const CAST: &str = "__kayo_cast";
/// Index transport `T.__kayo_castList` of a list of a const-generic type `T`.
pub(super) const CAST_LIST: &str = "__kayo_castList";
const EXT: &str = "__kayo_ext";
const X: &str = "__kayo_x";
const Y: &str = "__kayo_y";
const XS: &str = "__kayo_xs";

impl<'a> Cast<'a> {
    fn new(name: &'a str, item: &'a DataItem<'a>) -> Option<Self> {
        let gs = generics(item);
        if !gs.iter().any(is_const_nat) {
            return None;
        }
        let tps: Vec<&str> = gs.iter().filter(|g| !is_const_nat(g)).map(CoreGenericParam::name).collect();
        let types = if tps.is_empty() {
            String::new()
        } else {
            format!(" {{{} : Type}}", tps.join(" "))
        };
        let primed: Vec<String> = gs
            .iter()
            .map(|g| {
                if is_const_nat(g) {
                    prime(g.name(), 1)
                } else {
                    g.name().to_owned()
                }
            })
            .collect();
        Some(Self {
            name,
            item,
            nats: gs.iter().filter(|g| is_const_nat(g)).map(CoreGenericParam::name).collect(),
            types,
            app: lean_type_app(name, &params(item)),
            target: lean_type_app(name, &primed),
        })
    }

    fn nat_names(&self) -> Vec<String> {
        const_nat_names(generics(self.item))
    }

    /// `{N N' : Nat}` for every const `Nat` parameter, with `primes` primed copies.
    fn nat_binders(&self, primes: usize) -> String {
        let mut out = String::new();
        for g in generics(self.item).iter().filter(|g| is_const_nat(g)) {
            let names: Vec<String> = (0..=primes).map(|k| prime(g.name(), k)).collect();
            let _ = write!(out, " {{{} : Nat}}", names.join(" "));
        }
        out
    }

    /// `(h_N : N = N')` for every const `Nat` parameter, from prime level `level`.
    fn hyps(&self, level: usize) -> String {
        let mut out = String::new();
        for g in generics(self.item).iter().filter(|g| is_const_nat(g)) {
            let _ = write!(
                out,
                " ({} : {} = {})",
                hyp(g.name(), level),
                prime(g.name(), level),
                prime(g.name(), level + 1)
            );
        }
        out
    }

    fn hyp_args(&self, level: usize) -> String {
        let mut out = String::new();
        for g in generics(self.item).iter().filter(|g| is_const_nat(g)) {
            let _ = write!(out, " {}", hyp(g.name(), level));
        }
        out
    }

    /// A struct none of whose fields depends on an index is rebuilt field by field, so
    /// projections of a cast reduce by `rfl`; every other type is transported along the equations.
    fn fieldwise(&self) -> bool {
        match self.item {
            DataItem::Struct(s) => !s.fields.iter().any(|f| mentions_nat(&f.ty, &self.nats)),
            DataItem::Enum(_) => false,
        }
    }

    /// `term : ty` at the primed parameters.
    fn transport(&self, term: &str, ty: &TypeExpr, items: &BTreeMap<&str, DataItem<'_>>) -> String {
        if !mentions_nat(ty, &self.nats) {
            return term.to_owned();
        }
        let indexed = |t: &TypeExpr| match t {
            TypeExpr::Named(u, args) => items.get(u.as_str()).and_then(|item| {
                let gs = generics(item);
                let count = gs.iter().filter(|g| is_const_nat(g)).count();
                let types_fixed = gs
                    .iter()
                    .zip(args)
                    .all(|(g, a)| is_const_nat(g) || !mentions_nat(a, &self.nats));
                (count > 0 && gs.len() == args.len() && types_fixed)
                    .then(|| (u.clone(), format!(" {SUBST_PROOF}").repeat(count)))
            }),
            _ => None,
        };
        if let Some((_, proofs)) = indexed(ty) {
            return format!("({term}.{CAST}{proofs})");
        }
        if let TypeExpr::List(elem) = ty
            && let Some((u, proofs)) = indexed(elem)
        {
            return format!("({u}.{CAST_LIST}{proofs} {term})");
        }
        format!("(_root_.cast {SUBST_PROOF} {term})")
    }

    fn definitions(&self, out: &mut String) {
        let Self { name, types, app, target, .. } = self;
        let nats1 = self.nat_binders(1);
        let nats0 = self.nat_binders(0);
        let hyps = self.hyps(0);
        let args = self.hyp_args(0);
        let _ = writeln!(out, "namespace {name}");
        if let DataItem::Struct(s) = self.item
            && !s.fields.is_empty()
        {
            let mut eqs = String::new();
            for (i, f) in s.fields.iter().enumerate() {
                let field = lean_ident(&f.name);
                let _ = write!(eqs, " (__kayo_h{i} : {X}.{field} = {Y}.{field})");
            }
            let _ = writeln!(
                out,
                "@[scoped ext, scoped grind ext] theorem {EXT}{types}{nats0} {{{X} {Y} : {app}}}{eqs} : {X} = {Y} := by\n  cases {X}; cases {Y}; simp_all"
            );
        }
        if self.fieldwise() {
            let DataItem::Struct(s) = self.item else {
                unreachable!("only a struct is cast field by field")
            };
            let mut anonymous = String::new();
            for n in self.nat_names() {
                let _ = write!(anonymous, " (_ : {n} = {n}')");
            }
            let fields: Vec<String> =
                s.fields.iter().map(|f| format!("{X}.{}", lean_ident(&f.name))).collect();
            let _ = writeln!(
                out,
                "@[scoped simp, scoped grind =] def {CAST}{types}{nats1}{anonymous} ({X} : {app}) : {target} :=\n  ⟨{}⟩",
                fields.join(", ")
            );
        } else {
            let _ = writeln!(
                out,
                "def {CAST}{types}{nats1}{hyps} ({X} : {app}) : {target} := by\n  subst_vars; exact {X}"
            );
        }
        let mut reflexive = String::new();
        let mut composed = String::new();
        for n in self.nat_names() {
            let _ = write!(reflexive, " ({} : {n} = {n})", hyp(&n, 0));
            let _ = write!(composed, " ({}.trans {})", hyp(&n, 0), hyp(&n, 1));
        }
        let _ = writeln!(
            out,
            "@[scoped simp] theorem {CAST}_self{types}{nats0}{reflexive} ({X} : {app}) : {X}.{CAST}{args} = {X} := rfl"
        );
        let _ = writeln!(
            out,
            "@[scoped simp] theorem {CAST}_cast{types}{}{hyps}{} ({X} : {app}) :\n    ({X}.{CAST}{args}).{CAST}{} = {X}.{CAST}{composed} := by\n  subst_vars; rfl",
            self.nat_binders(2),
            self.hyps(1),
            self.hyp_args(1)
        );
        let _ = writeln!(
            out,
            "def {CAST_LIST}{types}{nats1}{hyps} ({XS} : List {app}) : List {target} := by\n  subst_vars; exact {XS}"
        );
        let _ = writeln!(
            out,
            "@[scoped simp] theorem {CAST_LIST}_self{types}{nats0}{reflexive} ({XS} : List {app}) : {CAST_LIST}{args} {XS} = {XS} := rfl"
        );
        let _ = writeln!(
            out,
            "@[scoped simp] theorem {CAST_LIST}_nil{types}{nats1}{hyps} : {CAST_LIST}{args} ([] : List {app}) = [] := by\n  subst_vars; rfl"
        );
        let _ = writeln!(
            out,
            "@[scoped simp] theorem {CAST_LIST}_cons{types}{nats1}{hyps} ({X} : {app}) ({XS} : List {app}) :\n    {CAST_LIST}{args} ({X} :: {XS}) = {X}.{CAST}{args} :: {CAST_LIST}{args} {XS} := by\n  subst_vars; rfl"
        );
        let _ = writeln!(out, "end {name}");
    }

    /// Constructor and projection equations of a transported type.
    fn equations(&self, out: &mut String, core: &CoreProgram, items: &BTreeMap<&str, DataItem<'_>>) {
        if self.fieldwise() {
            return;
        }
        let Self { name, types, app, .. } = self;
        let scope = WithTypeParams {
            scope: core,
            params: generics(self.item),
        };
        let nats1 = self.nat_binders(1);
        let hyps = self.hyps(0);
        let args = self.hyp_args(0);
        let _ = writeln!(out, "namespace {name}");
        for (ctor, fields) in constructors(self.item) {
            let mut binders = String::new();
            let mut given = String::new();
            let mut moved = String::new();
            for (i, (_, ty)) in fields.iter().enumerate() {
                let _ = write!(binders, " (__kayo_a{i} : {})", lean_type(&scope, ty));
                let _ = write!(given, " __kayo_a{i}");
                let _ = write!(moved, " {}", self.transport(&format!("__kayo_a{i}"), ty, items));
            }
            let applied = format!("{name}.{}", lean_ident(ctor));
            let _ = writeln!(
                out,
                "@[scoped simp, scoped grind =] theorem {CAST}_ctor_{ctor}{types}{nats1}{hyps}{binders} :\n    ({applied}{given} : {app}).{CAST}{args} = {applied}{moved} := by\n  subst_vars; rfl"
            );
        }
        if let DataItem::Struct(s) = self.item {
            for f in &s.fields {
                let field = lean_ident(&f.name);
                let moved = self.transport(&format!("{X}.{field}"), &f.ty, items);
                let _ = writeln!(
                    out,
                    "@[scoped simp, scoped grind =] theorem {CAST}_proj_{}{types}{nats1}{hyps} ({X} : {app}) :\n    ({X}.{CAST}{args}).{field} = {moved} := by\n  subst_vars; rfl",
                    f.name
                );
            }
        }
        let _ = writeln!(out, "end {name}");
    }
}

/// `name` with `level` primes.
fn prime(name: &str, level: usize) -> String {
    lean_ident(&format!("{name}{}", "'".repeat(level)))
}

/// Hypothesis that equates prime level `level` of `name` with the next level.
fn hyp(name: &str, level: usize) -> String {
    format!("__kayo_h_{name}{}", "'".repeat(level))
}

/// Scoped index transport of every const-generic type of `scc`, in the namespace of the type so
/// that none of its `simp`, `grind` or `ext` attributes is global: `T.__kayo_ext` (structs),
/// `T.__kayo_cast` with `__kayo_cast_self` and `__kayo_cast_cast`, `T.__kayo_castList` with its
/// list equations, and one equation `__kayo_cast_ctor_{C}` per constructor and
/// `__kayo_cast_proj_{f}` per projection of a type whose fields depend on an index.
///
/// Every generated declaration and binder name starts with the `__kayo_` prefix.
/// The prefix is reserved by convention only: the frontend does not refuse a source identifier
/// that starts with it, and such an identifier may collide with a generated name.
fn emit_casts(
    out: &mut String,
    core: &CoreProgram,
    scc: &[&str],
    items: &BTreeMap<&str, DataItem<'_>>,
) {
    let casts: Vec<Cast<'_>> =
        scc.iter().filter_map(|&name| Cast::new(name, &items[name])).collect();
    for cast in &casts {
        cast.definitions(out);
    }
    for cast in &casts {
        cast.equations(out, core, items);
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "emits mutually recursive Cmp/Canon traversals for a single data SCC"
)]
pub(super) fn emit_traversal(
    out: &mut String,
    core: &CoreProgram,
    scc: &[&str],
    items: &BTreeMap<&str, DataItem<'_>>,
    recursive: bool,
    kind: TraversalKind,
) {
    if kind == TraversalKind::Cmp {
        for &name in scc {
            if let DataItem::Enum(e) = items[name]
                && e.variants.len() > 1
            {
                let ps = params(&items[name]);
                let app = lean_type_app(name, &ps);
                let mut tps = String::new();
                for g in generics(&items[name]) {
                    let sort = if is_const_nat(g) { "Nat" } else { "Type" };
                    let _ = write!(tps, " {{{} : {sort}}}", g.name());
                }
                let _ = writeln!(out, "def __kayo_tag_{name}{tps} : {app} → Nat");
                for (idx, v) in e.variants.iter().enumerate() {
                    let arity = match &v.kind {
                        VariantKind::Unit => 0,
                        VariantKind::Tuple(ts) => ts.len(),
                        VariantKind::Struct(fs) => fs.len(),
                    };
                    let wilds = " _".repeat(arity);
                    let _ = writeln!(out, "  | .{}{wilds} => {idx}", v.name);
                }
            }
        }
    }
    let mut gen_ctx = Traversal {
        scc,
        nested: vec![],
        builder: recursive && kind == TraversalKind::Canon,
        kind,
        subjects: if scc.iter().any(|&name| generics(&items[name]).iter().any(is_const_nat)) {
            (X, Y)
        } else {
            ("x", "y")
        },
    };
    let (lhs, rhs) = gen_ctx.subjects;
    if recursive {
        out.push_str("mutual\n");
    }
    for &name in scc {
        let item = &items[name];
        let ps = params(item);
        let app = lean_type_app(name, &ps);
        let binders = gen_ctx.binders(generics(item));
        if kind == TraversalKind::Cmp && !recursive && compares_tags(item) {
            let _ = writeln!(
                out,
                "def __kayo_cmp_{name}{binders} ({lhs} {rhs} : {app}) : Ordering :=\n  compare (__kayo_tag_{name} {lhs}) (__kayo_tag_{name} {rhs})"
            );
            continue;
        }
        if let DataItem::Enum(e) = item
            && e.variants.is_empty()
        {
            let fun = gen_ctx.function(name);
            match kind {
                TraversalKind::Cmp => {
                    let _ = writeln!(
                        out,
                        "def {fun}{binders} ({lhs} {rhs} : {app}) : Ordering :=\n  nomatch {lhs}"
                    );
                }
                TraversalKind::Canon => {
                    let _ = writeln!(
                        out,
                        "def {fun}{binders} ({lhs} : {app}) : String :=\n  nomatch {lhs}"
                    );
                }
            }
            continue;
        }
        gen_ctx.header(out, name, &app, &binders);
        gen_ctx.branches(out, name, item);
        if recursive {
            let _ = writeln!(out, "termination_by structural {lhs}");
        }
    }
    let mut i = 0;
    while i < gen_ctx.nested.len() {
        let t = gen_ctx.nested[i].clone();
        gen_ctx.container(out, core, i, &t, generics(&items[scc[0]]));
        i += 1;
    }
    if recursive {
        out.push_str("end\n");
    }
    for &name in scc {
        let ps = params(&items[name]);
        let app = lean_type_app(name, &ps);
        let binders = gen_ctx.binders(generics(&items[name]));
        match kind {
            TraversalKind::Canon => {
                let canon = format!("__kayo_canon_{name}");
                if recursive {
                    let _ = writeln!(
                        out,
                        "def {canon}{binders} ({lhs} : {app}) : String := ({canon}.build {lhs}).render"
                    );
                }
                let _ = writeln!(out, "instance{binders} : KayoCanon {app} := ⟨{canon}⟩");
                let _ = writeln!(
                    out,
                    "instance{binders} : Repr {app} where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)"
                );
            }
            TraversalKind::Cmp => {
                let cmp_fn = gen_ctx.function(name);
                let _ = writeln!(out, "instance{binders} : KayoCmp {app} := ⟨{cmp_fn}⟩");
                let beq = if !recursive
                    && binders.is_empty()
                    && emit_direct_beq(out, name, &items[name], &cmp_fn)
                {
                    format!("{cmp_fn}.beq")
                } else {
                    format!("fun x y => {cmp_fn} x y == .eq")
                };
                let _ = writeln!(out, "instance{binders} : BEq {app} := ⟨{beq}⟩");
                let _ = writeln!(
                    out,
                    "instance{binders} : KayoKeyOrd {app} := ⟨fun x y => {cmp_fn} x y == .lt⟩"
                );
            }
        }
    }
}

fn traversal_args(count: usize, prefix: &str) -> String {
    let mut args = String::new();
    for i in 0..count {
        let _ = write!(args, " {prefix}{i}");
    }
    args
}

fn compares_tags(item: &DataItem<'_>) -> bool {
    matches!(item, DataItem::Enum(e) if e.variants.len() > 1
        && e.variants.iter().all(|v| matches!(v.kind, VariantKind::Unit)))
}

fn emit_direct_beq(out: &mut String, name: &str, item: &DataItem<'_>, cmp: &str) -> bool {
    let cases = constructors(item);
    let proof = if compares_tags(item) {
        let _ = writeln!(
            out,
            "def {cmp}.beq (x y : {name}) : Bool := __kayo_tag_{name} x == __kayo_tag_{name} y"
        );
        "Std.compare_beq_eq_beq.symm".to_owned()
    } else if let [(ctor, fields)] = cases.as_slice()
        && !fields.is_empty()
        && fields.iter().all(|(_, ty)| {
            matches!(
                ty,
                TypeExpr::Bool
                    | TypeExpr::Str
                    | TypeExpr::Int
                    | TypeExpr::U8
                    | TypeExpr::U16
                    | TypeExpr::U32
                    | TypeExpr::U64
                    | TypeExpr::I64
            )
        })
    {
        let checks = (0..fields.len())
            .map(|i| format!("a{i} == b{i}"))
            .collect::<Vec<_>>()
            .join(" && ");
        let a_args = traversal_args(fields.len(), "a");
        let b_args = traversal_args(fields.len(), "b");
        let _ = writeln!(
            out,
            "def {cmp}.beq (x y : {name}) : Bool :=\n  match x, y with\n  | .{ctor}{a_args}, .{ctor}{b_args} => {checks}"
        );
        let mut proof = format!(
            "by\n  cases x with | {ctor}{a_args} =>\n  cases y with | {ctor}{b_args} =>\n  simp only [{cmp}.beq, {cmp}, KayoCmp.kCmp, ← Std.compare_beq_eq_beq]"
        );
        for i in 0..fields.len().saturating_sub(1) {
            if i + 2 == fields.len() {
                let _ = write!(proof, "\n  cases compare a{i} b{i} <;> rfl");
            } else {
                let _ = write!(proof, "\n  cases compare a{i} b{i} <;> try rfl");
            }
        }
        proof
    } else {
        return false;
    };
    let _ = writeln!(
        out,
        "theorem {cmp}.beq_eq (x y : {name}) : {cmp}.beq x y = ({cmp} x y == .eq) := {proof}"
    );
    true
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum TraversalKind {
    Canon,
    Cmp,
}

struct Traversal<'a> {
    scc: &'a [&'a str],
    nested: Vec<TypeExpr>,
    builder: bool,
    kind: TraversalKind,
    /// Names of the traversed values, reserved when a const `Nat` parameter may share a name.
    subjects: (&'static str, &'static str),
}

impl Traversal<'_> {
    fn branches(&mut self, out: &mut String, name: &str, item: &DataItem<'_>) {
        let (_, rhs) = self.subjects;
        let cases = constructors(item);
        let multi = cases.len() > 1;
        for (idx, (ctor, fields)) in cases.iter().enumerate() {
            let args = |p| traversal_args(fields.len(), p);
            let _ = write!(out, "  | .{ctor}{}", args("a"));
            match self.kind {
                TraversalKind::Cmp => {
                    let mut expr = "Ordering.eq".to_owned();
                    for (i, (_, t)) in fields.iter().enumerate().rev() {
                        let ai = format!("a{i}");
                        let bi = format!("b{i}");
                        let cmp = self.apply(t, &ai, &bi);
                        if expr == "Ordering.eq" {
                            expr = cmp;
                        } else {
                            expr = format!("(match {cmp} with | .eq => {expr} | o => o)");
                        }
                    }
                    if multi {
                        let _ = write!(
                            out,
                            " => match {rhs} with | .{ctor}{} => {expr} | _ => compare {idx} (__kayo_tag_{name} {rhs})",
                            args("b")
                        );
                    } else {
                        let _ = write!(out, " => match {rhs} with | .{ctor}{} => {expr}", args("b"));
                    }
                }
                TraversalKind::Canon => {
                    let mut parts = fields
                        .iter()
                        .enumerate()
                        .map(|(i, (key, ty))| (*key, self.apply(ty, &format!("a{i}"), "")))
                        .collect::<Vec<_>>();
                    parts.sort_by_key(|(key, _)| *key);
                    let is_struct_variant = matches!(
                        item,
                        DataItem::Enum(e)
                            if matches!(e.variants[idx].kind, VariantKind::Struct(_))
                    );
                    let (start, end) = if matches!(item, DataItem::Struct(_)) {
                        (format!("struct({name}{{"), "})")
                    } else if is_struct_variant {
                        (format!("ctor_struct({name}::{ctor}{{"), "})")
                    } else if fields.is_empty() {
                        (format!("ctor({name}::{ctor}"), ")")
                    } else {
                        (format!("ctor({name}::{ctor}("), "))")
                    };
                    let mut before = start;
                    out.push_str(" => ");
                    for (key, val) in parts {
                        if let Some(key) = key {
                            let _ = write!(before, "{key}: ");
                        }
                        let _ = write!(out, "{} ++ {val} ++ ", self.chunk(&before));
                        ", ".clone_into(&mut before);
                    }
                    if fields.is_empty() {
                        out.push_str(&self.chunk(&format!("{before}{end}")));
                    } else {
                        out.push_str(&self.chunk(end));
                    }
                }
            }
            out.push('\n');
        }
    }
    fn chunk(&self, text: &str) -> String {
        if self.builder {
            format!("kayoChunk \"{text}\"")
        } else {
            format!("\"{text}\"")
        }
    }
    fn function(&self, name: &str) -> String {
        let op = match self.kind {
            TraversalKind::Canon => "canon",
            TraversalKind::Cmp => "cmp",
        };
        let suffix = if self.builder { ".build" } else { "" };
        format!("__kayo_{op}_{name}{suffix}")
    }
    fn binders(&self, ps: &[CoreGenericParam]) -> String {
        match self.kind {
            TraversalKind::Canon => lean_canon_binders(ps),
            TraversalKind::Cmp => lean_implicit_binders(ps, &["KayoCmp"]),
        }
    }
    fn header(&self, out: &mut String, name: &str, app: &str, binders: &str) {
        let fun = self.function(name);
        let (lhs, rhs) = self.subjects;
        match self.kind {
            TraversalKind::Cmp => {
                let _ = writeln!(
                    out,
                    "def {fun}{binders} ({lhs} {rhs} : {app}) : Ordering :=\n  match {lhs} with"
                );
            }
            TraversalKind::Canon => {
                let ret = if self.builder {
                    "KayoCanon.Builder"
                } else {
                    "String"
                };
                let _ = writeln!(
                    out,
                    "def {fun}{binders} ({lhs} : {app}) : {ret} :=\n  match {lhs} with"
                );
            }
        }
    }
    fn apply(&mut self, t: &TypeExpr, a: &str, b: &str) -> String {
        let mut deps = BTreeSet::new();
        if let TypeExpr::MachineStates(inner, _) = t {
            return self.apply(inner, a, b);
        }
        collect_named_types(t, &mut deps);
        if !self.scc.iter().any(|n| deps.contains(*n)) {
            return match self.kind {
                TraversalKind::Cmp => format!("(KayoCmp.kCmp {a} {b})"),
                TraversalKind::Canon if self.builder => format!("kayoChunk (KayoCanon.kCanon {a})"),
                TraversalKind::Canon => format!("(KayoCanon.kCanon {a})"),
            };
        }
        let name = if let TypeExpr::Named(n, _) = t {
            n.clone()
        } else {
            let i = self.nested.iter().position(|x| x == t).unwrap_or_else(|| {
                self.nested.push(t.clone());
                self.nested.len() - 1
            });
            format!("{}_nested{i}", self.scc[0])
        };
        let f = self.function(&name);
        match self.kind {
            TraversalKind::Cmp => format!("({f} {a} {b})"),
            TraversalKind::Canon if matches!(t, TypeExpr::List(_)) => {
                format!("(kayoChunk \"list([\" ++ {f} {a} ++ kayoChunk \"])\")")
            }
            TraversalKind::Canon => format!("({f} {a})"),
        }
    }
    #[expect(
        clippy::too_many_lines,
        reason = "emits Canon and linear Ordering structural container helpers in one match"
    )]
    fn container(
        &mut self,
        out: &mut String,
        core: &CoreProgram,
        i: usize,
        t: &TypeExpr,
        ps: &[CoreGenericParam],
    ) {
        let name = format!("{}_nested{i}", self.scc[0]);
        let func = self.function(&name);
        let binders = self.binders(ps);
        let scope = WithTypeParams { scope: core, params: ps };
        let ty = lean_type(&scope, t);
        let (lhs, rhs) = self.subjects;
        match self.kind {
            TraversalKind::Cmp => {
                let _ = writeln!(
                    out,
                    "def {func}{binders} ({lhs} {rhs} : {ty}) : Ordering :=\n  match {lhs}, {rhs} with"
                );
            }
            TraversalKind::Canon => {
                let _ = writeln!(
                    out,
                    "def {func}{binders} ({lhs} : {ty}) : KayoCanon.Builder :=\n  match {lhs} with"
                );
            }
        }
        match t {
            TypeExpr::List(e) => {
                let hd = self.apply(e, "a", "b");
                match self.kind {
                    TraversalKind::Cmp => {
                        let _ = writeln!(
                            out,
                            "  | [], [] => .eq\n  | [], _ :: _ => .lt\n  | _ :: _, [] => .gt\n  | a :: xs, b :: ys => match {hd} with | .eq => {func} xs ys | o => o"
                        );
                    }
                    TraversalKind::Canon => {
                        let _ = writeln!(
                            out,
                            "  | [] => kayoChunk \"\"\n  | a :: xs => KayoCanon.Builder.cons ({hd}) xs.isEmpty ({func} xs)"
                        );
                    }
                }
            }
            TypeExpr::Option(e) => {
                let v = self.apply(e, "a", "b");
                match self.kind {
                    TraversalKind::Cmp => {
                        let _ = writeln!(
                            out,
                            "  | some a, some b => {v}\n  | some _, none => .lt\n  | none, some _ => .gt\n  | none, none => .eq"
                        );
                    }
                    TraversalKind::Canon => {
                        let _ = writeln!(
                            out,
                            "  | none => kayoChunk \"none\"\n  | some a => kayoChunk \"some(\" ++ {v} ++ kayoChunk \")\""
                        );
                    }
                }
            }
            TypeExpr::Tuple(l, r, ..) | TypeExpr::Result(l, r) => {
                let left = self.apply(l, "a", "b");
                let right = self.apply(r, "c", "d");
                let pair = matches!(t, TypeExpr::Tuple(..));
                let rhs = match (pair, self.kind) {
                    (true, TraversalKind::Cmp) => {
                        format!("(a,c), (b,d) => match {left} with | .eq => {right} | o => o")
                    }
                    (true, TraversalKind::Canon) => {
                        format!(
                            "(a,c) => kayoChunk \"tuple(\" ++ {left} ++ kayoChunk \", \" ++ {right} ++ kayoChunk \")\""
                        )
                    }
                    (false, TraversalKind::Cmp) => format!(
                        ".ok a, .ok b => {left}\n  | .error c, .error d => {right}\n  | .ok _, .error _ => .lt\n  | .error _, .ok _ => .gt"
                    ),
                    (false, TraversalKind::Canon) => format!(
                        ".ok a => kayoChunk \"ok(\" ++ {left} ++ kayoChunk \")\"\n  | .error c => kayoChunk \"err(\" ++ {right} ++ kayoChunk \")\""
                    ),
                };
                let _ = writeln!(out, "  | {rhs}");
            }
            TypeExpr::Map(l, _) | TypeExpr::Set(l) => {
                let (kind, elem) = if let TypeExpr::Map(_, r) = t {
                    ("map", Box::new(TypeExpr::pair(l.clone(), r.clone())))
                } else {
                    ("set", l.clone())
                };
                match self.kind {
                    TraversalKind::Cmp => {
                        let xs = self.apply(&TypeExpr::List(elem), "a", "b");
                        let _ = writeln!(out, "  | ⟨a⟩, ⟨b⟩ => {xs}");
                    }
                    TraversalKind::Canon => {
                        let _ = writeln!(
                            out,
                            "  | ⟨a⟩ => kayoChunk \"{kind}({{\" ++ {func}_entries a ++ kayoChunk \"}})\"\ntermination_by structural {lhs}"
                        );
                        let _ = writeln!(
                            out,
                            "def {func}_entries{binders} ({lhs} : List {}) : KayoCanon.Builder :=\n  match {lhs} with\n  | [] => kayoChunk \"\"",
                            lean_type(&scope, &elem)
                        );
                        let key = self.apply(l, "a", "");
                        if let TypeExpr::Map(_, r) = t {
                            let val = self.apply(r, "b", "");
                            let _ = writeln!(
                                out,
                                "  | (a,b) :: xs => KayoCanon.Builder.cons ({key} ++ kayoChunk \" => \" ++ {val}) xs.isEmpty ({func}_entries xs)"
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "  | a :: xs => KayoCanon.Builder.cons ({key}) xs.isEmpty ({func}_entries xs)"
                            );
                        }
                    }
                }
            }
            _ => unreachable!(),
        }
        let _ = writeln!(out, "termination_by structural {lhs}");
    }
}

#[cfg(test)]
mod tests {
    use super::super::{TOOLCHAIN, emit_lean_spec};

    #[test]
    fn recursive_canon_bytes_and_closed_equality() {
        let core = crate::lang::elaborate_spec(
            "enum Flag { On, Off }
             struct Key { z: Str, a: U8, b: Bool }
             struct Single { x: U16 }
             enum Words { Words(U32, U64) }
             struct Signed { x: I64, y: Int }
             enum Node {
                 Tip, Wrap { z: Node, a: Key }, Many(List<Option<Node>>),
                 Pair((Node, Node)), Choice(Result<Node, Node>),
                 Dict(Map<U8, Node>), Bag(Set<Node>)
             }
             test t { Node::Tip }",
        )
        .expect("elaborate recursive fixture");
        let mut source = emit_lean_spec(&core).expect("emit recursive fixture");
        assert!(source.contains("__kayo_canon_Node.build"));
        assert!(source.contains("__kayo_cmp_Key.beq_eq"));
        assert!(source.contains("__kayo_cmp_Flag.beq_eq"));
        source.push_str(r#"
namespace KayoSpec
#guard __kayo_canon_Node (.Wrap .Tip ⟨"λ\n", 7, true⟩) ==
  "ctor_struct(Node::Wrap{a: struct(Key{a: int(7), b: bool(true), z: str(\"λ\\n\")}), z: ctor(Node::Tip)})"
#guard __kayo_canon_Node (.Many [none, some .Tip, some (.Many [])]) ==
  "ctor(Node::Many(list([none, some(ctor(Node::Tip)), some(ctor(Node::Many(list([]))))])))"
#guard __kayo_canon_Node (.Pair (.Choice (.ok .Tip), .Choice (.error .Tip))) ==
  "ctor(Node::Pair(tuple(ctor(Node::Choice(ok(ctor(Node::Tip)))), ctor(Node::Choice(err(ctor(Node::Tip)))))))"
#guard __kayo_canon_Node (.Dict ⟨[(1, .Tip), (3, .Bag ⟨[.Tip, .Tip]⟩)]⟩) ==
  "ctor(Node::Dict(map({int(1) => ctor(Node::Tip), int(3) => ctor(Node::Bag(set({ctor(Node::Tip), ctor(Node::Tip)})))})))"
end KayoSpec
"#);
        let out = kayo_process::ProcessSpec::new("lean")
            .env("ELAN_TOOLCHAIN", TOOLCHAIN)
            .arg("-DwarningAsError=true")
            .arg("--stdin")
            .stdin_bytes(source)
            .run()
            .expect("check generated Lean");
        assert!(
            out.success(),
            "{}{}",
            out.stdout_lossy(),
            out.stderr_lossy()
        );
    }
}
