//! Structural traversals for canonical values and equality. A recursive
//! field such as List (Option T) introduces one helper per container in the
//! same mutual block as T. Lean can then follow every recursive call through
//! constructor fields of the decreasing argument.

use super::{
    DataItem, collect_named_types, emit_lean_variant, lean_canon_binders, lean_ident, lean_type,
    lean_type_app, lean_type_params,
};
use crate::lang::core_ir::{TypeExpr, VariantKind};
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

pub(super) fn params<'a>(item: &'a DataItem<'_>) -> &'a [String] {
    match item {
        DataItem::Struct(s) => &s.type_params,
        DataItem::Enum(e) => &e.type_params,
    }
}

pub(super) fn emit(
    out: &mut String,
    scc: &[&str],
    items: &BTreeMap<&str, DataItem<'_>>,
    recursive: bool,
) {
    emit_decls(out, scc, items);
    emit_traversals(out, scc, items, recursive);
}

pub(super) fn emit_decls(
    out: &mut String,
    scc: &[&str],
    items: &BTreeMap<&str, DataItem<'_>>,
) {
    if scc.len() > 1 {
        out.push_str("mutual\n");
    }
    for &name in scc {
        let ps = params(&items[name]);
        let tps = lean_type_params(ps);
        match items[name] {
            DataItem::Struct(s) => {
                let _ = writeln!(out, "structure {name}{tps} where");
                for f in &s.fields {
                    let _ = writeln!(out, "  {} : {}", lean_ident(&f.name), lean_type(&f.ty));
                }
            }
            DataItem::Enum(e) => {
                let _ = writeln!(out, "inductive {name}{tps} where");
                for v in &e.variants {
                    emit_lean_variant(out, v, name, ps);
                }
            }
        }
    }
    if scc.len() > 1 {
        out.push_str("end\n");
    }
}

pub(super) fn emit_traversals(
    out: &mut String,
    scc: &[&str],
    items: &BTreeMap<&str, DataItem<'_>>,
    recursive: bool,
) {
    for kind in [TraversalKind::Canon, TraversalKind::Cmp] {
        if kind == TraversalKind::Cmp {
            for &name in scc {
                if let DataItem::Enum(e) = items[name]
                    && e.variants.len() > 1
                {
                    let ps = params(&items[name]);
                    let app = lean_type_app(name, ps);
                    let mut tps = String::new();
                    for p in ps {
                        let _ = write!(tps, " {{{p} : Type}}");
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
            kind,
        };
        if recursive {
            out.push_str("mutual\n");
        }
        for &name in scc {
            let item = &items[name];
            let ps = params(item);
            let app = lean_type_app(name, ps);
            let binders = gen_ctx.binders(ps);
            if kind == TraversalKind::Cmp
                && !recursive
                && let DataItem::Enum(e) = item
                && e.variants.len() > 1
                && e.variants.iter().all(|v| matches!(v.kind, VariantKind::Unit))
            {
                let _ = writeln!(
                    out,
                    "def __kayo_cmp_{name}{binders} (x y : {app}) : Ordering :=\n  compare (__kayo_tag_{name} x) (__kayo_tag_{name} y)"
                );
                continue;
            }
            gen_ctx.header(out, name, &app, &binders, "String");
            gen_ctx.branches(out, name, item);
            if recursive {
                out.push_str("termination_by structural x\n");
            }
        }
        let mut i = 0;
        while i < gen_ctx.nested.len() {
            let t = gen_ctx.nested[i].clone();
            gen_ctx.container(out, i, &t, params(&items[scc[0]]));
            i += 1;
        }
        if recursive {
            out.push_str("end\n");
        }
        for &name in scc {
            let ps = params(&items[name]);
            let app = lean_type_app(name, ps);
            let binders = gen_ctx.binders(ps);
            match kind {
                TraversalKind::Canon => {
                    let _ = writeln!(
                        out,
                        "instance{binders} : KayoCanon {app} := ⟨{}⟩",
                        gen_ctx.function(name)
                    );
                    let _ = writeln!(
                        out,
                        "instance{binders} : Repr {app} where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)"
                    );
                }
                TraversalKind::Cmp => {
                    let cmp_fn = gen_ctx.function(name);
                    let _ = writeln!(out, "instance{binders} : KayoCmp {app} := ⟨{cmp_fn}⟩");
                    let _ = writeln!(
                        out,
                        "instance{binders} : BEq {app} := ⟨fun x y => {cmp_fn} x y == .eq⟩"
                    );
                    let _ = writeln!(
                        out,
                        "instance{binders} : KayoKeyOrd {app} := ⟨fun x y => {cmp_fn} x y == .lt⟩"
                    );
                }
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TraversalKind {
    Canon,
    Cmp,
}

struct Traversal<'a> {
    scc: &'a [&'a str],
    nested: Vec<TypeExpr>,
    kind: TraversalKind,
}

impl Traversal<'_> {
    fn branches(&mut self, out: &mut String, name: &str, item: &DataItem<'_>) {
        let cases = constructors(item);
        let multi = cases.len() > 1;
        for (idx, (ctor, fields)) in cases.iter().enumerate() {
            let args = |p| {
                let mut args = String::new();
                for i in 0..fields.len() {
                    let _ = write!(args, " {p}{i}");
                }
                args
            };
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
                            " => match y with | .{ctor}{} => {expr} | _ => compare {idx} (__kayo_tag_{name} y)",
                            args("b")
                        );
                    } else {
                        let _ = write!(out, " => match y with | .{ctor}{} => {expr}", args("b"));
                    }
                }
                TraversalKind::Canon => {
                    let mut parts = fields
                        .iter()
                        .enumerate()
                        .map(|(i, (k, t))| {
                            let v = self.apply(t, &format!("a{i}"), "");
                            (
                                *k,
                                k.map_or_else(|| v.clone(), |key| format!("(\"{key}: \" ++ {v})")),
                            )
                        })
                        .collect::<Vec<_>>();
                    if parts.iter().any(|p| p.0.is_some()) {
                        parts.sort_by_key(|p| p.0);
                    }
                    let body = parts
                        .into_iter()
                        .map(|p| p.1)
                        .collect::<Vec<_>>()
                        .join(", ");
                    let (start, end) = if matches!(item, DataItem::Struct(_)) {
                        (format!("struct({name}{{"), "})")
                    } else if fields.is_empty() {
                        (format!("ctor({name}::{ctor}"), ")")
                    } else if fields[0].0.is_some() {
                        (format!("ctor_struct({name}::{ctor}{{"), "})")
                    } else {
                        (format!("ctor({name}::{ctor}("), "))")
                    };
                    let _ = write!(
                        out,
                        " => \"{start}\" ++ String.intercalate \", \" [{body}] ++ \"{end}\""
                    );
                }
            }
            out.push('\n');
        }
    }
    fn function(&self, name: &str) -> String {
        let op = match self.kind {
            TraversalKind::Canon => "canon",
            TraversalKind::Cmp => "cmp",
        };
        format!("__kayo_{op}_{name}")
    }
    fn binders(&self, ps: &[String]) -> String {
        if ps.is_empty() {
            return String::new();
        }
        match self.kind {
            TraversalKind::Canon => lean_canon_binders(ps),
            TraversalKind::Cmp => lean_canon_binders(ps).replace("KayoCanon", "KayoCmp"),
        }
    }
    fn header(&self, out: &mut String, name: &str, app: &str, binders: &str, ret: &str) {
        let fun = self.function(name);
        match self.kind {
            TraversalKind::Cmp => {
                let _ = writeln!(
                    out,
                    "def {fun}{binders} (x y : {app}) : Ordering :=\n  match x with"
                );
            }
            TraversalKind::Canon => {
                let _ = writeln!(
                    out,
                    "def {fun}{binders} (x : {app}) : {ret} :=\n  match x with"
                );
            }
        }
    }
    fn apply(&mut self, t: &TypeExpr, a: &str, b: &str) -> String {
        let mut deps = BTreeSet::new();
        collect_named_types(t, &mut deps);
        if !self.scc.iter().any(|n| deps.contains(*n)) {
            return match self.kind {
                TraversalKind::Cmp => format!("(KayoCmp.kCmp {a} {b})"),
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
                format!("(\"list([\" ++ String.intercalate \", \" ({f} {a}) ++ \"])\" )")
            }
            TraversalKind::Canon => format!("({f} {a})"),
        }
    }
    #[expect(
        clippy::too_many_lines,
        reason = "emits Canon and linear Ordering structural container helpers in one match"
    )]
    fn container(&mut self, out: &mut String, i: usize, t: &TypeExpr, ps: &[String]) {
        let name = format!("{}_nested{i}", self.scc[0]);
        let func = self.function(&name);
        let binders = self.binders(ps);
        let ty = lean_type(t);
        match self.kind {
            TraversalKind::Cmp => {
                let _ = writeln!(
                    out,
                    "def {func}{binders} (x y : {ty}) : Ordering :=\n  match x, y with"
                );
            }
            TraversalKind::Canon => {
                let ret = if matches!(t, TypeExpr::List(_)) {
                    "List String"
                } else {
                    "String"
                };
                let _ = writeln!(
                    out,
                    "def {func}{binders} (x : {ty}) : {ret} :=\n  match x with"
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
                        let _ = writeln!(out, "  | [] => []\n  | a :: xs => {hd} :: {func} xs");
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
                            "  | none => \"none\"\n  | some a => \"some(\" ++ {v} ++ \")\""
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
                        format!("(a,c) => \"tuple(\" ++ {left} ++ \", \" ++ {right} ++ \")\"")
                    }
                    (false, TraversalKind::Cmp) => format!(
                        ".ok a, .ok b => {left}\n  | .error c, .error d => {right}\n  | .ok _, .error _ => .lt\n  | .error _, .ok _ => .gt"
                    ),
                    (false, TraversalKind::Canon) => format!(
                        ".ok a => \"ok(\" ++ {left} ++ \")\"\n  | .error c => \"err(\" ++ {right} ++ \")\""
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
                            "  | ⟨a⟩ => \"{kind}({{\" ++ String.intercalate \", \" ({func}_entries a) ++ \"}})\"\ntermination_by structural x"
                        );
                        let _ = writeln!(
                            out,
                            "def {func}_entries{binders} (x : List {}) : List String :=\n  match x with\n  | [] => []",
                            lean_type(&elem)
                        );
                        let key = self.apply(l, "a", "");
                        if let TypeExpr::Map(_, r) = t {
                            let val = self.apply(r, "b", "");
                            let _ = writeln!(
                                out,
                                "  | (a,b) :: xs => ({key} ++ \" => \" ++ {val}) :: {func}_entries xs"
                            );
                        } else {
                            let _ = writeln!(out, "  | a :: xs => {key} :: {func}_entries xs");
                        }
                    }
                }
            }
            _ => unreachable!(),
        }
        out.push_str("termination_by structural x\n");
    }
}
