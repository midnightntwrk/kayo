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
    for equality in [false, true] {
        let mut gen_ctx = Traversal {
            scc,
            nested: vec![],
            equality,
        };
        if recursive {
            out.push_str("mutual\n");
        }
        for &name in scc {
            let item = &items[name];
            let ps = params(item);
            let app = lean_type_app(name, ps);
            let binders = gen_ctx.binders(ps);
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
            let class = if equality { "BEq" } else { "KayoCanon" };
            let _ = writeln!(
                out,
                "instance{binders} : {class} {app} := ⟨{}⟩",
                gen_ctx.function(name)
            );
            if !equality {
                let _ = writeln!(
                    out,
                    "instance{binders} : Repr {app} where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)"
                );
            }
        }
    }
}

struct Traversal<'a> {
    scc: &'a [&'a str],
    nested: Vec<TypeExpr>,
    equality: bool,
}

impl Traversal<'_> {
    fn branches(&mut self, out: &mut String, name: &str, item: &DataItem<'_>) {
        let cases = constructors(item);
        for (ctor, fields) in &cases {
            let args = |p| {
                let mut args = String::new();
                for i in 0..fields.len() {
                    let _ = write!(args, " {p}{i}");
                }
                args
            };
            let _ = write!(out, "  | .{ctor}{}", args("a"));
            if self.equality {
                let _ = write!(out, ", .{ctor}{} => ", args("b"));
                let checks = fields
                    .iter()
                    .enumerate()
                    .map(|(i, (_, t))| self.apply(t, &format!("a{i}"), &format!("b{i}")))
                    .collect::<Vec<_>>();
                out.push_str(&if checks.is_empty() {
                    "true".to_owned()
                } else {
                    checks.join(" && ")
                });
            } else {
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
            out.push('\n');
        }
        if self.equality && cases.len() > 1 {
            out.push_str("  | _, _ => false\n");
        }
    }
    fn function(&self, name: &str) -> String {
        let op = if self.equality { "eq" } else { "canon" };
        format!("__kayo_{op}_{name}")
    }
    fn binders(&self, ps: &[String]) -> String {
        let b = lean_canon_binders(ps);
        if self.equality {
            b.replace("KayoCanon", "BEq")
        } else {
            b
        }
    }
    fn header(&self, out: &mut String, name: &str, app: &str, binders: &str, ret: &str) {
        let fun = self.function(name);
        if self.equality {
            let _ = writeln!(
                out,
                "def {fun}{binders} (x y : {app}) : Bool :=\n  match x, y with"
            );
        } else {
            let _ = writeln!(
                out,
                "def {fun}{binders} (x : {app}) : {ret} :=\n  match x with"
            );
        }
    }
    fn apply(&mut self, t: &TypeExpr, a: &str, b: &str) -> String {
        let mut deps = BTreeSet::new();
        collect_named_types(t, &mut deps);
        if !self.scc.iter().any(|n| deps.contains(*n)) {
            return if self.equality {
                format!("({a} == {b})")
            } else {
                format!("(KayoCanon.kCanon {a})")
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
        if self.equality {
            format!("({f} {a} {b})")
        } else if matches!(t, TypeExpr::List(_)) {
            format!("(\"list([\" ++ String.intercalate \", \" ({f} {a}) ++ \"])\" )")
        } else {
            format!("({f} {a})")
        }
    }
    fn container(&mut self, out: &mut String, i: usize, t: &TypeExpr, ps: &[String]) {
        let name = format!("{}_nested{i}", self.scc[0]);
        let func = self.function(&name);
        self.header(
            out,
            &name,
            &lean_type(t),
            &self.binders(ps),
            if matches!(t, TypeExpr::List(_)) {
                "List String"
            } else {
                "String"
            },
        );
        match t {
            TypeExpr::List(e) => {
                let hd = self.apply(e, "a", "b");
                if self.equality {
                    let _ = writeln!(
                        out,
                        "  | [], [] => true\n  | a :: xs, b :: ys => {hd} && {func} xs ys\n  | _, _ => false"
                    );
                } else {
                    let _ = writeln!(out, "  | [] => []\n  | a :: xs => {hd} :: {func} xs");
                }
            }
            TypeExpr::Option(e) => {
                let v = self.apply(e, "a", "b");
                if self.equality {
                    let _ = writeln!(
                        out,
                        "  | none, none => true\n  | some a, some b => {v}\n  | _, _ => false"
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "  | none => \"none\"\n  | some a => \"some(\" ++ {v} ++ \")\""
                    );
                }
            }
            TypeExpr::Tuple(l, r, ..) | TypeExpr::Result(l, r) => {
                let left = self.apply(l, "a", "b");
                let right = self.apply(r, "c", "d");
                let pair = matches!(t, TypeExpr::Tuple(..));
                let rhs = match (pair, self.equality) {
                    (true, true) => format!("(a,c), (b,d) => {left} && {right}"),
                    (true, false) => {
                        format!("(a,c) => \"tuple(\" ++ {left} ++ \", \" ++ {right} ++ \")\"")
                    }
                    (false, true) => format!(
                        ".ok a, .ok b => {left}\n  | .error c, .error d => {right}\n  | _, _ => false"
                    ),
                    (false, false) => format!(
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
                if self.equality {
                    let xs = self.apply(&TypeExpr::List(elem), "a", "b");
                    let _ = writeln!(out, "  | ⟨a⟩, ⟨b⟩ => {xs}");
                } else {
                    let _ = writeln!(
                        out,
                        "  | ⟨a⟩ => \"{kind}({{\" ++ String.intercalate \", \" ({func}_entries a) ++ \"}})\"\ntermination_by structural x"
                    );
                    let binders = self.binders(ps);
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
            _ => unreachable!(),
        }
        out.push_str("termination_by structural x\n");
    }
}
