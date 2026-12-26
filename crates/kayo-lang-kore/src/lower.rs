#![forbid(unsafe_code)]
#![expect(
    clippy::many_single_char_names,
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "one lowering function per Core IR construct; bindings mirror the emitted DSL variables"
)]
//! Lowering of a sealed [`CoreProgram`] into checked DSL equations over the prelude value algebra.
//!
//! Every expression lowers to a `SortVal` term whose normal form is either a value constructor or
//! `Abr(..)`. Control constructs become per-site helper functions whose left-hand sides capture the
//! in-scope user variables the branch bodies mention, so branch bodies are only instantiated once
//! their scrutinee is a value. User variables render as `u'<escaped>`; internal variables (`h`
//! hooks, `d` depth, `ms` measure, `p`/`w`/`r` pattern variables) never contain `'`.

use super::kdsl::{KSort, Unit};
use super::prelude::{and_all, rf};
use kayo_lang_core::lang::boundary::PropTarget;
use kayo_lang_core::lang::core_ir::CoreProgram;
use kayo_lang_core::lang::core_ir::{
    BinOp, BitField, BuiltinOp, Expr, FieldPat, FnDecl, HookBind, LawBody, LawDecl, Pat,
    QualTarget, QueryClause, QueryDecl, TypeExpr, UnOp, VariantKind,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Emission profile.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KoreProfile {
    /// Live `KAYO.*` external hooks.
    Default,
    /// Pure-expression `KAYO-SPEC`: no `\rewrites`, no `KAYO.*` hooks, no simplification axioms.
    StrictExpression,
}

const STDLIB_NS: [&str; 14] = [
    "Map", "Set", "List", "Str", "Int", "U8", "U16", "U32", "U64", "I64", "U256", "F32", "F64",
    "Bytes",
];

const MAX_ALTS: usize = 64;
const GROUP_MAX: usize = 150;

/// Injective escape of a source identifier into the DSL identifier alphabet `[A-Za-z0-9'-]`.
#[must_use]
pub fn esc(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() + 4);
    for b in raw.bytes() {
        if b.is_ascii_alphanumeric() {
            out.push(char::from(b));
        } else {
            let _ = write!(out, "-{b:02x}-");
        }
    }
    out
}

/// Encode a UTF-8 string as a KORE string-literal body holding one character per byte.
#[must_use]
pub fn kstr(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for b in raw.bytes() {
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            0x20..=0x7e => out.push(char::from(b)),
            _ => {
                let _ = write!(out, "\\x{b:02x}");
            }
        }
    }
    out
}

pub(crate) fn uv(name: &str) -> String {
    format!("u'{}", esc(name))
}

pub(crate) fn lit_str(s: &str) -> String {
    format!("\"{}\"", kstr(s))
}

fn expr_has_try(e: &Expr) -> bool {
    if matches!(e, Expr::Try(..)) {
        return true;
    }
    let mut found = false;
    kayo_lang_core::lang::core_ir::for_each_child(e, &mut |child| {
        if !found && expr_has_try(child) {
            found = true;
        }
    });
    found
}

/// Replace identifier tokens of `text` according to `map` (string literals are left untouched).
#[must_use]
pub fn subst(text: &str, map: &BTreeMap<String, String>) -> String {
    if map.is_empty() {
        return text.to_owned();
    }
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            let start = i;
            i += 1;
            while i < bytes.len() && bytes[i] != b'"' {
                if bytes[i] == b'\\' {
                    i += 1;
                }
                i += 1;
            }
            i = (i + 1).min(bytes.len());
            out.push_str(&text[start..i]);
        } else if b.is_ascii_alphanumeric() || b == b'\'' || b == b'-' {
            let start = i;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'\'' || bytes[i] == b'-')
            {
                i += 1;
            }
            let tok = &text[start..i];
            match map.get(tok) {
                Some(rep) => out.push_str(rep),
                None => out.push_str(tok),
            }
        } else {
            out.push(char::from(b));
            i += 1;
        }
    }
    out
}

/// Lexical context of the expression being lowered.
#[derive(Clone, Debug)]
pub struct Cx {
    /// In-scope user variable names.
    pub scope: Vec<String>,
    /// `0` function, `1` rule, `2` query/test.
    pub mode: u8,
    /// Function whose decreasing measure `ms` is in scope.
    pub self_fn: Option<String>,
    /// Function whose direct self-call in tail position is depth-exempt.
    pub tail_self: Option<String>,
    /// When lowering const `i`, only consts `< i` are visible.
    pub const_limit: Option<usize>,
}

impl Cx {
    /// Fresh context.
    #[must_use]
    pub const fn new(mode: u8) -> Self {
        Self {
            scope: Vec::new(),
            mode,
            self_fn: None,
            tail_self: None,
            const_limit: None,
        }
    }

    /// Context for a non-tail subexpression (clears `tail_self`).
    #[must_use]
    pub fn non_tail(&self) -> Self {
        let mut c = self.clone();
        c.tail_self = None;
        c
    }

    fn has(&self, n: &str) -> bool {
        self.scope.iter().any(|s| s == n)
    }

    /// Extend the scope with `names`.
    #[must_use]
    pub fn with(&self, names: &[String]) -> Self {
        let mut c = self.clone();
        for n in names {
            if !c.has(n) {
                c.scope.push(n.clone());
            }
        }
        c
    }

    fn without(&self, names: &[&str]) -> Self {
        let mut c = self.clone();
        c.scope.retain(|s| !names.contains(&s.as_str()));
        c
    }

    /// Where a failing `?` lowered in this context transfers control (`lang::boundary`).
    /// `?` in tests is refused statically (`try-without-target`), so mode `2` is a query body.
    #[must_use]
    pub const fn prop_target(&self) -> PropTarget {
        match self.mode {
            0 => PropTarget::FnReturn,
            1 => PropTarget::RuleStep,
            _ => PropTarget::QueryReturn,
        }
    }
}

/// Prelude `?` operator implementing `target`: `Try1` disables the rule, `Try0` propagates the
/// residual to the enclosing `fn`/`query` via `Fin`.
#[must_use]
pub const fn try_symbol(target: PropTarget) -> &'static str {
    match target {
        PropTarget::RuleStep => "Try1",
        PropTarget::FnReturn | PropTarget::QueryReturn => "Try0",
    }
}

/// One compiled pattern alternative.
#[derive(Clone, Debug, Default)]
pub struct Alt {
    /// Left-hand-side term per scrutinee position.
    pub lhs: Vec<String>,
    /// Builtin-only boolean guards.
    pub guards: Vec<String>,
    /// User name to bound term.
    pub binds: Vec<(String, String)>,
    /// Equality obligations checked after matching.
    pub eqs: Vec<(String, String)>,
    /// DSL variables occurring in `lhs`.
    pub vars: Vec<(String, KSort)>,
}

impl Alt {
    fn bound(&self, n: &str) -> Option<&String> {
        self.binds.iter().find(|(k, _)| k == n).map(|(_, t)| t)
    }
}

/// Pre-lowered dispatch arm.
pub struct Arm {
    /// Pattern alternatives (in order).
    pub alts: Vec<Alt>,
    /// Lowered body text over `scope ∪ names`.
    pub body: String,
    /// Names bound by this arm.
    pub names: Vec<String>,
}

/// Program lowering state.
pub struct Lowerer<'a> {
    /// Program being lowered.
    pub core: &'a CoreProgram,
    /// Program DSL unit (imports the prelude symbols).
    pub u: Unit,
    /// Emission profile.
    pub profile: KoreProfile,
    declaration: usize,
    seq: usize,
    err: Option<String>,
    hook_pairs: BTreeSet<(String, String)>,
    hook_ns: BTreeSet<String>,
    const_idx: BTreeMap<String, usize>,
    /// Struct field names by struct name (sorted).
    pub struct_fields: BTreeMap<String, Vec<String>>,
    /// Struct field types by struct name.
    pub struct_types: BTreeMap<String, Vec<(String, TypeExpr)>>,
    /// Struct-variant fields by `(enum, variant)` (sorted).
    pub variant_fields: BTreeMap<(String, String), Vec<(String, TypeExpr)>>,
    adt_names: BTreeSet<String>,
    /// `CoreMachine::state_enum` of every machine whose states it inherits from a base.
    state_enums: BTreeMap<String, String>,
    /// Name to use for the next dispatcher's entry group.
    pub force_name: Option<String>,
}

fn walk_pat_names(p: &Pat, out: &mut BTreeSet<String>) {
    match p {
        Pat::Bind(x) | Pat::EqVar(x) => {
            out.insert(x.name_hint.clone());
        }
        Pat::At(x, q) => {
            out.insert(x.name_hint.clone());
            walk_pat_names(q, out);
        }
        Pat::Or(a, b) | Pat::Tuple(a, b) => {
            walk_pat_names(a, out);
            walk_pat_names(b, out);
        }
        Pat::Some(q) | Pat::Ok(q) | Pat::Err(q) | Pat::ListSingle(q) => {
            walk_pat_names(q, out);
        }
        Pat::Ctor { args, .. } => {
            for a in args {
                walk_pat_names(a, out);
            }
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for f in fields {
                match f {
                    FieldPat::Named(_, q) => walk_pat_names(q, out),
                    FieldPat::Shorthand(n) => {
                        out.insert(n.name_hint.clone());
                    }
                    FieldPat::Rest => {}
                }
            }
        }
        Pat::Bits(bfs) => {
            for bf in bfs {
                if let BitField::Var { name, .. } = bf {
                    out.insert(name.name_hint.clone());
                }
            }
        }
        Pat::ListCons { head, tail, .. } => {
            walk_pat_names(head, out);
            walk_pat_names(tail, out);
        }
        Pat::Wild
        | Pat::Int(..)
        | Pat::BigZ(..)
        | Pat::U256(..)
        | Pat::Float(..)
        | Pat::Bool(..)
        | Pat::Str(..)
        | Pat::None
        | Pat::ListEmpty => {}
    }
}

/// Identifiers mentioned anywhere in `e` (over-approximation of its free variables).
#[must_use]
pub fn mentions(e: &Expr) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    walk_mentions(e, &mut out);
    out
}

fn walk_hook_binds(hbs: &[HookBind], out: &mut BTreeSet<String>) {
    for hb in hbs {
        for a in &hb.args {
            walk_mentions(a, out);
        }
        walk_mentions(&hb.result, out);
    }
}

fn walk_mentions(e: &Expr, out: &mut BTreeSet<String>) {
    match e {
        Expr::Unit(_)
        | Expr::Unconstrained(_)
        | Expr::Int(..)
        | Expr::BigInt(..)
        | Expr::Float(..)
        | Expr::Bool(..)
        | Expr::Str(..)
        | Expr::None(_)
        | Expr::Const(..)
        | Expr::ConstParam { .. } => {}
        Expr::Var(x, _) => {
            out.insert(x.name_hint.clone());
        }
        Expr::Tuple(a, b, _) => {
            walk_mentions(a, out);
            walk_mentions(b, out);
        }
        Expr::Quantifier {
            var, list_id, pred, ..
        } => {
            out.insert(var.name_hint.clone());
            out.insert(list_id.name_hint.clone());
            walk_mentions(pred, out);
        }
        Expr::Some(a, _)
        | Expr::Ok(a, _)
        | Expr::Err(a, _)
        | Expr::Coerce { value: a, .. }
        | Expr::Try(a, _, _) => walk_mentions(a, out),
        Expr::MachineInit {
            fields, hook_binds, ..
        } => {
            for (_, f) in fields {
                walk_mentions(f, out);
            }
            walk_hook_binds(hook_binds, out);
        }
        Expr::MachineRun {
            fields,
            handle_arms,
            hook_binds,
            ..
        } => {
            for (_, f) in fields {
                walk_mentions(f, out);
            }
            for a in handle_arms {
                walk_mentions(&a.arg, out);
            }
            walk_hook_binds(hook_binds, out);
        }
        Expr::ListFold {
            list,
            init,
            acc_var,
            elem_var,
            body,
            ..
        } => {
            walk_mentions(list, out);
            walk_mentions(init, out);
            out.insert(acc_var.name_hint.clone());
            out.insert(elem_var.name_hint.clone());
            walk_mentions(body, out);
        }
        Expr::QualCall { args, .. } => {
            for a in args.iter().flatten() {
                walk_mentions(a, out);
            }
        }
        Expr::CtorStruct { fields, .. } => {
            for (_, f) in fields {
                walk_mentions(f, out);
            }
        }
        Expr::StructLit { base, fields, .. } => {
            if let Some(b) = base {
                walk_mentions(b, out);
            }
            for (_, f) in fields {
                walk_mentions(f, out);
            }
        }
        Expr::List(es, _) => {
            for a in es {
                walk_mentions(a, out);
            }
        }
        Expr::ListCons { head, tail, .. } => {
            walk_mentions(head, out);
            walk_mentions(tail, out);
        }
        Expr::Call { args, .. } => {
            for a in args {
                walk_mentions(a, out);
            }
        }
        Expr::MethodCall { base, args, .. } => {
            walk_mentions(base, out);
            for a in args {
                walk_mentions(a, out);
            }
        }
        Expr::Field { base, .. } => walk_mentions(base, out),
        Expr::Assert { cond, rest, .. } => {
            walk_mentions(cond, out);
            if let Some(r) = rest {
                walk_mentions(r, out);
            }
        }
        Expr::Let {
            pat, value, body, ..
        } => {
            walk_pat_names(pat, out);
            walk_mentions(value, out);
            walk_mentions(body, out);
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            walk_mentions(cond, out);
            walk_mentions(then_br, out);
            walk_mentions(else_br, out);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            walk_mentions(scrutinee, out);
            for (p, b) in arms {
                walk_pat_names(p, out);
                walk_mentions(b, out);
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
            walk_mentions(trace, out);
            out.insert(s1.name_hint.clone());
            out.insert(mid.name_hint.clone());
            out.insert(s2.name_hint.clone());
            for c in clauses {
                match c {
                    QueryClause::Requires(x) => walk_mentions(x, out),
                    QueryClause::RequiresForall {
                        var, list_id, pred, ..
                    } => {
                        out.insert(var.name_hint.clone());
                        out.insert(list_id.name_hint.clone());
                        walk_mentions(pred, out);
                    }
                    QueryClause::Let(p, x) => {
                        walk_pat_names(p, out);
                        walk_mentions(x, out);
                    }
                }
            }
            walk_mentions(then_br, out);
            walk_mentions(else_br, out);
        }
        Expr::Unary { expr, .. } => walk_mentions(expr, out),
        Expr::Binary { lhs, rhs, .. } => {
            walk_mentions(lhs, out);
            walk_mentions(rhs, out);
        }
        Expr::IsPat { expr, pat, .. } => {
            walk_mentions(expr, out);
            walk_pat_names(pat, out);
        }
    }
}

fn collect_hook_pairs_expr(e: &Expr, out: &mut BTreeSet<(String, String)>) {
    let push = |hbs: &[HookBind], out: &mut BTreeSet<(String, String)>| {
        for hb in hbs {
            out.insert((hb.hook.clone(), hb.op.clone()));
        }
    };
    match e {
        Expr::MachineInit { hook_binds, .. } | Expr::MachineRun { hook_binds, .. } => {
            push(hook_binds, out);
        }
        _ => {}
    }
    for_each_child(e, &mut |c| collect_hook_pairs_expr(c, out));
}

use kayo_lang_core::lang::core_ir::for_each_child;

fn binop_fn(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "BAdd",
        BinOp::Sub => "BSub",
        BinOp::Mul => "BMul",
        BinOp::Div => "BDiv",
        BinOp::Rem => "BRem",
        BinOp::BitAnd => "BAnd",
        BinOp::BitOr => "BOr",
        BinOp::BitXor => "BXor",
        BinOp::Shl => "BShl",
        BinOp::Shr => "BShr",
        BinOp::Concat => "BConcat",
        BinOp::Eq => "BEq",
        BinOp::Ne => "BNe",
        BinOp::Lt => "BLt",
        BinOp::Le => "BLe",
        BinOp::Gt => "BGt",
        BinOp::Ge => "BGe",
        BinOp::And | BinOp::Or | BinOp::Implies => "",
    }
}

/// `WL(a, WL(b, LNil()))`.
#[must_use]
pub fn wl(items: &[String]) -> String {
    let mut out = "LNil()".to_owned();
    for it in items.iter().rev() {
        out = format!("WL({it}, {out})");
    }
    out
}

/// `LCons(a, LCons(b, LNil()))`.
#[must_use]
pub fn lcons(items: &[String]) -> String {
    let mut out = "LNil()".to_owned();
    for it in items.iter().rev() {
        out = format!("LCons({it}, {out})");
    }
    out
}

impl<'a> Lowerer<'a> {
    /// Create a lowerer whose unit imports `prelude`.
    #[must_use]
    pub fn new(core: &'a CoreProgram, prelude: &Unit, profile: KoreProfile) -> Self {
        let mut hook_pairs = BTreeSet::new();
        for t in &core.tests {
            for hb in &t.hook_binds {
                hook_pairs.insert((hb.hook.clone(), hb.op.clone()));
            }
            collect_hook_pairs_expr(&t.body, &mut hook_pairs);
        }
        for f in core.world1_fns() {
            collect_hook_pairs_expr(&f.body, &mut hook_pairs);
        }
        for q in &core.queries {
            collect_hook_pairs_expr(&q.body, &mut hook_pairs);
        }
        for c in &core.consts {
            collect_hook_pairs_expr(&c.value, &mut hook_pairs);
        }
        let mut struct_fields = BTreeMap::new();
        let mut struct_types = BTreeMap::new();
        let mut adt_names = BTreeSet::new();
        for s in &core.structs {
            let mut names: Vec<String> = s.fields.iter().map(|f| f.name.clone()).collect();
            names.sort();
            names.dedup();
            struct_fields.insert(s.name.clone(), names);
            struct_types.insert(
                s.name.clone(),
                s.fields
                    .iter()
                    .map(|f| (f.name.clone(), f.ty.clone()))
                    .collect(),
            );
            adt_names.insert(s.name.clone());
        }
        let mut variant_fields = BTreeMap::new();
        for e in &core.enums {
            adt_names.insert(e.name.clone());
            for v in &e.variants {
                if let VariantKind::Struct(fs) = &v.kind {
                    variant_fields.insert(
                        (e.name.clone(), v.name.clone()),
                        fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect(),
                    );
                }
            }
        }
        for m in &core.machines {
            for v in &m.states {
                if let VariantKind::Struct(fs) = &v.kind {
                    variant_fields.insert(
                        (m.name.clone(), v.name.clone()),
                        fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect(),
                    );
                }
            }
        }
        let state_enums = core
            .machines
            .iter()
            .filter(|m| !core.enums.iter().any(|e| e.name == m.name))
            .filter_map(|m| {
                let owner = m.state_enum(&core.machines);
                (owner != m.name).then(|| (m.name.clone(), owner.to_owned()))
            })
            .collect();
        Self {
            core,
            u: Unit::importing(prelude),
            profile,
            declaration: 0,
            seq: 0,
            err: None,
            hook_pairs,
            hook_ns: core.hooks.iter().map(|h| h.name.clone()).collect(),
            const_idx: core
                .consts
                .iter()
                .enumerate()
                .map(|(i, c)| (c.name.clone(), i))
                .collect(),
            struct_fields,
            struct_types,
            variant_fields,
            adt_names,
            state_enums,
            force_name: None,
        }
    }

    /// Enum name carried by a constructor of `name`: a refining machine that inherits its base's
    /// states uses the base's state enum (`Sub::V` denotes `Base::V`).
    pub(crate) fn ctor_enum<'n>(&'n self, name: &'n str) -> &'n str {
        self.state_enums.get(name).map_or(name, String::as_str)
    }

    /// First DSL error encountered (a generator bug).
    #[must_use]
    pub fn error(&self) -> Option<&String> {
        self.err.as_ref()
    }

    pub(super) fn begin_declaration(&mut self) {
        self.declaration += 1;
        self.seq = 0;
    }
    /// Unique symbol suffix with a declaration-local site number.
    pub fn fresh(&mut self) -> String {
        self.seq += 1;
        let id = self.seq;
        if self.declaration == 1 {
            id.to_string()
        } else {
            format!("{}x{id}", self.declaration)
        }
    }

    /// Declare a `SortVal`-valued defined function.
    pub fn sym(&mut self, name: &str, params: &[KSort]) {
        self.sym_ret(name, params, KSort::Val);
    }

    /// Declare a defined function with an explicit result sort.
    pub fn sym_ret(&mut self, name: &str, params: &[KSort], ret: KSort) {
        if let Err(e) = self.u.declare(
            name,
            params,
            ret,
            super::kdsl::SymKind::Func { total: false },
        ) && self.err.is_none()
        {
            self.err = Some(e);
        }
    }

    /// Add an equation line.
    pub fn eq(&mut self, line: &str) {
        if let Err(e) = self.u.equation(line)
            && self.err.is_none()
        {
            self.err = Some(e);
        }
    }

    /// Add a typed equation through the same checks as [`Self::eq`].
    pub(super) fn eq_t(
        &mut self,
        lhs: super::kdsl::Term,
        rhs: super::kdsl::Term,
        guard: Option<super::kdsl::Term>,
        attr: super::kdsl::EqnAttr,
    ) {
        if let Err(e) = self.u.push_eq_checked(lhs, rhs, guard, attr) {
            self.fail(e);
        }
    }

    pub(super) fn strict_args(
        &mut self,
        entry: &str,
        sig: &[KSort],
        prefix: &str,
        args: &[String],
        suffix: &str,
    ) -> String {
        let mut head = entry.to_owned();
        let vars = args.join(", ");
        for i in 0..args.len() {
            if i != 0 && i % 10 == 0 {
                let next = format!("Args'{}", self.fresh());
                self.sym(&next, sig);
                self.eq(&format!(
                    "{head}({prefix}{vars}{suffix}) => {next}({prefix}{vars}{suffix}) @20"
                ));
                head = next;
            }
            let mut lhs = args.to_vec();
            "Abr(x)".clone_into(&mut lhs[i]);
            self.eq(&format!(
                "{head}({prefix}{}{suffix}) => Abr(x) @{}",
                lhs.join(", "),
                10 + i % 10
            ));
        }
        head
    }

    /// Record a generator error.
    pub fn fail(&mut self, msg: String) {
        if self.err.is_none() {
            self.err = Some(msg);
        }
    }

    /// Internal variables threaded through every helper.
    #[must_use]
    pub fn internals(cx: &Cx) -> Vec<(String, KSort)> {
        let mut v = vec![("h".to_owned(), KSort::Val), ("d".to_owned(), KSort::Int)];
        if cx.self_fn.is_some() {
            v.push(("ms".to_owned(), KSort::Int));
        }
        v
    }

    /// Captured user names: in scope, mentioned, not excluded.
    #[must_use]
    pub fn caps(cx: &Cx, mentioned: &BTreeSet<String>, exclude: &[&str]) -> Vec<String> {
        cx.scope
            .iter()
            .filter(|n| mentioned.contains(*n) && !exclude.contains(&n.as_str()))
            .cloned()
            .collect()
    }

    /// Sorts of `caps` followed by internals.
    #[must_use]
    pub fn tail_sorts(caps: &[String], cx: &Cx) -> Vec<KSort> {
        let mut v = vec![KSort::Val; caps.len()];
        v.extend(Self::internals(cx).into_iter().map(|(_, s)| s));
        v
    }

    /// DSL variables of `caps` followed by internals.
    #[must_use]
    pub fn tail_vars(caps: &[String], cx: &Cx) -> String {
        let mut v: Vec<String> = caps.iter().map(|c| uv(c)).collect();
        v.extend(Self::internals(cx).into_iter().map(|(n, _)| n));
        v.join(", ")
    }

    fn is_adt(&self, n: &str) -> bool {
        self.adt_names.contains(n)
    }

    fn needs_co(ty: &TypeExpr) -> bool {
        match ty {
            TypeExpr::U8
            | TypeExpr::U16
            | TypeExpr::U32
            | TypeExpr::U64
            | TypeExpr::I64
            | TypeExpr::U256
            | TypeExpr::Int => true,
            TypeExpr::Option(t) | TypeExpr::List(t) => Self::needs_co(t),
            TypeExpr::Result(a, b) | TypeExpr::Tuple(a, b, ..) => {
                Self::needs_co(a) || Self::needs_co(b)
            }
            TypeExpr::Named(..)
            | TypeExpr::Unit
            | TypeExpr::Bool
            | TypeExpr::F32
            | TypeExpr::F64
            | TypeExpr::Str
            | TypeExpr::Bytes
            | TypeExpr::Trace(_)
            | TypeExpr::Map(..)
            | TypeExpr::Set(_)
            | TypeExpr::Pool(_)
            | TypeExpr::ConstNat(_)
            | TypeExpr::MachineStates(..) => false,
        }
    }

    fn ty_term(ty: &TypeExpr) -> String {
        match ty {
            TypeExpr::U8 => "TyW(0)".to_owned(),
            TypeExpr::U16 => "TyW(1)".to_owned(),
            TypeExpr::U32 => "TyW(2)".to_owned(),
            TypeExpr::U64 => "TyW(3)".to_owned(),
            TypeExpr::I64 => "TyW(4)".to_owned(),
            TypeExpr::U256 => "TyU256()".to_owned(),
            TypeExpr::Int => "TyInt()".to_owned(),
            TypeExpr::Option(t) => format!("TyO({})", Self::ty_term(t)),
            TypeExpr::List(t) => format!("TyL({})", Self::ty_term(t)),
            TypeExpr::Result(a, b) => format!("TyR({}, {})", Self::ty_term(a), Self::ty_term(b)),
            TypeExpr::Tuple(a, b, ..) => format!("TyT({}, {})", Self::ty_term(a), Self::ty_term(b)),
            _ => "TyX()".to_owned(),
        }
    }

    /// `coerce_type(ty, v)` as a DSL term (identity when the type can never hold an integer).
    #[must_use]
    pub fn co(&self, ty: &TypeExpr, v: &str) -> String {
        if Self::needs_co(ty) {
            format!("Co({}, {v})", Self::ty_term(ty))
        } else {
            v.to_owned()
        }
    }

    pub(crate) fn sym_name(kind: &str, name: &str) -> String {
        format!("{kind}'{}", esc(name))
    }

    pub(crate) fn fn_sym(name: &str) -> String {
        Self::sym_name("F", name)
    }

    pub(crate) fn const_term(&self, name: &str, cx: &Cx) -> Option<String> {
        let idx = *self.const_idx.get(name)?;
        if cx.const_limit.is_some_and(|lim| idx >= lim) {
            return None;
        }
        Some(format!("{}()", Self::sym_name("Const", name)))
    }

    // ---------------------------------------------------------------- expressions

    /// Lower an expression.
    pub fn ex(&mut self, e: &Expr, cx: &Cx) -> String {
        match e {
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } => return self.if_expr(cond, then_br, else_br, cx),
            Expr::Assert { cond, rest, .. } => return self.assert_expr(cond, rest.as_deref(), cx),
            Expr::Call {
                callee,
                target,
                args,
                ..
            } => return self.call(callee, target, args, cx),
            Expr::Let {
                pat,
                ty,
                value,
                body,
                ..
            } => return self.let_expr(pat, ty.as_deref(), value, body, cx),
            Expr::Match {
                scrutinee, arms, ..
            } => return self.match_expr(scrutinee, arms, cx),
            _ => {}
        }
        let nt = cx.non_tail();
        let cx = &nt;
        match e {
            Expr::Unconstrained(_) => rf("unconstrained"),
            Expr::Unit(_) => "VUnit()".to_owned(),
            Expr::Int(n, _) => Self::number(e, n),
            Expr::BigInt(n, _) => Self::number(e, n),
            Expr::Float(kayo_lang_core::lang::core_ir::FloatWidth::F32, bits, _) => format!("VF32({bits})"),
            Expr::Float(kayo_lang_core::lang::core_ir::FloatWidth::F64, bits, _) => format!("VF64({bits})"),
            Expr::Bool(b, _) => format!("VBool({b})"),
            Expr::Str(s, _) => format!("VStr({})", lit_str(s)),
            Expr::Var(x, _) => self.var(x, cx),
            Expr::Const(x, _) => self.const_term(x, cx).unwrap_or_else(|| "Unbound()".into()),
            Expr::ConstParam { .. } => rf("unbound-const-param"),
            Expr::Coerce { value, ns, op, .. } => self.qual_call(
                ns,
                op,
                None,
                Some(std::slice::from_ref(value.as_ref())),
                true,
                cx,
            ),
            Expr::Tuple(a, b, _) => {
                let (a, b) = (self.ex(a, cx), self.ex(b, cx));
                format!("WTuple({a}, {b})")
            }
            Expr::Some(a, _) => format!("WSome({})", self.ex(a, cx)),
            Expr::None(_) => "VNone()".to_owned(),
            Expr::Ok(a, _) => format!("WOk({})", self.ex(a, cx)),
            Expr::Err(a, _) => format!("WErr({})", self.ex(a, cx)),
            Expr::List(es, _) => {
                if es.is_empty() {
                    "VList(LNil())".to_owned()
                } else {
                    let items: Vec<String> = es.iter().map(|x| self.ex(x, cx)).collect();
                    format!("WVList({})", wl(&items))
                }
            }
            Expr::ListCons { head, tail, .. } => {
                let (h, t) = (self.ex(head, cx), self.ex(tail, cx));
                format!("WCons({h}, {t})")
            }
            Expr::Try(a, _, _) => {
                format!("{}({})", try_symbol(cx.prop_target()), self.ex(a, cx))
            }
            Expr::Unary { op, expr, .. } => {
                let f = match op {
                    UnOp::Not => "UNot",
                    UnOp::Neg => "UNeg",
                };
                format!("{f}({})", self.ex(expr, cx))
            }
            Expr::Binary { op, lhs, rhs, .. } => self.binary(*op, lhs, rhs, cx),
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } => self.if_expr(cond, then_br, else_br, cx),
            Expr::Assert { cond, rest, .. } => self.assert_expr(cond, rest.as_deref(), cx),
            Expr::QualCall { target, args, .. }
                if let Some(code) = kayo_lang_core::lang::resolve::undef_refusal(target) =>
            {
                let refusal = rf(&code);
                let items: Vec<String> = args.iter().flatten().map(|a| self.ex(a, cx)).collect();
                if items.is_empty() {
                    refusal
                } else {
                    format!("Seq({}, {refusal})", wl(&items))
                }
            }
            Expr::QualCall {
                ns,
                op,
                builtin,
                target,
                args,
                ..
            } => self.qual_call(
                ns,
                op,
                Some(target),
                args.as_deref(),
                builtin
                    .and_then(kayo_lang_core::lang::core_ir::BuiltinOp::width)
                    .is_some(),
                cx,
            ),
            Expr::Call {
                callee,
                target,
                args,
                ..
            } => self.call(callee, target, args, cx),
            Expr::Field { base, field, .. } => {
                if field == "last"
                    && let Expr::MachineRun { .. } = base.as_ref()
                {
                    return self.machine_run_expr(base, true, cx);
                }
                format!("Field({}, {})", self.ex(base, cx), lit_str(field))
            }
            Expr::CtorStruct {
                enum_name,
                variant,
                fields,
                ..
            } => self.ctor_struct(enum_name, variant, fields, cx),
            Expr::StructLit {
                name, base, fields, ..
            } => self.struct_lit(name, base.as_deref(), fields, cx),
            Expr::Let {
                pat,
                ty,
                value,
                body,
                ..
            } => self.let_expr(pat, ty.as_deref(), value, body, cx),
            Expr::Match {
                scrutinee, arms, ..
            } => self.match_expr(scrutinee, arms, cx),
            Expr::IsPat { expr, pat, .. } => self.is_pat(expr, pat, cx),
            Expr::ListFold {
                list,
                init,
                acc_var,
                elem_var,
                body,
                ..
            } => self.fold(list, init, acc_var, elem_var, body, cx),
            Expr::Quantifier {
                universal: true,
                var,
                list_id,
                pred,
                ..
            } => self.quantifier(true, var, list_id, pred, cx),
            Expr::Quantifier {
                universal: false,
                var,
                list_id,
                pred,
                ..
            } => self.quantifier(false, var, list_id, pred, cx),
            Expr::TemporalMatch {
                trace,
                s1,
                mid,
                s2,
                clauses,
                then_br,
                else_br,
                ..
            } => self.temporal(trace, s1, mid, s2, clauses, then_br, else_br, cx),
            Expr::MachineInit { .. } | Expr::MachineRun { .. } => {
                self.machine_run_expr(e, false, cx)
            }
            Expr::MethodCall { .. } => self.method_call_expr(e, cx),
        }
    }

    pub(crate) fn var(&self, x: &str, cx: &Cx) -> String {
        if cx.has(x) {
            uv(x)
        } else if let Some(c) = self.const_term(x, cx) {
            c
        } else {
            "Unbound()".to_owned()
        }
    }

    /// Emit a strictly-evaluated one-scrutinee branch helper and return its call.
    ///
    /// `cases` are `(lhs, rhs)` pairs over scrutinee variable patterns; `rhs` may reference
    /// `caps` and the internals. `fallback` is the owise right-hand side (over `s`).
    pub fn branch(
        &mut self,
        tag: &str,
        scrut: &str,
        cases: &[(String, String)],
        fallback: &str,
        caps: &[String],
        cx: &Cx,
    ) -> String {
        let name = format!("{tag}'{}", self.fresh());
        let mut sorts = vec![KSort::Val];
        sorts.extend(Self::tail_sorts(caps, cx));
        self.sym(&name, &sorts);
        let tail = Self::tail_vars(caps, cx);
        self.eq(&format!("{name}(Abr(x), {tail}) => Abr(x) @10"));
        for (i, (l, r)) in cases.iter().enumerate() {
            self.eq(&format!("{name}({l}, {tail}) => {r} @{}", 20 + i));
        }
        self.eq(&format!("{name}(s, {tail}) => {fallback} @owise"));
        format!("{name}({scrut}, {tail})")
    }

    pub(crate) fn mention_set(es: &[&Expr]) -> BTreeSet<String> {
        let mut m = BTreeSet::new();
        for e in es {
            walk_mentions(e, &mut m);
        }
        m
    }

    // Tag literals before they enter generic containers. Waiting for a
    // subsequent arithmetic operand loses the width after a projection.
    fn number(e: &Expr, n: impl std::fmt::Display) -> String {
        use kayo_lang_core::lang::core_ir::IntWidth;
        let width = IntWidth::from_type(&e.ty().repr().unwrap_or(TypeExpr::Int));
        if width == IntWidth::U256 {
            format!("VU256({n})")
        } else {
            format!("VInt({}, {n})", width as u8)
        }
    }

    // Preserve the literal form of certified equations when the enclosing
    // operation already supplies the tag (a tape write, numeric call, or right operand).
    pub(super) fn contextual_operand(&mut self, e: &Expr, cx: &Cx) -> String {
        match e {
            Expr::Int(n, _) => format!("VInt(6, {n})"),
            _ => self.ex(e, cx),
        }
    }

    fn binary(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr, cx: &Cx) -> String {
        let l = self.ex(lhs, cx);
        match op {
            BinOp::And | BinOp::Or | BinOp::Implies => {
                let caps = Self::caps(cx, &Self::mention_set(&[rhs]), &[]);
                let r = self.ex(rhs, cx);
                let (cases, code) = match op {
                    BinOp::And => (
                        vec![
                            ("VBool(false)".to_owned(), "VBool(false)".to_owned()),
                            ("VBool(true)".to_owned(), r),
                        ],
                        "and-non-bool",
                    ),
                    BinOp::Or => (
                        vec![
                            ("VBool(true)".to_owned(), "VBool(true)".to_owned()),
                            ("VBool(false)".to_owned(), r),
                        ],
                        "or-non-bool",
                    ),
                    _ => (
                        vec![
                            ("VBool(false)".to_owned(), "VBool(true)".to_owned()),
                            ("VBool(true)".to_owned(), r),
                        ],
                        "implies-non-bool",
                    ),
                };
                self.branch("SC", &l, &cases, &rf(code), &caps, cx)
            }
            _ => {
                let r = self.contextual_operand(rhs, cx);
                format!("{}({l}, {r})", binop_fn(op))
            }
        }
    }

    fn if_expr(&mut self, cond: &Expr, t: &Expr, e: &Expr, cx: &Cx) -> String {
        let c = self.ex(cond, &cx.non_tail());
        let caps = Self::caps(cx, &Self::mention_set(&[t, e]), &[]);
        let tt = self.ex(t, cx);
        let ee = self.ex(e, cx);
        self.branch(
            "If",
            &c,
            &[
                ("VBool(true)".to_owned(), tt),
                ("VBool(false)".to_owned(), ee),
            ],
            &rf("if-non-bool"),
            &caps,
            cx,
        )
    }

    fn assert_expr(&mut self, cond: &Expr, rest: Option<&Expr>, cx: &Cx) -> String {
        let c = self.ex(cond, &cx.non_tail());
        let (caps, r) = match rest {
            Some(r) => (
                Self::caps(cx, &Self::mention_set(&[r]), &[]),
                self.ex(r, &cx.non_tail()),
            ),
            None => (Vec::new(), "VUnit()".to_owned()),
        };
        self.branch(
            "As",
            &c,
            &[
                ("VBool(true)".to_owned(), r),
                ("VBool(false)".to_owned(), rf("assertion-failed")),
            ],
            &rf("assert-non-bool"),
            &caps,
            cx,
        )
    }

    fn plain_ctor(&self, ns: &str, op: &str) -> bool {
        let ctor_ns = self.ctor_enum(ns);
        if self
            .core
            .enums
            .iter()
            .any(|e| e.name == ctor_ns && e.variants.iter().any(|v| v.name == op))
            || self
                .core
                .machines
                .iter()
                .any(|m| m.name == ctor_ns && m.states.iter().any(|v| v.name == op))
        {
            return true;
        }
        !STDLIB_NS.contains(&ns) && !self.is_hook(ns, op)
    }

    fn is_hook(&self, ns: &str, op: &str) -> bool {
        self.hook_ns.contains(ns) || self.hook_pairs.contains(&(ns.to_owned(), op.to_owned()))
    }

    fn qual_call(
        &mut self,
        ns: &str,
        op: &str,
        target: Option<&QualTarget>,
        args: Option<&[Expr]>,
        numeric: bool,
        cx: &Cx,
    ) -> String {
        let is_ctor = match target {
            Some(QualTarget::Ctor { .. }) => true,
            Some(QualTarget::Builtin(_) | QualTarget::Hook { .. }) => false,
            None => !numeric && self.plain_ctor(ns, op),
        };
        if args.is_none() && !is_ctor {
            return rf("unknown-qual-call");
        }
        let args = args.unwrap_or_default();
        let items: Vec<String> = args
            .iter()
            .map(|a| {
                if numeric {
                    self.contextual_operand(a, cx)
                } else {
                    self.ex(a, cx)
                }
            })
            .collect();
        if is_ctor {
            let (enum_name, variant) = match target {
                Some(QualTarget::Ctor {
                    enum_name, variant, ..
                }) => (enum_name.as_str(), variant.as_str()),
                _ => (ns, op),
            };
            let en = lit_str(self.ctor_enum(enum_name));
            if items.is_empty() {
                return format!("VCtor({en}, {}, LNil())", lit_str(variant));
            }
            return format!("WCtor({en}, {}, {})", lit_str(variant), wl(&items));
        }
        if let Some(QualTarget::Builtin(builtin_op)) = target {
            return self.lower_builtin(*builtin_op, ns, op, &items);
        }
        let sym = super::prelude::qc_symbol(ns, op);
        if self.u.has(&sym) {
            return format!("{sym}({}, h)", wl(&items));
        }
        format!("QC({}, {}, {}, h)", lit_str(ns), lit_str(op), wl(&items))
    }

    fn lower_builtin(
        &mut self,
        op: BuiltinOp,
        ns: &str,
        op_name: &str,
        items: &[String],
    ) -> String {
        match op {
            BuiltinOp::MapEmpty
            | BuiltinOp::MapInsert
            | BuiltinOp::MapGet
            | BuiltinOp::MapGetOr
            | BuiltinOp::MapContains
            | BuiltinOp::MapRemove
            | BuiltinOp::MapEntries
            | BuiltinOp::SetEmpty
            | BuiltinOp::SetInsert
            | BuiltinOp::SetContains
            | BuiltinOp::ListLen
            | BuiltinOp::ListPush
            | BuiltinOp::ListGet
            | BuiltinOp::ListGetOr
            | BuiltinOp::ListSet
            | BuiltinOp::ListTake
            | BuiltinOp::ListDrop
            | BuiltinOp::ListReverse
            | BuiltinOp::ListConcat
            | BuiltinOp::StrLen
            | BuiltinOp::StrConcat
            | BuiltinOp::StrStartsWith
            | BuiltinOp::StrEndsWith
            | BuiltinOp::StrStripPrefix
            | BuiltinOp::StrStripSuffix
            | BuiltinOp::StrSlice
            | BuiltinOp::StrByteAt
            | BuiltinOp::StrUnescapeLit
            | BuiltinOp::BytesEmpty
            | BuiltinOp::BytesFromU8
            | BuiltinOp::BytesFromList
            | BuiltinOp::BytesZeros
            | BuiltinOp::BytesLen
            | BuiltinOp::BytesGet
            | BuiltinOp::BytesGetOr
            | BuiltinOp::BytesSlice
            | BuiltinOp::BytesConcat
            | BuiltinOp::BytesToU256Be
            | BuiltinOp::BytesFromU256Be
            | BuiltinOp::U256ToHex
            | BuiltinOp::U256FromHex
            | BuiltinOp::IntWrappingAdd(_)
            | BuiltinOp::IntWrappingSub(_)
            | BuiltinOp::IntWrappingMul(_)
            | BuiltinOp::IntCheckedAdd(_)
            | BuiltinOp::IntCheckedSub(_)
            | BuiltinOp::IntCheckedMul(_)
            | BuiltinOp::IntCheckedDiv(_)
            | BuiltinOp::IntCheckedRem(_)
            | BuiltinOp::IntTruncDiv(_)
            | BuiltinOp::IntTruncRem(_)
            | BuiltinOp::IntSaturatingAdd(_)
            | BuiltinOp::IntSaturatingSub(_)
            | BuiltinOp::IntSaturatingMul(_)
            | BuiltinOp::IntToStr(_)
            | BuiltinOp::IntCast(_, _)
            | BuiltinOp::IntClz(_)
            | BuiltinOp::IntCtz(_)
            | BuiltinOp::IntPopcnt(_)
            | BuiltinOp::IntRotl(_)
            | BuiltinOp::IntRotr(_)
            | BuiltinOp::IntLtS(_)
            | BuiltinOp::IntLeS(_)
            | BuiltinOp::IntGtS(_)
            | BuiltinOp::IntGeS(_)
            | BuiltinOp::IntDivS(_)
            | BuiltinOp::IntRemS(_)
            | BuiltinOp::IntCheckedDivS(_)
            | BuiltinOp::IntCheckedRemS(_)
            | BuiltinOp::IntShrSMasked(_)
            | BuiltinOp::IntShrSSat(_)
            | BuiltinOp::IntSext(_) => {
                let sym = super::prelude::qc_symbol(ns, op_name);
                if self.u.has(&sym) {
                    format!("{sym}({}, h)", wl(items))
                } else {
                    self.fail(format!(
                        "builtin `{ns}::{op_name}` ({op:?}) has no equation in KAYO-PRELUDE"
                    ));
                    format!("Seq({}, {})", wl(items), rf("unsupported-builtin"))
                }
            }
            BuiltinOp::FloatFromBits(_)
            | BuiltinOp::FloatToBits(_)
            | BuiltinOp::FloatIsNaN(_)
            | BuiltinOp::FloatIsInfinite(_)
            | BuiltinOp::FloatNeg(_)
            | BuiltinOp::FloatAbs(_)
            | BuiltinOp::FloatAdd(_)
            | BuiltinOp::FloatSub(_)
            | BuiltinOp::FloatMul(_)
            | BuiltinOp::FloatDiv(_)
            | BuiltinOp::FloatRem(_)
            | BuiltinOp::FloatSqrt(_)
            | BuiltinOp::FloatIeeeEq(_)
            | BuiltinOp::FloatIeeeLt(_)
            | BuiltinOp::FloatIeeeLe(_)
            | BuiltinOp::FloatIeeeGt(_)
            | BuiltinOp::FloatIeeeGe(_)
            | BuiltinOp::FloatCast(_, _) => {
                format!("QC({}, {}, {}, h)", lit_str(ns), lit_str(op_name), wl(items))
            }
            BuiltinOp::SpanOf
            | BuiltinOp::SyntaxArenaRoot
            | BuiltinOp::SyntaxArenaNodeCount
            | BuiltinOp::SyntaxArenaNodeKind
            | BuiltinOp::SyntaxArenaNodeIsLeaf
            | BuiltinOp::SyntaxArenaNodeSpan
            | BuiltinOp::SyntaxArenaChildren
            | BuiltinOp::SyntaxArenaChildCount
            | BuiltinOp::SyntaxArenaChildAt
            | BuiltinOp::SyntaxArenaLeafText
            | BuiltinOp::SyntaxArenaSource => {
                self.fail(format!(
                    "builtin `{ns}::{op_name}` ({op:?}) is unsupported by SymbolicBackend"
                ));
                format!("Seq({}, {})", wl(items), rf("unsupported-builtin"))
            }
        }
    }

    fn call(
        &mut self,
        callee: &str,
        target: &kayo_lang_core::lang::core_ir::CalleeTarget,
        args: &[Expr],
        cx: &Cx,
    ) -> String {
        use kayo_lang_core::lang::core_ir::CalleeTarget;
        let arg_cx = cx.non_tail();
        let items: Vec<String> = args.iter().map(|a| self.ex(a, &arg_cx)).collect();
        match target {
            CalleeTarget::Grammar { grammar, op } => {
                self.grammar_target_call(grammar, *op, callee, &items)
            }
            CalleeTarget::Fn(_) | CalleeTarget::Mapping { .. } => {
                if let Some(f) = self.core.fns.iter().find(|f| f.name == callee) {
                    let mut a = items;
                    a.resize(f.params.len(), "Unbound()".to_owned());
                    let with_ms =
                        cx.self_fn.as_deref() == Some(f.measure_owner()) && f.decreases.is_some();
                    let sym = if with_ms {
                        Self::sym_name("FR", callee)
                    } else {
                        Self::fn_sym(callee)
                    };
                    let depth_arg = if cx.tail_self.as_deref() == Some(callee) {
                        "d".to_owned()
                    } else {
                        "IntAdd(d, 1)".to_owned()
                    };
                    let mut parts = vec!["h".to_owned(), depth_arg];
                    if with_ms {
                        parts.push("ms".to_owned());
                    }
                    parts.extend(a);
                    return format!("{sym}({})", parts.join(", "));
                }
                format!("Seq({}, {})", wl(&items), rf("unknown-fn"))
            }
            CalleeTarget::Query(_) => {
                if let Some(q) = self.core.queries.iter().find(|q| q.name == callee) {
                    if cx.mode != 2 {
                        return format!("Seq({}, {})", wl(&items), rf("query-in-where"));
                    }
                    let mut a = items;
                    a.resize(q.params.len(), "Unbound()".to_owned());
                    let mut parts = vec!["h".to_owned(), "d".to_owned()];
                    parts.extend(a);
                    return format!("{}({})", Self::sym_name("Q", callee), parts.join(", "));
                }
                format!("Seq({}, {})", wl(&items), rf("unknown-fn"))
            }
            CalleeTarget::Law(_) => {
                if self.core.laws.iter().any(|l| l.name == callee) {
                    if cx.mode != 2 {
                        return format!("Seq({}, {})", wl(&items), rf("unknown-fn"));
                    }
                    return format!("{}(h, d, {})", Self::sym_name("Law", callee), wl(&items));
                }
                format!("Seq({}, {})", wl(&items), rf("unknown-fn"))
            }
            CalleeTarget::Builtin(op) => {
                self.fail(format!(
                    "unqualified intrinsic `{callee}` ({op:?}) is unsupported by SymbolicBackend"
                ));
                format!("Seq({}, {})", wl(&items), rf("unsupported-builtin"))
            }
        }
    }

    /// Lower field initialisers in source order into a per-site builder.
    pub(crate) fn build_fields(
        &mut self,
        tag: &str,
        base: Option<&str>,
        fields: &[(String, Expr)],
        decl: Option<&Vec<(String, TypeExpr)>>,
        finish: &dyn Fn(&str) -> String,
        cx: &Cx,
    ) -> String {
        let name = format!("{tag}'{}", self.fresh());
        let mut args = Vec::new();
        if let Some(b) = base {
            args.push(format!("SBase({b})"));
        }
        for (k, e) in fields {
            let v = self.ex(e, cx);
            let ty = decl.and_then(|d| d.iter().find(|(n, _)| n == k).map(|(_, t)| t));
            args.push(match ty {
                Some(t) => self.co(t, &v),
                None => v,
            });
        }
        let n = args.len();
        let sig = vec![KSort::Val; n];
        self.sym(&name, &sig);
        let vars: Vec<String> = (0..n).map(|i| format!("a{i}")).collect();
        let ready = self.strict_args(&name, &sig, "", &vars, "");
        let mut lhs = vars.clone();
        let off = usize::from(base.is_some());
        let mut keyed: BTreeMap<String, String> = BTreeMap::new();
        for (i, (k, _)) in fields.iter().enumerate() {
            keyed.insert(k.clone(), vars[i + off].clone());
        }
        let chain = if base.is_some() {
            "VStruct(sn, bm)".clone_into(&mut lhs[0]);
            let mut c = "bm".to_owned();
            for (i, (k, _)) in fields.iter().enumerate() {
                c = format!("FPut({c}, {}, {})", lit_str(k), vars[i + off]);
            }
            c
        } else {
            let mut c = "FNil()".to_owned();
            for (k, v) in keyed.iter().rev() {
                c = format!("FCons({}, {v}, {c})", lit_str(k));
            }
            c
        };
        self.eq(&format!(
            "{ready}({}) => {} @20",
            lhs.join(", "),
            finish(&chain)
        ));
        if n == 0 {
            return finish(&chain);
        }
        format!("{name}({})", args.join(", "))
    }

    pub(crate) fn ctor_struct(
        &mut self,
        e: &str,
        v: &str,
        fields: &[(String, Expr)],
        cx: &Cx,
    ) -> String {
        let decl = self
            .variant_fields
            .get(&(e.to_owned(), v.to_owned()))
            .cloned();
        let (el, vl) = (lit_str(self.ctor_enum(e)), lit_str(v));
        self.build_fields(
            "CS",
            None,
            fields,
            decl.as_ref(),
            &|c| format!("VCtorS({el}, {vl}, {c})"),
            cx,
        )
    }

    fn struct_lit(
        &mut self,
        name: &str,
        base: Option<&Expr>,
        fields: &[(String, Expr)],
        cx: &Cx,
    ) -> String {
        let decl = self.struct_types.get(name).cloned();
        let b = base.map(|b| self.ex(b, cx));
        let nl = lit_str(name);
        self.build_fields(
            "SL",
            b.as_deref(),
            fields,
            decl.as_ref(),
            &|c| format!("VStruct({nl}, {c})"),
            cx,
        )
    }

    // ---------------------------------------------------------------- patterns

    pub(crate) fn fresh_var(&mut self, st: &mut Alt, prefix: &str, sort: KSort) -> String {
        let v = format!("{prefix}{}", self.fresh());
        st.vars.push((v.clone(), sort));
        v
    }

    pub(crate) fn bind_term(x: &str, term: &str, mut st: Alt, outer: &BTreeSet<String>) -> Alt {
        if outer.contains(x) {
            st.eqs.push((term.to_owned(), uv(x)));
        } else if let Some(prev) = st.bound(x).cloned() {
            st.eqs.push((term.to_owned(), prev));
        } else {
            st.binds.push((x.to_owned(), term.to_owned()));
        }
        st
    }

    /// Guards and binders of `bits!` fields over the non-negative carrier integer `n`.
    fn bits_fields(bfs: &[BitField], n: &str, mut st: Alt, outer: &BTreeSet<String>) -> Alt {
        use kayo_lang_core::lang::core_ir::IntWidth;
        use kayo_lang_core::lang::u256::KayoU256;
        let total: u32 = bfs
            .iter()
            .map(|b| match b {
                BitField::Lit { width, .. } | BitField::Var { width, .. } => *width,
            })
            .sum();
        let mut rem = total;
        for bf in bfs {
            let (BitField::Lit { width, .. } | BitField::Var { width, .. }) = bf;
            rem = rem.saturating_sub(*width);
            let ext = if *width >= 256 {
                format!("IntShr({n}, {rem})")
            } else {
                let mask = KayoU256::ONE.shl(*width).wrapping_sub(KayoU256::ONE);
                format!("IntAnd(IntShr({n}, {rem}), {})", mask.to_dec_string())
            };
            match bf {
                BitField::Lit { value, .. } => {
                    st.guards.push(format!("IntEq({ext}, {value})"));
                }
                BitField::Var { name, .. } => {
                    let term = match IntWidth::for_bit_width(*width) {
                        IntWidth::U8 => format!("VInt(0, {ext})"),
                        IntWidth::U16 => format!("VInt(1, {ext})"),
                        IntWidth::U32 => format!("VInt(2, {ext})"),
                        IntWidth::U64 => format!("VInt(3, {ext})"),
                        IntWidth::I64 => format!("VInt(4, {ext})"),
                        IntWidth::U256 => format!("VU256({ext})"),
                        IntWidth::Int => format!("VInt(6, {ext})"),
                    };
                    st = Self::bind_term(name, &term, st, outer);
                }
            }
        }
        st
    }

    fn check_alts_budget(&mut self, len: usize) {
        if len > MAX_ALTS && self.err.is_none() {
            self.err = Some(format!(
                "pattern-expansion-limit-exceeded: expanded {len} alternatives (max {MAX_ALTS})"
            ));
        }
    }

    /// Compile pattern `p` against one scrutinee position, threading `st`.
    pub fn pat(&mut self, p: &Pat, st: Alt, outer: &BTreeSet<String>) -> Vec<(Alt, String)> {
        let out = match p {
            Pat::Wild => {
                let mut st = st;
                let v = self.fresh_var(&mut st, "p", KSort::Val);
                vec![(st, v)]
            }
            Pat::Int(n) => {
                let mut a = st.clone();
                let w = self.fresh_var(&mut a, "w", KSort::Int);
                let mut v = vec![(a, format!("VInt({w}, {n})"))];
                if *n >= 0 {
                    v.push((st, format!("VU256({n})")));
                }
                v
            }
            Pat::BigZ(n) => {
                let mut a = st;
                let w = self.fresh_var(&mut a, "w", KSort::Int);
                vec![(a, format!("VInt({w}, {n})"))]
            }
            Pat::U256(n) => vec![(st, format!("VU256({})", n.to_dec_string()))],
            Pat::Bool(b) => vec![(st, format!("VBool({b})"))],
            Pat::Float(kayo_lang_core::lang::core_ir::FloatWidth::F32, bits) => {
                vec![(st, format!("VF32({bits})"))]
            }
            Pat::Float(kayo_lang_core::lang::core_ir::FloatWidth::F64, bits) => {
                vec![(st, format!("VF64({bits})"))]
            }
            Pat::Str(s) => vec![(st, format!("VStr({})", lit_str(s)))],
            Pat::None => vec![(st, "VNone()".to_owned())],
            Pat::Bind(x) | Pat::EqVar(x) => {
                let mut st = st;
                let v = self.fresh_var(&mut st, "p", KSort::Val);
                if matches!(p, Pat::EqVar(_)) {
                    let prev = st.bound(x).cloned().unwrap_or_else(|| uv(x));
                    st.eqs.push((v.clone(), prev));
                } else {
                    st.binds.push((x.name_hint.clone(), v.clone()));
                }
                vec![(st, v)]
            }
            Pat::At(x, q) => self
                .pat(q, st, outer)
                .into_iter()
                .map(|(s, t)| (Self::bind_term(x, &t, s, outer), t))
                .collect(),
            Pat::Or(a, b) => {
                let mut v = self.pat(a, st.clone(), outer);
                v.extend(self.pat(b, st, outer));
                v
            }
            Pat::Some(q) => self.wrap1(q, st, outer, "VSome"),
            Pat::Ok(q) => self.wrap1(q, st, outer, "VOk"),
            Pat::Err(q) => self.wrap1(q, st, outer, "VErr"),
            Pat::Tuple(a, b) => {
                let mut out = Vec::new();
                for (s1, t1) in self.pat(a, st, outer) {
                    for (s2, t2) in self.pat(b, s1, outer) {
                        out.push((s2, format!("VTuple({t1}, {t2})")));
                    }
                }
                out
            }
            Pat::Ctor {
                enum_name,
                variant,
                args,
                ..
            } => {
                let mut acc: Vec<(Alt, Vec<String>)> = vec![(st, Vec::new())];
                for a in args {
                    let mut next = Vec::new();
                    for (s, ts) in acc {
                        for (s2, t) in self.pat(a, s, outer) {
                            let mut ts2 = ts.clone();
                            ts2.push(t);
                            next.push((s2, ts2));
                        }
                    }
                    next.truncate(MAX_ALTS);
                    acc = next;
                }
                let (el, vl) = (lit_str(self.ctor_enum(enum_name)), lit_str(variant));
                acc.into_iter()
                    .map(|(s, ts)| (s, format!("VCtor({el}, {vl}, {})", lcons(&ts))))
                    .collect()
            }
            Pat::CtorStruct {
                enum_name,
                variant,
                fields,
                ..
            } => {
                let decl: Option<Vec<String>> = self
                    .variant_fields
                    .get(&(enum_name.clone(), variant.clone()))
                    .map(|fs| {
                        let mut n: Vec<String> = fs.iter().map(|(k, _)| k.clone()).collect();
                        n.sort();
                        n.dedup();
                        n
                    });
                let Some(keys) = decl else {
                    return Vec::new();
                };
                let (el, vl) = (lit_str(self.ctor_enum(enum_name)), lit_str(variant));
                self.field_pats(fields, &keys, st, outer)
                    .into_iter()
                    .map(|(s, c)| (s, format!("VCtorS({el}, {vl}, {c})")))
                    .collect()
            }
            Pat::Struct { name, fields, .. } => {
                let mut cands: Vec<(Option<String>, Vec<String>)> = Vec::new();
                if let Some(n) = name {
                    if let Some(keys) = self.struct_fields.get(n) {
                        cands.push((Some(n.clone()), keys.clone()));
                    }
                } else {
                    {
                        let mut seen = BTreeSet::new();
                        let wanted: Vec<&String> = fields
                            .iter()
                            .filter_map(|f| match f {
                                FieldPat::Named(k, _) => Some(k),
                                FieldPat::Shorthand(k) => Some(&k.name_hint),
                                FieldPat::Rest => None,
                            })
                            .collect();
                        let mut shapes: Vec<Vec<String>> =
                            self.struct_fields.values().cloned().collect();
                        for m in &self.core.machines {
                            let mut keys: Vec<String> =
                                m.tapes.iter().map(|t| t.name.clone()).collect();
                            keys.sort();
                            keys.dedup();
                            shapes.push(keys);
                        }
                        for keys in shapes {
                            if wanted.iter().all(|w| keys.contains(w)) && seen.insert(keys.clone())
                            {
                                cands.push((None, keys));
                            }
                        }
                    }
                }
                let mut out = Vec::new();
                for (n, keys) in cands {
                    for (mut s, c) in self.field_pats(fields, &keys, st.clone(), outer) {
                        let head = if let Some(n) = &n {
                            lit_str(n)
                        } else {
                            let v = format!("sn{}", self.fresh());
                            s.vars.push((v.clone(), KSort::Str));
                            v
                        };
                        out.push((s, format!("VStruct({head}, {c})")));
                    }
                }
                out
            }
            Pat::Bits(bfs) => {
                let mut fixed = st.clone();
                let w = self.fresh_var(&mut fixed, "w", KSort::Int);
                let n = self.fresh_var(&mut fixed, "n", KSort::Int);
                fixed.guards.push(format!("IntGe({n}, 0)"));
                fixed.guards.push(format!("IntNe({w}, 6)"));
                let fixed = Self::bits_fields(bfs, &n, fixed, outer);
                let mut neg_i64 = st.clone();
                let ni = self.fresh_var(&mut neg_i64, "n", KSort::Int);
                neg_i64.guards.push(format!("IntLt({ni}, 0)"));
                let twos = format!("IntAdd({ni}, 18446744073709551616)");
                let neg_i64 = Self::bits_fields(bfs, &twos, neg_i64, outer);
                let mut wide = st;
                let u = self.fresh_var(&mut wide, "n", KSort::Int);
                let wide = Self::bits_fields(bfs, &u, wide, outer);
                vec![
                    (fixed, format!("VInt({w}, {n})")),
                    (neg_i64, format!("VInt(4, {ni})")),
                    (wide, format!("VU256({u})")),
                ]
            }
            Pat::ListEmpty | Pat::ListSingle(..) | Pat::ListCons { .. } => self
                .list_tail(p, st, outer)
                .into_iter()
                .map(|(s, t)| (s, format!("VList({t})")))
                .collect(),
        };
        self.check_alts_budget(out.len());
        out
    }

    fn wrap1(&mut self, q: &Pat, st: Alt, outer: &BTreeSet<String>, c: &str) -> Vec<(Alt, String)> {
        self.pat(q, st, outer)
            .into_iter()
            .map(|(s, t)| (s, format!("{c}({t})")))
            .collect()
    }

    /// Compile `p` as a pattern on the *chain* inside a `VList`.
    fn list_tail(&mut self, p: &Pat, st: Alt, outer: &BTreeSet<String>) -> Vec<(Alt, String)> {
        match p {
            Pat::Wild => {
                let mut st = st;
                let r = self.fresh_var(&mut st, "r", KSort::Val);
                vec![(st, r)]
            }
            Pat::Bind(x) | Pat::EqVar(x) => {
                let mut st = st;
                let r = self.fresh_var(&mut st, "r", KSort::Val);
                let st = Self::bind_term(x, &format!("VList({r})"), st, outer);
                vec![(st, r)]
            }
            Pat::At(x, q) => self
                .list_tail(q, st, outer)
                .into_iter()
                .map(|(s, t)| (Self::bind_term(x, &format!("VList({t})"), s, outer), t))
                .collect(),
            Pat::Or(a, b) => {
                let mut v = self.list_tail(a, st.clone(), outer);
                v.extend(self.list_tail(b, st, outer));
                v
            }
            Pat::ListEmpty => vec![(st, "LNil()".to_owned())],
            Pat::ListSingle(q) => self
                .pat(q, st, outer)
                .into_iter()
                .map(|(s, t)| (s, format!("LCons({t}, LNil())")))
                .collect(),
            Pat::ListCons { head, tail, .. } => {
                let mut out = Vec::new();
                for (s1, th) in self.pat(head, st, outer) {
                    for (s2, tt) in self.list_tail(tail, s1, outer) {
                        out.push((s2, format!("LCons({th}, {tt})")));
                    }
                }
                out
            }
            _ => Vec::new(),
        }
    }

    fn field_pats(
        &mut self,
        fields: &[FieldPat],
        keys: &[String],
        st: Alt,
        outer: &BTreeSet<String>,
    ) -> Vec<(Alt, String)> {
        let mut acc: Vec<(Alt, BTreeMap<String, String>)> = vec![(st, BTreeMap::new())];
        for fp in fields {
            let (k, sub) = match fp {
                FieldPat::Rest => continue,
                FieldPat::Named(k, q) => (k.clone(), q.clone()),
                FieldPat::Shorthand(k) => (k.name_hint.clone(), Pat::Bind(k.clone())),
            };
            if !keys.contains(&k) {
                return Vec::new();
            }
            let mut next = Vec::new();
            for (s, m) in acc {
                for (s2, t) in self.pat(&sub, s, outer) {
                    let mut m2 = m.clone();
                    if let Some(prev) = m2.get(&k) {
                        let mut s3 = s2;
                        s3.eqs.push((t, prev.clone()));
                        next.push((s3, m2));
                    } else {
                        m2.insert(k.clone(), t);
                        next.push((s2, m2));
                    }
                }
            }
            self.check_alts_budget(next.len());
            if self.err.is_some() {
                return Vec::new();
            }
            acc = next;
        }
        acc.into_iter()
            .map(|(mut s, m)| {
                let mut c = "FNil()".to_owned();
                for k in keys.iter().rev() {
                    let t = if let Some(t) = m.get(k) {
                        t.clone()
                    } else {
                        let v = format!("p{}", self.fresh());
                        s.vars.push((v.clone(), KSort::Val));
                        v
                    };
                    c = format!("FCons({}, {t}, {c})", lit_str(k));
                }
                (s, c)
            })
            .collect()
    }

    /// Compile patterns for several scrutinee positions sequentially.
    pub fn pats(&mut self, ps: &[&Pat], outer: &BTreeSet<String>) -> Vec<Alt> {
        let mut acc = vec![Alt::default()];
        for p in ps {
            let mut next = Vec::new();
            for st in acc {
                let prev = st.lhs.clone();
                for (mut s, t) in self.pat(
                    p,
                    Alt {
                        lhs: Vec::new(),
                        ..st.clone()
                    },
                    outer,
                ) {
                    let mut l = prev.clone();
                    l.push(t);
                    s.lhs = l;
                    next.push(s);
                }
            }
            self.check_alts_budget(next.len());
            if self.err.is_some() {
                return Vec::new();
            }
            acc = next;
        }
        acc
    }

    /// Names newly bound by any alternative.
    #[must_use]
    pub fn alt_names(alts: &[Alt]) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        for a in alts {
            for (k, _) in &a.binds {
                if !out.contains(k) {
                    out.push(k.clone());
                }
            }
        }
        out
    }

    pub(crate) fn alt_body(alt: &Alt, body: &str, names: &[String]) -> String {
        let mut map = BTreeMap::new();
        for n in names {
            match alt.bound(n) {
                Some(t) if *t == uv(n) => {}
                Some(t) => {
                    map.insert(uv(n), t.clone());
                }
                None => {
                    map.insert(uv(n), "Unbound()".to_owned());
                }
            }
        }
        subst(body, &map)
    }

    /// Abrupt propagation on the first scrutinee.
    #[must_use]
    pub fn abr_pre() -> Vec<(String, String)> {
        vec![("Abr(x)".to_owned(), "Abr(x)".to_owned())]
    }

    /// Emit a multi-arm dispatcher over `scrut` terms; returns its call term.
    #[expect(
        clippy::too_many_arguments,
        reason = "mirrors the evaluator state threaded through one lowering step"
    )]
    pub fn dispatch(
        &mut self,
        tag: &str,
        sorts: &[KSort],
        scrut: &[String],
        arms: &[Arm],
        fail: &dyn Fn(&[String]) -> String,
        caps: &[String],
        cx: &Cx,
        pre: &[(String, String)],
        owise0: Option<&str>,
    ) -> String {
        let base = format!("{tag}'{}", self.fresh());
        let tail = Self::tail_vars(caps, cx);
        let mut sig: Vec<KSort> = sorts.to_vec();
        sig.extend(Self::tail_sorts(caps, cx));
        let mut flat: Vec<(Alt, String)> = Vec::new();
        for arm in arms {
            for a in &arm.alts {
                flat.push((a.clone(), Self::alt_body(a, &arm.body, &arm.names)));
            }
        }
        let mut groups: Vec<Vec<usize>> = vec![Vec::new()];
        for (i, (a, _)) in flat.iter().enumerate() {
            let split = match groups.last_mut() {
                Some(g) => {
                    g.push(i);
                    !a.eqs.is_empty() || !a.guards.is_empty() || g.len() >= GROUP_MAX
                }
                None => false,
            };
            if split && i + 1 < flat.len() {
                groups.push(Vec::new());
            }
        }
        let ng = groups.len();
        let forced = self.force_name.take();
        let gname = |g: usize| match (&forced, g) {
            (Some(n), 0) => n.clone(),
            _ => format!("{base}'{g}"),
        };
        let next_call = |g: usize, s: &[String]| -> String {
            if g + 1 < ng {
                format!("{}({}, {tail})", gname(g + 1), s.join(", "))
            } else {
                fail(s)
            }
        };
        let svars: Vec<String> = (0..sorts.len()).map(|i| format!("s{i}")).collect();
        for g in 0..ng {
            self.sym(&gname(g), &sig);
        }
        for (g, idxs) in groups.iter().enumerate() {
            let name = gname(g);
            if g == 0 {
                for (i, (pl, pr)) in pre.iter().enumerate() {
                    let mut l = svars.clone();
                    l[0].clone_from(pl);
                    self.eq(&format!(
                        "{name}({}, {tail}) => {pr} @{}",
                        l.join(", "),
                        10 + i
                    ));
                }
            }
            for (j, &i) in idxs.iter().enumerate() {
                let (alt, body) = &flat[i];
                let lhs = format!("{name}({}, {tail})", alt.lhs.join(", "));
                let rhs = if alt.eqs.is_empty() && alt.guards.is_empty() {
                    body.clone()
                } else {
                    let k = format!("{base}'k{i}");
                    let mut ks = vec![KSort::Bool];
                    ks.extend(alt.vars.iter().map(|(_, s)| *s));
                    ks.extend(Self::tail_sorts(caps, cx));
                    self.sym(&k, &ks);
                    let vs: Vec<String> = alt.vars.iter().map(|(v, _)| v.clone()).collect();
                    let vlist = if vs.is_empty() {
                        String::new()
                    } else {
                        format!("{}, ", vs.join(", "))
                    };
                    self.eq(&format!("{k}(true, {vlist}{tail}) => {body} @20"));
                    let nc = next_call(g, &alt.lhs);
                    self.eq(&format!("{k}(false, {vlist}{tail}) => {nc} @20"));
                    let mut conds = alt.guards.clone();
                    conds.extend(alt.eqs.iter().map(|(a, b)| format!("EqB({a}, {b})")));
                    format!("{k}({}, {vlist}{tail})", and_all(&conds))
                };
                self.eq(&format!("{lhs} => {rhs} @{}", 20 + j));
            }
            let mut ow = svars.clone();
            if let Some(o) = owise0 {
                o.clone_into(&mut ow[0]);
            }
            let nc = next_call(g, &ow);
            self.eq(&format!("{name}({}, {tail}) => {nc} @owise", ow.join(", ")));
        }
        format!("{}({}, {tail})", gname(0), scrut.join(", "))
    }

    fn let_expr(
        &mut self,
        pat: &Pat,
        ty: Option<&TypeExpr>,
        value: &Expr,
        body: &Expr,
        cx: &Cx,
    ) -> String {
        let v = self.ex(value, &cx.non_tail());
        let v = match ty {
            Some(t) => self.co(t, &v),
            None => v,
        };
        let alts = self.pats(&[pat], &BTreeSet::new());
        let names = Self::alt_names(&alts);
        let mut mentions = Self::mention_set(&[body]);
        mentions.retain(|n| !names.contains(n));
        let caps = Self::caps(cx, &mentions, &[]);
        let bcx = cx.with(&names);
        let b = self.ex(body, &bcx);
        let fail = rf("let-pattern-mismatch");
        self.dispatch(
            "Let",
            &[KSort::Val],
            &[v],
            &[Arm {
                alts,
                body: b,
                names,
            }],
            &|_| fail.clone(),
            &caps,
            cx,
            &Self::abr_pre(),
            None,
        )
    }

    fn match_expr(&mut self, scrut: &Expr, arms: &[(Pat, Expr)], cx: &Cx) -> String {
        let v = self.ex(scrut, &cx.non_tail());
        let mut m = BTreeSet::new();
        let mut out = Vec::new();
        for (p, b) in arms {
            let alts = self.pats(&[p], &BTreeSet::new());
            let names = Self::alt_names(&alts);
            m.extend(
                Self::mention_set(&[b])
                    .into_iter()
                    .filter(|n| !names.contains(n)),
            );
            let body = self.ex(b, &cx.with(&names));
            out.push(Arm { alts, body, names });
        }
        let caps = Self::caps(cx, &m, &[]);
        let fail = rf("non-exhaustive-match");
        self.dispatch(
            "Mt",
            &[KSort::Val],
            &[v],
            &out,
            &|_| fail.clone(),
            &caps,
            cx,
            &Self::abr_pre(),
            None,
        )
    }

    fn is_pat(&mut self, e: &Expr, pat: &Pat, cx: &Cx) -> String {
        let v = self.ex(e, cx);
        let alts = self.pats(&[pat], &BTreeSet::new());
        let icx = Cx {
            scope: Vec::new(),
            ..cx.clone()
        };
        self.dispatch(
            "Is",
            &[KSort::Val],
            &[v],
            &[Arm {
                alts,
                body: "VBool(true)".to_owned(),
                names: Vec::new(),
            }],
            &|_| "VBool(false)".to_owned(),
            &[],
            &icx,
            &Self::abr_pre(),
            None,
        )
    }

    fn fold(
        &mut self,
        list: &Expr,
        init: &Expr,
        acc: &str,
        elem: &str,
        body: &Expr,
        cx: &Cx,
    ) -> String {
        let l = self.ex(list, cx);
        let mut m = Self::mention_set(&[body, init]);
        m.insert(acc.to_owned());
        m.insert(elem.to_owned());
        let caps_entry = Self::caps(cx, &Self::mention_set(&[body, init]), &[]);
        let caps_loop = Self::caps(cx, &Self::mention_set(&[body]), &[acc, elem]);
        let n = self.fresh();
        let lp = format!("FoL'{n}");
        let mut sig = vec![KSort::Val, KSort::Val];
        sig.extend(Self::tail_sorts(&caps_loop, cx));
        self.sym(&lp, &sig);
        let lcx = cx.without(&[acc, elem]);
        let tail = Self::tail_vars(&caps_loop, &lcx);
        let bcx = lcx.with(&[acc.to_owned(), elem.to_owned()]);
        let b = self.ex(body, &bcx);
        let mut map = BTreeMap::new();
        map.insert(uv(acc), "acc".to_owned());
        map.insert(uv(elem), "el".to_owned());
        let b = subst(&b, &map);
        self.eq(&format!("{lp}(c, Abr(x), {tail}) => Abr(x) @10"));
        self.eq(&format!("{lp}(LNil(), acc, {tail}) => acc @20"));
        self.eq(&format!(
            "{lp}(LCons(el, c), acc, {tail}) => {lp}(c, {b}, {tail}) @20"
        ));
        let i = self.ex(init, cx);
        let start = format!("{lp}(c, {i}, {})", Self::tail_vars(&caps_loop, cx));
        self.branch(
            "Fo",
            &l,
            &[("VList(c)".to_owned(), start)],
            &rf("fold-non-list"),
            &caps_entry,
            cx,
        )
    }

    fn quantifier(
        &mut self,
        forall: bool,
        var: &str,
        list_id: &str,
        pred: &Expr,
        cx: &Cx,
    ) -> String {
        let l = self.var(list_id, cx);
        let caps = Self::caps(cx, &Self::mention_set(&[pred]), &[var]);
        let n = self.fresh();
        let lp = format!("QL'{n}");
        let k = format!("QK'{n}");
        let lcx = cx.without(&[var]);
        let tail = Self::tail_vars(&caps, &lcx);
        let mut sig = vec![KSort::Val];
        sig.extend(Self::tail_sorts(&caps, cx));
        self.sym(&lp, &sig);
        let mut ksig = vec![KSort::Val, KSort::Val];
        ksig.extend(Self::tail_sorts(&caps, cx));
        self.sym(&k, &ksig);
        let p = self.ex(pred, &lcx.with(&[var.to_owned()]));
        let mut map = BTreeMap::new();
        map.insert(uv(var), "el".to_owned());
        let p = subst(&p, &map);
        let (stop, cont, done, nl, nb) = if forall {
            (
                "false",
                "true",
                "true",
                "forall-non-list",
                "forall-non-bool",
            )
        } else {
            (
                "true",
                "false",
                "false",
                "exists-non-list",
                "exists-non-bool",
            )
        };
        self.eq(&format!("{lp}(LNil(), {tail}) => VBool({done}) @20"));
        self.eq(&format!(
            "{lp}(LCons(el, c), {tail}) => {k}({p}, c, {tail}) @20"
        ));
        self.eq(&format!("{k}(Abr(x), c, {tail}) => Abr(x) @10"));
        self.eq(&format!(
            "{k}(VBool({stop}), c, {tail}) => VBool({stop}) @20"
        ));
        self.eq(&format!(
            "{k}(VBool({cont}), c, {tail}) => {lp}(c, {tail}) @20"
        ));
        self.eq(&format!("{k}(v, c, {tail}) => {} @owise", rf(nb)));
        let start = format!("{lp}(c, {})", Self::tail_vars(&caps, cx));
        self.branch(
            "Qa",
            &l,
            &[("VList(c)".to_owned(), start)],
            &rf(nl),
            &caps,
            cx,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "mirrors the evaluator state threaded through one lowering step"
    )]
    fn temporal(
        &mut self,
        trace: &Expr,
        s1: &str,
        mid: &str,
        s2: &str,
        clauses: &[QueryClause],
        then_br: &Expr,
        else_br: &Expr,
        cx: &Cx,
    ) -> String {
        let t = self.ex(trace, cx);
        let n = self.fresh();
        let bound = [s1, mid, s2];
        let mut m = BTreeSet::new();
        for c in clauses {
            match c {
                QueryClause::Requires(x) => walk_mentions(x, &mut m),
                QueryClause::RequiresForall {
                    var, list_id, pred, ..
                } => {
                    m.insert(var.name_hint.clone());
                    m.insert(list_id.name_hint.clone());
                    walk_mentions(pred, &mut m);
                }
                QueryClause::Let(p, x) => {
                    walk_pat_names(p, &mut m);
                    walk_mentions(x, &mut m);
                }
            }
        }
        walk_mentions(then_br, &mut m);
        let caps = Self::caps(cx, &m, &bound);
        let ecaps = Self::caps(cx, &Self::mention_set(&[else_br]), &[]);
        let lcx = cx.without(&bound);
        let mut allc = caps.clone();
        for e in &ecaps {
            if !allc.contains(e) {
                allc.push(e.clone());
            }
        }
        let tail = Self::tail_vars(&allc, &lcx);
        let els = self.ex(else_br, cx);
        let ti = format!("TI'{n}");
        let tj = format!("TJ'{n}");
        let mut sig_i = vec![KSort::Val];
        sig_i.extend(Self::tail_sorts(&allc, cx));
        self.sym(&ti, &sig_i);
        let mut sig_j = vec![KSort::Val, KSort::Val, KSort::Val, KSort::Val];
        sig_j.extend(Self::tail_sorts(&allc, cx));
        self.sym(&tj, &sig_j);
        let mut pscope = allc.clone();
        for b in bound {
            if !pscope.iter().any(|x| x == b) {
                pscope.push(b.to_owned());
            }
        }
        let pcx = Cx {
            scope: pscope,
            ..lcx.clone()
        };
        let cont = format!("{tj}(a, LCons(b, macc), r, ri, {tail})");
        let found = self.clauses(clauses, 0, then_br, &pcx, &cont, &allc, cx, &n);
        let mut map = BTreeMap::new();
        map.insert(uv(s1), "a".to_owned());
        map.insert(uv(mid), "VList(LRev(macc, LNil()))".to_owned());
        map.insert(uv(s2), "b".to_owned());
        let found = subst(&found, &map);
        self.eq(&format!("{ti}(LNil(), {tail}) => {els} @20"));
        self.eq(&format!(
            "{ti}(LCons(a, r), {tail}) => {tj}(a, LNil(), r, r, {tail}) @20"
        ));
        self.eq(&format!(
            "{tj}(a, macc, LNil(), ri, {tail}) => {ti}(ri, {tail}) @20"
        ));
        self.eq(&format!(
            "{tj}(a, macc, LCons(b, r), ri, {tail}) => {found} @20"
        ));
        let start = format!("{ti}(c, {})", Self::tail_vars(&allc, cx));
        self.branch(
            "Tm",
            &t,
            &[("VList(c)".to_owned(), start)],
            &rf("temporal-match-non-list"),
            &allc,
            cx,
        )
    }

    /// Lower query clauses `cs[i..]` then `then_br`; any failure continues with `cont`.
    #[expect(
        clippy::too_many_arguments,
        reason = "mirrors the evaluator state threaded through one lowering step"
    )]
    fn clauses(
        &mut self,
        cs: &[QueryClause],
        i: usize,
        then_br: &Expr,
        pcx: &Cx,
        cont: &str,
        allc: &[String],
        cx: &Cx,
        site: &str,
    ) -> String {
        if i == cs.len() {
            return self.ex(then_br, pcx);
        }
        let _ = allc;
        let extra = ["a", "b", "macc", "r", "ri"];
        let k = format!("TC'{site}'{}", self.fresh());
        let scope_vars: Vec<String> = pcx.scope.iter().map(|s| uv(s)).collect();
        let mut tail_parts: Vec<String> = extra.iter().map(|s| (*s).to_owned()).collect();
        tail_parts.extend(scope_vars.iter().cloned());
        tail_parts.extend(Self::internals(cx).into_iter().map(|(n, _)| n));
        let tail = tail_parts.join(", ");
        let mut sig = vec![KSort::Val];
        sig.extend(vec![KSort::Val; extra.len() + scope_vars.len()]);
        sig.extend(Self::internals(cx).into_iter().map(|(_, s)| s));
        match &cs[i] {
            QueryClause::Requires(e) => {
                let v = self.ex(e, pcx);
                let rest = self.clauses(cs, i + 1, then_br, pcx, cont, allc, cx, site);
                self.sym(&k, &sig);
                self.eq(&format!("{k}(Abr(x), {tail}) => Abr(x) @10"));
                self.eq(&format!("{k}(VBool(true), {tail}) => {rest} @20"));
                self.eq(&format!("{k}(v, {tail}) => {cont} @owise"));
                format!("{k}({v}, {tail})")
            }
            QueryClause::RequiresForall {
                var, list_id, pred, ..
            } => {
                let q = Expr::Quantifier {
                    universal: true,
                    var: var.clone(),
                    list_id: list_id.clone(),
                    pred: Box::new(pred.clone()),
                    result_ty: kayo_lang_core::lang::core_ir::CoreTy::Bool,
                };
                let v = self.ex(&q, pcx);
                let rest = self.clauses(cs, i + 1, then_br, pcx, cont, allc, cx, site);
                self.sym(&k, &sig);
                self.eq(&format!("{k}(Abr(x), {tail}) => Abr(x) @10"));
                self.eq(&format!("{k}(VBool(true), {tail}) => {rest} @20"));
                self.eq(&format!("{k}(v, {tail}) => {cont} @owise"));
                format!("{k}({v}, {tail})")
            }
            QueryClause::Let(p, e) => {
                let v = self.ex(e, pcx);
                let outer: BTreeSet<String> = pcx.scope.iter().cloned().collect();
                let alts = self.pats(&[p], &outer);
                let names = Self::alt_names(&alts);
                let ncx = pcx.with(&names);
                let rest = self.clauses(cs, i + 1, then_br, &ncx, cont, allc, cx, site);
                let mut caps_all: Vec<String> = extra.iter().map(|s| (*s).to_owned()).collect();
                caps_all.extend(scope_vars.iter().cloned());
                let tail2 = {
                    let mut t = caps_all.clone();
                    t.extend(Self::internals(cx).into_iter().map(|(n, _)| n));
                    t.join(", ")
                };
                let name = format!("{k}L");
                let mut sig2 = vec![KSort::Val];
                sig2.extend(vec![KSort::Val; caps_all.len()]);
                sig2.extend(Self::internals(cx).into_iter().map(|(_, s)| s));
                self.sym(&name, &sig2);
                self.eq(&format!("{name}(Abr(x), {tail2}) => Abr(x) @10"));
                let mut flat = Vec::new();
                for a in &alts {
                    flat.push((a.clone(), Self::alt_body(a, &rest, &names)));
                }
                let n = flat.len();
                let syms: Vec<String> = (0..n.max(1))
                    .map(|j| {
                        if j == 0 {
                            name.clone()
                        } else {
                            format!("{name}'{j}")
                        }
                    })
                    .collect();
                for s in syms.iter().skip(1) {
                    self.sym(s, &sig2);
                }
                for (j, (a, body)) in flat.into_iter().enumerate() {
                    let sj = &syms[j];
                    let next = |val: &str| {
                        if j + 1 < n {
                            format!("{}({val}, {tail2})", syms[j + 1])
                        } else {
                            cont.to_owned()
                        }
                    };
                    if a.eqs.is_empty() && a.guards.is_empty() {
                        self.eq(&format!("{sj}({}, {tail2}) => {body} @20", a.lhs[0]));
                    } else {
                        let kk = format!("{name}k{j}");
                        let mut ks = vec![KSort::Bool];
                        ks.extend(a.vars.iter().map(|(_, s)| *s));
                        ks.extend(vec![KSort::Val; caps_all.len()]);
                        ks.extend(Self::internals(cx).into_iter().map(|(_, s)| s));
                        self.sym(&kk, &ks);
                        let vs: Vec<String> = a.vars.iter().map(|(v, _)| v.clone()).collect();
                        let vlist = if vs.is_empty() {
                            String::new()
                        } else {
                            format!("{}, ", vs.join(", "))
                        };
                        self.eq(&format!("{kk}(true, {vlist}{tail2}) => {body} @20"));
                        self.eq(&format!(
                            "{kk}(false, {vlist}{tail2}) => {} @20",
                            next(&a.lhs[0])
                        ));
                        let mut conds = a.guards.clone();
                        conds.extend(a.eqs.iter().map(|(x, y)| format!("EqB({x}, {y})")));
                        self.eq(&format!(
                            "{sj}({}, {tail2}) => {kk}({}, {vlist}{tail2}) @20",
                            a.lhs[0],
                            and_all(&conds)
                        ));
                    }
                    self.eq(&format!("{sj}(s0, {tail2}) => {} @owise", next("s0")));
                }
                if n == 0 {
                    self.eq(&format!("{name}(s0, {tail2}) => {cont} @owise"));
                }
                format!("{name}({v}, {tail2})")
            }
        }
    }

    // ---------------------------------------------------------------- declarations

    /// Declare every function, query, law and const symbol up front (bodies may refer forward).
    pub fn declare_decls(&mut self) {
        let core = self.core;
        for f in core.world1_fns() {
            let np = f.params.len();
            let mut sig = vec![KSort::Val, KSort::Int];
            sig.extend(vec![KSort::Val; np]);
            self.sym(&Self::fn_sym(&f.name), &sig);
            if f.decreases.is_some() {
                let mut s2 = vec![KSort::Val, KSort::Int, KSort::Int];
                s2.extend(vec![KSort::Val; np]);
                self.sym(&Self::sym_name("FR", &f.name), &s2);
            }
        }
        for q in &core.queries {
            let mut sig = vec![KSort::Val, KSort::Int];
            sig.extend(vec![KSort::Val; q.params.len()]);
            self.sym(&Self::sym_name("Q", &q.name), &sig);
        }
        for l in &core.laws {
            self.sym(
                &Self::sym_name("Law", &l.name),
                &[KSort::Val, KSort::Int, KSort::Val],
            );
        }
        for c in &core.consts {
            self.sym(&Self::sym_name("Const", &c.name), &[]);
        }
        self.emit_decl_order_tables();
    }

    fn emit_decl_order_tables(&mut self) {
        let field_cmp_chain = |names: &[String]| -> String {
            let mut acc = "0".to_owned();
            for fname in names.iter().rev() {
                let fl = lit_str(fname);
                let term = format!("Cmp(FGet(a, {fl}), FGet(b, {fl}))");
                acc = if acc == "0" {
                    term
                } else {
                    format!("Lex({term}, {acc})")
                };
            }
            acc
        };
        let structs = self.core.structs.clone();
        for s in &structs {
            let names: Vec<String> = s.fields.iter().map(|f| f.name.clone()).collect();
            let rhs = field_cmp_chain(&names);
            self.eq(&format!("FCmpFor({}, a, b) => {rhs} @20", lit_str(&s.name)));
        }
        let enums = self.core.enums.clone();
        for e in &enums {
            let el = lit_str(&e.name);
            for (idx, v) in e.variants.iter().enumerate() {
                let vl = lit_str(&v.name);
                self.eq(&format!("VarRank({el}, {vl}) => {idx} @20"));
                if let VariantKind::Struct(fs) = &v.kind {
                    let names: Vec<String> = fs.iter().map(|f| f.name.clone()).collect();
                    let rhs = field_cmp_chain(&names);
                    self.eq(&format!("VCmpFor({el}, {vl}, a, b) => {rhs} @20"));
                }
            }
        }
        let machines = self.core.machines.clone();
        for m in &machines {
            let ml = lit_str(&m.name);
            let tape_names: Vec<String> = m.tapes.iter().map(|t| t.name.clone()).collect();
            let tape_rhs = field_cmp_chain(&tape_names);
            self.eq(&format!("FCmpFor({ml}, a, b) => {tape_rhs} @20"));
            for (idx, st) in m.states.iter().enumerate() {
                let sl = lit_str(&st.name);
                self.eq(&format!("VarRank({ml}, {sl}) => {idx} @20"));
                if let VariantKind::Struct(fs) = &st.kind {
                    let names: Vec<String> = fs.iter().map(|f| f.name.clone()).collect();
                    let rhs = field_cmp_chain(&names);
                    self.eq(&format!("VCmpFor({ml}, {sl}, a, b) => {rhs} @20"));
                }
            }
        }
    }

    /// Lower a function declaration.
    pub fn lower_fn(&mut self, f: &FnDecl) {
        self.begin_declaration();
        let fname = Self::fn_sym(&f.name);
        let params: Vec<String> = f.params.iter().map(|p| p.name.clone()).collect();
        let pvars: Vec<String> = params.iter().map(|p| uv(p)).collect();
        let np = params.len();
        let mut sig = vec![KSort::Val, KSort::Int];
        sig.extend(vec![KSort::Val; np]);
        self.sym(&fname, &sig);
        let fname = self.strict_args(&fname, &sig, "h, d, ", &pvars, "");
        let has_dec = f.decreases.is_some();
        let mut fr = Self::sym_name("FR", &f.name);
        if has_dec {
            let mut s2 = vec![KSort::Val, KSort::Int, KSort::Int];
            s2.extend(vec![KSort::Val; np]);
            self.sym(&fr, &s2);
            fr = self.strict_args(&fr, &s2, "h, d, pm, ", &pvars, "");
        }
        let pv = pvars.join(", ");
        let pv_c = if np == 0 {
            String::new()
        } else {
            format!(", {pv}")
        };
        let mut cx = Cx::new(0);
        cx.scope.clone_from(&params);
        let mut coerce = BTreeMap::new();
        for p in &f.params {
            let v = uv(&p.name);
            let c = self.co(&p.ty, &v);
            if c != v {
                coerce.insert(v, c);
            }
        }
        let has_try = expr_has_try(&f.body);
        let body_cx = Cx {
            self_fn: has_dec.then(|| f.measure_owner().to_owned()),
            tail_self: (!has_try).then(|| f.name.clone()),
            ..cx.clone()
        };
        let body = self.ex(&f.body, &body_cx);
        let body = if has_try {
            format!("Fin({})", self.co(&f.ret_ty, &body))
        } else {
            self.co(&f.ret_ty, &body)
        };
        let after_req = if let Some(dec) = &f.decreases {
            let mexp = self.ex(dec, &cx);
            let n = self.fresh();
            for (with_prev, entry) in [(false, format!("DC'{n}")), (true, format!("DCR'{n}"))] {
                let mut s = vec![KSort::Val];
                if with_prev {
                    s.push(KSort::Int);
                }
                s.extend(vec![KSort::Val; np]);
                s.extend([KSort::Val, KSort::Int]);
                self.sym(&entry, &s);
                let pm = if with_prev { "pm, " } else { "" };
                let tail = format!("{pv}{}h, d", if np == 0 { "" } else { ", " });
                let k = format!("{entry}K");
                let mut ks = vec![KSort::Int];
                if with_prev {
                    ks.push(KSort::Int);
                }
                ks.extend(vec![KSort::Val; np]);
                ks.extend([KSort::Val, KSort::Int]);
                self.sym(&k, &ks);
                self.eq(&format!("{entry}(Abr(x), {pm}{tail}) => Abr(x) @10"));
                self.eq(&format!(
                    "{entry}(VInt(w, m), {pm}{tail}) => {k}(m, {pm}{tail}) @20"
                ));
                self.eq(&format!(
                    "{entry}(VU256(m), {pm}{tail}) => {k}(m, {pm}{tail}) @20"
                ));
                self.eq(&format!(
                    "{entry}(VList(c), {pm}{tail}) => {k}(LLen(c), {pm}{tail}) @20"
                ));
                self.eq(&format!(
                    "{entry}(v, {pm}{tail}) => {k}(-1, {pm}{tail}) @owise"
                ));
                let mut bmap = BTreeMap::new();
                bmap.insert("ms".to_owned(), "m".to_owned());
                let b = subst(&body, &bmap);
                self.eq(&format!(
                    "{k}(m, {pm}{tail}) => {} @20 if IntLt(m, 0)",
                    rf("decreases-negative")
                ));
                if with_prev {
                    self.eq(&format!(
                        "{k}(m, pm, {tail}) => {} @21 if BoolAnd(IntGe(m, 0), IntGe(m, pm))",
                        rf("decreases-not-decreasing")
                    ));
                    self.eq(&format!(
                        "{k}(m, pm, {tail}) => {b} @22 if BoolAnd(IntGe(m, 0), IntLt(m, pm))"
                    ));
                } else {
                    self.eq(&format!("{k}(m, {tail}) => {b} @22 if IntGe(m, 0)"));
                }
            }
            let call = |prev: bool| {
                if prev {
                    format!(
                        "DCR'{n}({mexp}, pm, {pv}{}h, d)",
                        if np == 0 { "" } else { ", " }
                    )
                } else {
                    format!(
                        "DC'{n}({mexp}, {pv}{}h, d)",
                        if np == 0 { "" } else { ", " }
                    )
                }
            };
            (call(false), Some(call(true)))
        } else {
            (body, None)
        };
        let (plain, prev) = if let Some(req) = &f.requires {
            let r = self.ex(req, &cx);
            let n = self.fresh();
            let mut out = Vec::new();
            for (tag, cont) in [
                ("RQ", Some(after_req.0.clone())),
                ("RQR", after_req.1.clone()),
            ] {
                let Some(cont) = cont else {
                    out.push(None);
                    continue;
                };
                let k = format!("{tag}'{n}");
                let with_prev = tag == "RQR";
                let mut s = vec![KSort::Val];
                if with_prev {
                    s.push(KSort::Int);
                }
                s.extend(vec![KSort::Val; np]);
                s.extend([KSort::Val, KSort::Int]);
                self.sym(&k, &s);
                let pm = if with_prev { "pm, " } else { "" };
                let tail = format!("{pv}{}h, d", if np == 0 { "" } else { ", " });
                self.eq(&format!("{k}(VBool(true), {pm}{tail}) => {cont} @20"));
                self.eq(&format!(
                    "{k}(VBool(false), {pm}{tail}) => {} @20",
                    rf("fn-requires-failed")
                ));
                self.eq(&format!("{k}(v, {pm}{tail}) => v @owise"));
                out.push(Some(format!("{k}({r}, {pm}{tail})")));
            }
            (out[0].clone().unwrap_or_default(), out[1].clone())
        } else {
            after_req
        };
        let plain = subst(&plain, &coerce);
        let depth_lim = kayo_budget::NormativeLimits::default().call_depth;
        let depth_reason = kayo_budget::NormativeLimits::default().call_depth_limit_reason();
        self.eq(&format!(
            "{fname}(h, d{pv_c}) => Abr(Incomplete(\"{depth_reason}\")) @35 if IntGt(d, {depth_lim})"
        ));
        self.eq(&format!("{fname}(h, d{pv_c}) => {plain} @40"));
        if let Some(p) = prev {
            let p = subst(&p, &coerce);
            self.eq(&format!(
                "{fr}(h, d, pm{pv_c}) => Abr(Incomplete(\"{depth_reason}\")) @35 if IntGt(d, {depth_lim})"
            ));
            self.eq(&format!("{fr}(h, d, pm{pv_c}) => {p} @40"));
        }
    }

    /// Lower a query declaration.
    pub fn lower_query(&mut self, q: &QueryDecl) {
        self.begin_declaration();
        let name = Self::sym_name("Q", &q.name);
        let np = q.params.len();
        let pvars: Vec<String> = q.params.iter().map(|p| uv(&p.name)).collect();
        let mut sig = vec![KSort::Val, KSort::Int];
        sig.extend(vec![KSort::Val; np]);
        self.sym(&name, &sig);
        let name = self.strict_args(&name, &sig, "h, d, ", &pvars, "");
        let mut cx = Cx::new(2);
        cx.scope = q.params.iter().map(|p| p.name.clone()).collect();
        let body = self.ex(&q.body, &cx);
        let mut coerce = BTreeMap::new();
        for p in &q.params {
            let v = uv(&p.name);
            let c = self.co(&p.ty, &v);
            if c != v {
                coerce.insert(v, c);
            }
        }
        let body = subst(&format!("Fin({})", self.co(&q.ret_ty, &body)), &coerce);
        let pv_c = if np == 0 {
            String::new()
        } else {
            format!(", {}", pvars.join(", "))
        };
        self.eq(&format!("{name}(h, d{pv_c}) => {body} @20"));
    }

    /// Lower a law declaration (callable from mode 2 with an argument list).
    pub fn lower_law(&mut self, l: &LawDecl) {
        self.begin_declaration();
        let name = Self::sym_name("Law", &l.name);
        self.sym(&name, &[KSort::Val, KSort::Int, KSort::Val]);
        self.eq(&format!("{name}(h, d, Abr(x)) => Abr(x) @10"));
        let cx = Cx::new(2);
        match &l.body {
            LawBody::Expr(e) => {
                let b = self.ex(e, &cx);
                self.eq(&format!("{name}(h, d, as) => {b} @20"));
            }
            LawBody::ForallVal { params, body } => {
                let mut c2 = cx.clone();
                c2.scope = params.iter().map(|p| p.name.clone()).collect();
                let b = self.ex(body, &c2);
                let mut map = BTreeMap::new();
                let mut lhs = Vec::new();
                for p in params {
                    let v = uv(&p.name);
                    lhs.push(v.clone());
                    let c = self.co(&p.ty, &v);
                    if c != v {
                        map.insert(v, c);
                    }
                }
                let b = subst(&b, &map);
                let chain = {
                    let mut c = "r".to_owned();
                    for v in lhs.iter().rev() {
                        c = format!("LCons({v}, {c})");
                    }
                    c
                };
                self.eq(&format!("{name}(h, d, {chain}) => {b} @20"));
                let unb: BTreeMap<String, String> = lhs
                    .iter()
                    .map(|v| (v.clone(), "Unbound()".to_owned()))
                    .collect();
                let b2 = subst(&self.ex(body, &c2), &unb);
                self.eq(&format!("{name}(h, d, as) => {b2} @owise"));
            }
            LawBody::Steps { s1, s2, body, .. } => {
                let mut c2 = cx.clone();
                c2.scope = vec![s1.clone(), s2.clone()];
                let b = self.ex(body, &c2);
                let mut map = BTreeMap::new();
                map.insert(uv(s1), "a".to_owned());
                map.insert(uv(s2), "b".to_owned());
                let b = subst(&b, &map);
                let lp = format!("{name}'S");
                let k = format!("{name}'K");
                self.sym(&lp, &[KSort::Val, KSort::Val, KSort::Int]);
                self.sym(&k, &[KSort::Val, KSort::Val, KSort::Val, KSort::Int]);
                self.eq(&format!(
                    "{name}(h, d, LCons(VList(c), r)) => {lp}(c, h, d) @20"
                ));
                self.eq(&format!("{name}(h, d, as) => VBool(true) @owise"));
                self.eq(&format!(
                    "{lp}(LCons(a, LCons(b, r)), h, d) => {k}({b}, LCons(b, r), h, d) @20"
                ));
                self.eq(&format!("{lp}(c, h, d) => VBool(true) @owise"));
                self.eq(&format!("{k}(Abr(x), c, h, d) => Abr(x) @10"));
                self.eq(&format!("{k}(VBool(true), c, h, d) => {lp}(c, h, d) @20"));
                self.eq(&format!("{k}(VBool(false), c, h, d) => VBool(false) @20"));
                self.eq(&format!("{k}(v, c, h, d) => {} @owise", rf("law-non-bool")));
            }
            LawBody::Runs {
                first,
                mid,
                last,
                body,
                ..
            } => {
                let mut c2 = cx.clone();
                c2.scope = vec![first.clone(), last.clone()];
                if let Some(m) = mid {
                    c2.scope.push(m.clone());
                }
                let b = self.ex(body, &c2);
                let mut map = BTreeMap::new();
                map.insert(uv(first), "a".to_owned());
                map.insert(uv(last), "LLast(LCons(b, r))".to_owned());
                if let Some(m) = mid {
                    map.insert(uv(m), "VList(LInit(LCons(b, r)))".to_owned());
                }
                let b = subst(&b, &map);
                self.eq(&format!(
                    "{name}(h, d, LCons(VList(LCons(a, LCons(b, r))), t)) => {b} @20"
                ));
                self.eq(&format!("{name}(h, d, as) => VBool(true) @owise"));
            }
        }
    }

    /// Lower all consts (`Const'<name>()`).
    pub fn lower_consts(&mut self) {
        let consts = self.core.consts.clone();
        for (i, c) in consts.iter().enumerate() {
            self.begin_declaration();
            let name = Self::sym_name("Const", &c.name);
            self.sym(&name, &[]);
            let mut cx = Cx::new(0);
            cx.const_limit = Some(i);
            let v = self.ex(&c.value, &cx);
            let v = self.co(&c.ty, &v);
            let mut map = BTreeMap::new();
            map.insert("h".to_owned(), "HNil()".to_owned());
            map.insert("d".to_owned(), "0".to_owned());
            let v = subst(&v, &map);
            self.eq(&format!("{name}() => {v} @20"));
        }
    }

    /// Lower hook binds into an `HB(..)` chain over `rest`.
    pub fn hook_binds(&mut self, hbs: &[HookBind], cx: &Cx, rest: &str) -> String {
        let mut out = rest.to_owned();
        for hb in hbs.iter().rev() {
            let args: Vec<String> = hb.args.iter().map(|a| self.ex(a, cx)).collect();
            let res = self.ex(&hb.result, cx);
            out = format!(
                "HB({}, {}, {}, {res}, {out})",
                lit_str(&hb.hook),
                lit_str(&hb.op),
                wl(&args)
            );
        }
        out
    }

    /// Lower tests into `Test<i>()` (every test in the strict profile, the first test otherwise,
    /// so adding tests leaves the default definition unchanged) and `TestMain()`.
    pub fn lower_tests(&mut self, batch: bool) {
        let consts: Vec<String> = self
            .core
            .consts
            .iter()
            .map(|c| format!("{}()", Self::sym_name("Const", &c.name)))
            .collect();
        let force = wl(&consts);
        let mut tests = self.core.tests.clone();
        if self.profile == KoreProfile::Default && !batch {
            tests.truncate(1);
        }
        let mut entries: Vec<(String, String, String)> = Vec::new();
        let cx = Cx::new(2);
        for t in &tests {
            self.begin_declaration();
            let mut map = BTreeMap::new();
            map.insert("h".to_owned(), "HNil()".to_owned());
            map.insert("d".to_owned(), "0".to_owned());
            let hb = self.hook_binds(&t.hook_binds, &cx, "HNil()");
            let hb = subst(&hb, &map);
            let body = self.ex(&t.body, &cx);
            let mut m2 = BTreeMap::new();
            m2.insert("d".to_owned(), "0".to_owned());
            entries.push((hb, subst(&body, &m2), t.name.clone()));
        }
        if entries.is_empty() {
            entries.push(("HNil()".to_owned(), "VUnit()".to_owned(), String::new()));
        }
        for (i, (hb, body, _)) in entries.iter().enumerate() {
            let name = format!("Test{i}");
            let k = format!("TestK{i}");
            self.sym(&name, &[]);
            self.sym(&k, &[KSort::Val, KSort::Val]);
            self.eq(&format!("{name}() => {k}({force}, {hb}) @20"));
            self.eq(&format!("{k}(Abr(Refused(c)), h) => Abr(Refused(c)) @10"));
            self.eq(&format!("{k}(Abr(Incomplete(r)), h) => Abr(Incomplete(r)) @10"));
            self.eq(&format!("{k}(Abr(PropNone()), h) => VNone() @11"));
            self.eq(&format!("{k}(Abr(PropErr(e)), h) => VErr(e) @12"));
            self.eq(&format!("{k}(cs, Abr(x)) => Abr(x) @13"));
            self.eq(&format!("{k}(cs, h) => Fin({body}) @20"));
        }
        self.sym("TestMain", &[]);
        self.eq("TestMain() => Test0() @20");
    }

    /// Program-specific stdlib fallthrough (`QMiss`) equations.
    pub fn lower_qmiss(&mut self) {
        let hooks = self.core.hooks.clone();
        if self.profile == KoreProfile::Default && !hooks.is_empty() {
            self.ext_hooks();
        }
        for h in &hooks {
            self.eq(&format!(
                "QMiss({}, op, as) => {} @30",
                lit_str(&h.name),
                rf("hook-unbound")
            ));
        }
        for ns in STDLIB_NS {
            if hooks.iter().any(|h| h.name == ns) {
                continue;
            }
            self.eq(&format!(
                "QMiss({}, op, as) => {} @30",
                lit_str(ns),
                rf("invalid-builtin-arguments")
            ));
        }
        self.eq(super::prelude::CONSTRUCTOR_FALLBACK);
    }

    fn ext_hooks(&mut self) {
        if !self.u.has("ExtEnabled") {
            let _ = self.u.declare(
                "ExtEnabled",
                &[KSort::Str, KSort::Str],
                KSort::Bool,
                super::kdsl::SymKind::Hook {
                    hook: "KAYO.hookEnabled".to_owned(),
                    total: false,
                },
            );
            self.eq("ExtEnabled(a, b) => false @owise");
        }
        let hooks = self.core.hooks.clone();
        for h in &hooks {
            'f: for f in &h.fns {
                let ret = match &f.ret_ty {
                    TypeExpr::Bool => (KSort::Bool, "VBool(R)".to_owned()),
                    TypeExpr::Str => (KSort::Str, "VStr(R)".to_owned()),
                    t @ (TypeExpr::U8
                    | TypeExpr::U16
                    | TypeExpr::U32
                    | TypeExpr::U64
                    | TypeExpr::I64
                    | TypeExpr::Int) => (
                        KSort::Int,
                        format!(
                            "VInt({}, R)",
                            kayo_lang_core::lang::core_ir::IntWidth::from_type(t) as u8
                        ),
                    ),
                    TypeExpr::U256 => (KSort::Int, "VU256(R)".to_owned()),
                    _ => continue,
                };
                let mut sorts = Vec::new();
                let mut pats = Vec::new();
                let mut args = Vec::new();
                for (i, p) in f.params.iter().enumerate() {
                    let v = format!("x{i}");
                    match &p.ty {
                        TypeExpr::Bool => {
                            sorts.push(KSort::Bool);
                            pats.push(format!("VBool({v})"));
                            args.push(v);
                        }
                        TypeExpr::Str => {
                            sorts.push(KSort::Str);
                            pats.push(format!("VStr({v})"));
                            args.push(v);
                        }
                        TypeExpr::Bytes => {
                            sorts.push(KSort::Str);
                            pats.push(format!("VBytes({v})"));
                            args.push(format!("BHex({v})"));
                        }
                        TypeExpr::Named(n, a) if a.is_empty() && self.is_adt(n) => {
                            sorts.push(KSort::Str);
                            pats.push(format!("VCtor({}, {v}, LNil())", lit_str(n)));
                            args.push(v);
                        }
                        TypeExpr::U8
                        | TypeExpr::U16
                        | TypeExpr::U32
                        | TypeExpr::U64
                        | TypeExpr::I64
                        | TypeExpr::Int => {
                            sorts.push(KSort::Int);
                            pats.push(format!("VInt(w{i}, {v})"));
                            args.push(v);
                        }
                        TypeExpr::U256 => {
                            sorts.push(KSort::Int);
                            pats.push(format!("VU256({v})"));
                            args.push(v);
                        }
                        _ => continue 'f,
                    }
                }
                let sym = format!("Ext'{}'{}", esc(&h.name), esc(&f.name));
                if let Err(e) = self.u.declare(
                    &sym,
                    &sorts,
                    ret.0,
                    super::kdsl::SymKind::Hook {
                        hook: format!("KAYO.{}.{}", h.name, f.name),
                        total: false,
                    },
                ) {
                    self.fail(e);
                    continue;
                }
                let call = format!("{sym}({})", args.join(", "));
                let rhs = subst(&ret.1, &BTreeMap::from([("R".to_owned(), call)]));
                self.eq(&format!(
                    "QMiss({}, {}, {}) => {rhs} @20 if ExtEnabled({}, {})",
                    lit_str(&h.name),
                    lit_str(&f.name),
                    lcons(&pats),
                    lit_str(&h.name),
                    lit_str(&f.name)
                ));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::prelude::prelude_unit;
    use super::{Cx, KoreProfile, Lowerer};
    use kayo_lang_core::lang::core_ir::{CoreTy, Expr, QualTarget};
    use kayo_lang_core::lang::elaborate_spec;

    #[test]
    fn nullary_qualified_calls_distinguish_hooks_from_constructors() {
        let core = elaborate_spec(
            "effect Clk { fn tick() -> Int; } enum E { A, B } test t { E::A == E::A }",
        )
        .expect("elaborates");
        let prelude = prelude_unit().expect("prelude");
        let mut lw = Lowerer::new(&core, &prelude, KoreProfile::Default);
        let cx = Cx::new(2);
        let hook = |args| Expr::QualCall {
            ns: "Clk".into(),
            op: "tick".into(),
            owner: None,
            builtin: None,
            target: QualTarget::Hook {
                effect: "Clk".into(),
                op: "tick".into(),
            },
            args,
            result_ty: CoreTy::Unit,
        };
        let bare = lw.ex(&hook(None), &cx);
        assert!(bare.contains("unknown-qual-call"), "{bare}");
        assert!(
            lw.qual_call("Clk", "tick", None, None, false, &cx)
                .contains("unknown-qual-call")
        );
        let called = lw.ex(&hook(Some(Vec::new())), &cx);
        assert!(called.starts_with("QC(\"Clk\", \"tick\","), "{called}");
        assert!(
            lw.qual_call("E", "A", None, None, false, &cx)
                .starts_with("VCtor(")
        );
        assert!(
            lw.qual_call("Map", "nope", None, None, false, &cx)
                .contains("unknown-qual-call")
        );
    }

    #[test]
    fn stdlib_named_enum_constructors_lower_as_ctors() {
        let core = elaborate_spec(
            "enum Set { Empty, Node(U8) } \
             machine Map { \
                 tapes { n: U8 } \
                 states { Idle, Busy(U8) } \
                 rule go: Idle -> Busy(1) { n: v => v, } \
             } \
             fn check_empty() -> Bool { match (Set::Empty) { Set::Empty => true, Set::Node(_) => false } } \
             fn check_node() -> Bool { match (Set::Node(1)) { Set::Empty => false, Set::Node(x) => x == 1 } } \
             fn mk_coerce(x: U8) -> Int { U8::to_int(x) } \
             test t { check_empty() && check_node() && mk_coerce(1) == 1 && Map::run({ n: 1 }).last.state is Map::Busy(1) }",
        )
        .expect("elaborates");
        let prelude = prelude_unit().expect("prelude");
        let mut lw = Lowerer::new(&core, &prelude, KoreProfile::Default);
        let cx = Cx::new(0);
        assert!(lw.plain_ctor("Set", "Empty"));
        assert!(lw.plain_ctor("Set", "Node"));
        assert!(!lw.plain_ctor("Set", "empty"));
        assert!(lw.plain_ctor("Map", "Idle"));
        assert!(lw.plain_ctor("Map", "Busy"));
        assert!(!lw.plain_ctor("Map", "empty"));
        let Expr::Match {
            scrutinee: empty_expr,
            ..
        } = &core.fns[0].body
        else {
            panic!("expected match");
        };
        let empty = lw.ex(empty_expr, &cx);
        assert_eq!(empty, "VCtor(\"Set\", \"Empty\", LNil())", "{empty}");
        let Expr::Match {
            scrutinee: node_expr,
            ..
        } = &core.fns[1].body
        else {
            panic!("expected match");
        };
        let node = lw.ex(node_expr, &cx);
        assert!(node.starts_with("WCtor(\"Set\", \"Node\","), "{node}");
        assert_eq!(
            lw.qual_call("Map", "Idle", None, None, false, &cx),
            "VCtor(\"Map\", \"Idle\", LNil())"
        );
        let mut coerce_cx = Cx::new(0);
        coerce_cx.scope.push("x".into());
        let coerce = lw.ex(&core.fns[2].body, &coerce_cx);
        assert!(
            !coerce.starts_with("VCtor(") && !coerce.starts_with("WCtor("),
            "{coerce}"
        );
    }

    #[test]
    fn self_call_after_assert_counts_depth() {
        let depth_args = |body: &str| {
            let core = elaborate_spec(&format!("partial fn go(n: Int) -> Int {{ {body} }}"))
                .expect("elaborates");
            let prelude = prelude_unit().expect("prelude");
            let mut lw = Lowerer::new(&core, &prelude, KoreProfile::Default);
            lw.lower_fn(&core.fns[0]);
            assert_eq!(lw.error(), None);
            let equations: Vec<String> = lw
                .u
                .test_equation_heads()
                .into_iter()
                .flat_map(|h| lw.u.test_equations(h))
                .map(|(_, rhs, ..)| format!("{rhs:?}"))
                .collect();
            equations.join("\n").contains("IntAdd")
        };
        assert!(depth_args("assert(n > 0); go(n)"));
        assert!(!depth_args("if (n > 0) { go(n) } else { n }"));
    }

    #[test]
    fn syntax_arena_builtins_are_explicitly_refused_not_vctor() {
        let core = elaborate_spec(
            r"
            fn count(a: SyntaxArena) -> U64 { SyntaxArena::node_count(a) }
            fn root_of(a: SyntaxArena) -> U64 { SyntaxArena::root(a) }
            ",
        )
        .expect("elaborates");
        let prelude = prelude_unit().expect("prelude");
        for f in &core.fns {
            let mut lw = Lowerer::new(&core, &prelude, KoreProfile::Default);
            lw.lower_fn(f);
            let err = lw
                .error()
                .expect("SyntaxArena builtin must fail lowering explicitly");
            assert!(
                err.contains("SyntaxArena::") && err.contains("unsupported by SymbolicBackend"),
                "unexpected error for {}: {err}",
                f.name
            );
        }
    }
}
