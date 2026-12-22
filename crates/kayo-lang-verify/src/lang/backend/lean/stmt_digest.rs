//! Canonical Merkle digests over a `leanexport` (`lean4export` 3.1 NDJSON) environment.
//!
//! - `stmt_digest` covers the statement cone of the frozen targets: theorem types, the types of
//!   every constant they reach, and the bodies of reached definitions except Subject roots.
//!   Proofs never enter it, and neither does a Subject body, so it is invariant under proof
//!   edits and under edits of hidden (non-`@[expose]`) Subject definitions.
//! - `subject_bound_digest` covers the same targets but also descends into Subject bodies, so
//!   any edit of a hidden Subject definition changes it. Proofs never enter it either.
//!
//! Expressions are hashed structurally: binder names, binder annotations and `mdata` are
//! stripped, bound variables are de Bruijn indices, and every constant is referenced by its
//! fully qualified name. Each constant contributes `name ‖ local digest`; the aggregate digest
//! hashes the sorted cone, so mutually recursive constants and inductive blocks need no
//! traversal order.

use crate::lang::span::LangError;
use kayo_cas_core::ContentDigest;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// BLAKE3 derive-key context of the statement digest.
pub const STMT_DIGEST_CONTEXT: &str = "kayo/v2/StmtDigest/1";
/// BLAKE3 derive-key context of the Subject-bound digest.
pub const SUBJECT_BOUND_CONTEXT: &str = "kayo/v2/SubjectBound/1";
const DECL_CONTEXT: &str = "kayo/v2/LeanDecl/1";
const EXPR_CONTEXT: &str = "kayo/v2/LeanExpr/1";

/// Digests computed from one export.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportDigests {
    /// Statement digest of all targets together.
    pub stmt_digest: ContentDigest,
    /// Digest of the full cone of the targets including Subject bodies.
    pub subject_bound_digest: ContentDigest,
    /// Statement digest of each target alone.
    pub per_target: BTreeMap<String, ContentDigest>,
    /// Constants of the statement cone.
    pub stmt_cone: BTreeSet<String>,
    /// Number of constants of the Subject-bound cone.
    pub subject_cone_len: usize,
}

fn error(detail: impl Into<String>) -> LangError {
    LangError::Backend {
        backend: "lean",
        detail: detail.into(),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DeclKind {
    Def,
    Thm,
    Opaque,
    Axiom,
    Quot,
    Inductive,
}

#[derive(Clone, Copy, Debug)]
struct DeclRef {
    kind: DeclKind,
    line: usize,
}

#[derive(Clone, Copy, Debug)]
enum Level {
    Zero,
    Succ(u64),
    Max(u64, u64),
    IMax(u64, u64),
    Param(u64),
}

#[derive(Clone, Debug)]
enum Node {
    BVar(u64),
    Sort(u64),
    Const(u64, Vec<u64>),
    App(u64, u64),
    Lam(u64, u64),
    Pi(u64, u64),
    Let(u64, u64, u64),
    NatLit(String),
    StrLit(String),
    MData(u64),
    Proj(u64, u64, u64),
}

/// Parsed name, level and declaration tables of one export, with expression lines resolved on
/// demand.
pub struct ExportIndex<'a> {
    lines: Vec<&'a str>,
    names: Vec<Option<String>>,
    levels: Vec<Level>,
    exprs: Vec<usize>,
    decls: HashMap<String, DeclRef>,
}

fn field_u64(v: &Value, key: &str) -> Result<u64, LangError> {
    v.get(key)
        .and_then(Value::as_u64)
        .ok_or_else(|| error(format!("leanexport record lacks numeric `{key}`: {v}")))
}

fn pair(v: &Value) -> Result<(u64, u64), LangError> {
    match v.as_array().map(Vec::as_slice) {
        Some([a, b]) => match (a.as_u64(), b.as_u64()) {
            (Some(a), Some(b)) => Ok((a, b)),
            _ => Err(error(format!("malformed leanexport level pair {v}"))),
        },
        _ => Err(error(format!("malformed leanexport level pair {v}"))),
    }
}

fn index(id: u64) -> Result<usize, LangError> {
    usize::try_from(id).map_err(|_| error(format!("leanexport id {id} out of range")))
}

fn set_slot<T: Clone>(table: &mut Vec<T>, id: u64, fill: T, value: T) -> Result<(), LangError> {
    let i = index(id)?;
    if table.len() <= i {
        table.resize(i + 1, fill);
    }
    table[i] = value;
    Ok(())
}

impl<'a> ExportIndex<'a> {
    /// Index `ndjson`.
    ///
    /// # Errors
    /// Returns an error for malformed records or non-sequential expression identifiers.
    pub fn parse(ndjson: &'a str) -> Result<Self, LangError> {
        let mut out = Self {
            lines: Vec::new(),
            names: vec![Some(String::new())],
            levels: vec![Level::Zero],
            exprs: Vec::new(),
            decls: HashMap::new(),
        };
        for line in ndjson.lines() {
            if line.is_empty() {
                continue;
            }
            let at = out.lines.len();
            out.lines.push(line);
            if line.starts_with("{\"in\":") {
                out.name_record(line)?;
            } else if line.starts_with("{\"il\":") {
                out.level_record(line)?;
            } else if let Some(kind) = decl_kind(line) {
                out.decl_record(line, kind, at)?;
            } else if !line.starts_with("{\"meta\":") {
                out.exprs.push(at);
            }
        }
        Ok(out)
    }

    fn name_record(&mut self, line: &str) -> Result<(), LangError> {
        let v: Value = serde_json::from_str(line).map_err(|e| error(e.to_string()))?;
        let id = field_u64(&v, "in")?;
        let full = if let Some(s) = v.get("str") {
            let pre = self.name(field_u64(s, "pre")?)?;
            let seg = s
                .get("str")
                .and_then(Value::as_str)
                .ok_or_else(|| error(format!("malformed name record {line}")))?;
            if pre.is_empty() {
                seg.to_owned()
            } else {
                format!("{pre}.{seg}")
            }
        } else if let Some(n) = v.get("num") {
            let pre = self.name(field_u64(n, "pre")?)?;
            let i = field_u64(n, "i")?;
            if pre.is_empty() {
                i.to_string()
            } else {
                format!("{pre}.{i}")
            }
        } else {
            return Err(error(format!("malformed name record {line}")));
        };
        set_slot(&mut self.names, id, None, Some(full))
    }

    fn level_record(&mut self, line: &str) -> Result<(), LangError> {
        let v: Value = serde_json::from_str(line).map_err(|e| error(e.to_string()))?;
        let id = field_u64(&v, "il")?;
        let level = if let Some(p) = v.get("succ").and_then(Value::as_u64) {
            Level::Succ(p)
        } else if let Some(m) = v.get("max") {
            let (a, b) = pair(m)?;
            Level::Max(a, b)
        } else if let Some(m) = v.get("imax") {
            let (a, b) = pair(m)?;
            Level::IMax(a, b)
        } else if let Some(p) = v.get("param").and_then(Value::as_u64) {
            Level::Param(p)
        } else {
            return Err(error(format!("malformed level record {line}")));
        };
        set_slot(&mut self.levels, id, Level::Zero, level)
    }

    fn decl_record(&mut self, line: &str, kind: DeclKind, at: usize) -> Result<(), LangError> {
        let v: Value = serde_json::from_str(line).map_err(|e| error(e.to_string()))?;
        let body = decl_body(&v, kind)?;
        let mut names = Vec::new();
        if kind == DeclKind::Inductive {
            for field in ["types", "ctors", "recs"] {
                for item in body
                    .get(field)
                    .and_then(Value::as_array)
                    .into_iter()
                    .flatten()
                {
                    names.push(field_u64(item, "name")?);
                }
            }
        } else {
            names.push(field_u64(body, "name")?);
        }
        for id in names {
            let name = self.name(id)?.to_owned();
            self.decls.insert(name, DeclRef { kind, line: at });
        }
        Ok(())
    }

    fn name(&self, id: u64) -> Result<&str, LangError> {
        self.names
            .get(index(id)?)
            .and_then(Option::as_deref)
            .ok_or_else(|| error(format!("leanexport references unknown name {id}")))
    }

    fn level(&self, id: u64) -> Result<Level, LangError> {
        self.levels
            .get(index(id)?)
            .copied()
            .ok_or_else(|| error(format!("leanexport references unknown level {id}")))
    }

    /// Whether the export declares `name`.
    #[must_use]
    pub fn declares(&self, name: &str) -> bool {
        self.decls.contains_key(name)
    }

    fn node(&self, id: u64) -> Result<Node, LangError> {
        let line = self
            .exprs
            .get(index(id)?)
            .map(|&at| self.lines[at])
            .ok_or_else(|| error(format!("leanexport references unknown expression {id}")))?;
        let v: Value = serde_json::from_str(line).map_err(|e| error(e.to_string()))?;
        if v.get("ie").and_then(Value::as_u64) != Some(id) {
            return Err(error(format!(
                "leanexport expression identifiers are not sequential at {id}"
            )));
        }
        let binder = |b: &Value| Ok::<_, LangError>((field_u64(b, "type")?, field_u64(b, "body")?));
        Ok(if let Some(i) = v.get("bvar").and_then(Value::as_u64) {
            Node::BVar(i)
        } else if let Some(l) = v.get("sort").and_then(Value::as_u64) {
            Node::Sort(l)
        } else if let Some(c) = v.get("const") {
            let us = c
                .get("us")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .map(|u| {
                    u.as_u64()
                        .ok_or_else(|| error(format!("malformed universe list {c}")))
                })
                .collect::<Result<Vec<_>, _>>()?;
            Node::Const(field_u64(c, "name")?, us)
        } else if let Some(a) = v.get("app") {
            Node::App(field_u64(a, "fn")?, field_u64(a, "arg")?)
        } else if let Some(b) = v.get("lam") {
            let (t, body) = binder(b)?;
            Node::Lam(t, body)
        } else if let Some(b) = v.get("forallE") {
            let (t, body) = binder(b)?;
            Node::Pi(t, body)
        } else if let Some(l) = v.get("letE") {
            Node::Let(
                field_u64(l, "type")?,
                field_u64(l, "value")?,
                field_u64(l, "body")?,
            )
        } else if let Some(n) = v.get("natVal") {
            Node::NatLit(n.as_str().map_or_else(|| n.to_string(), ToOwned::to_owned))
        } else if let Some(s) = v.get("strVal").and_then(Value::as_str) {
            Node::StrLit(s.to_owned())
        } else if let Some(m) = v.get("mdata") {
            Node::MData(field_u64(m, "expr")?)
        } else if let Some(p) = v.get("proj") {
            Node::Proj(
                field_u64(p, "typeName")?,
                field_u64(p, "idx")?,
                field_u64(p, "struct")?,
            )
        } else {
            return Err(error(format!("unsupported leanexport expression {line}")));
        })
    }

    fn decl_value(&self, name: &str) -> Result<(DeclKind, Value), LangError> {
        let decl = self
            .decls
            .get(name)
            .ok_or_else(|| error(format!("leanexport lacks constant `{name}`")))?;
        let v: Value =
            serde_json::from_str(self.lines[decl.line]).map_err(|e| error(e.to_string()))?;
        Ok((decl.kind, v))
    }

    /// Policy violations of declarations under `prefix`: non-`safe` definitions, `opaque`
    /// constants, axioms, and unsafe inductive types.
    ///
    /// # Errors
    /// Returns an error for malformed declaration records.
    pub fn package_violations(&self, prefix: &str) -> Result<Vec<String>, LangError> {
        let mut out = BTreeSet::new();
        for (name, decl) in &self.decls {
            if !name.starts_with(prefix) {
                continue;
            }
            let v: Value =
                serde_json::from_str(self.lines[decl.line]).map_err(|e| error(e.to_string()))?;
            let body = decl_body(&v, decl.kind)?;
            match decl.kind {
                DeclKind::Def if body.get("safety").and_then(Value::as_str) != Some("safe") => {
                    out.insert(format!("non-safe definition `{name}`"));
                }
                DeclKind::Opaque => {
                    out.insert(format!("opaque or partial declaration `{name}`"));
                }
                DeclKind::Axiom => {
                    out.insert(format!("axiom `{name}`"));
                }
                DeclKind::Inductive => {
                    let unsafe_item = ["types", "ctors", "recs"].iter().any(|field| {
                        body.get(*field)
                            .and_then(Value::as_array)
                            .into_iter()
                            .flatten()
                            .any(|item| item.get("isUnsafe").and_then(Value::as_bool) == Some(true))
                    });
                    if unsafe_item {
                        out.insert(format!("unsafe inductive `{name}`"));
                    }
                }
                _ => {}
            }
        }
        Ok(out.into_iter().collect())
    }

    /// Compute statement and Subject-bound digests of `targets`.
    ///
    /// # Errors
    /// Returns an error when a target or a referenced constant is missing from the export.
    pub fn digests(
        &self,
        targets: &[String],
        subject_roots: &[String],
    ) -> Result<ExportDigests, LangError> {
        let subjects: BTreeSet<&str> = subject_roots.iter().map(String::as_str).collect();
        let mut memo = Memo::default();
        let mut sorted: Vec<&str> = targets.iter().map(String::as_str).collect();
        sorted.sort_unstable();
        sorted.dedup();
        if sorted.is_empty() {
            return Err(error("statement digest needs at least one target"));
        }
        let stmt_cone = self.cone(&sorted, &subjects, false, &mut memo)?;
        let stmt_digest = self.aggregate(
            STMT_DIGEST_CONTEXT,
            &sorted,
            &stmt_cone,
            &subjects,
            false,
            &mut memo,
        )?;
        let bound_cone = self.cone(&sorted, &subjects, true, &mut memo)?;
        let subject_bound_digest = self.aggregate(
            SUBJECT_BOUND_CONTEXT,
            &sorted,
            &bound_cone,
            &subjects,
            true,
            &mut memo,
        )?;
        let mut per_target = BTreeMap::new();
        for target in &sorted {
            let one = [*target];
            let cone = self.cone(&one, &subjects, false, &mut memo)?;
            let digest = self.aggregate(
                STMT_DIGEST_CONTEXT,
                &one,
                &cone,
                &subjects,
                false,
                &mut memo,
            )?;
            per_target.insert((*target).to_owned(), digest);
        }
        Ok(ExportDigests {
            stmt_digest,
            subject_bound_digest,
            per_target,
            stmt_cone,
            subject_cone_len: bound_cone.len(),
        })
    }

    /// Constants reached from the types of `roots` (and from bodies as described in the module
    /// documentation).
    fn cone(
        &self,
        roots: &[&str],
        subjects: &BTreeSet<&str>,
        bound: bool,
        memo: &mut Memo,
    ) -> Result<BTreeSet<String>, LangError> {
        let mut seen = BTreeSet::new();
        let mut work: Vec<String> = roots.iter().map(|r| (*r).to_owned()).collect();
        while let Some(name) = work.pop() {
            if seen.contains(&name) {
                continue;
            }
            let (kind, v) = self.decl_value(&name)?;
            let body = decl_body(&v, kind)?;
            let mut exprs = Vec::new();
            if kind == DeclKind::Inductive {
                for field in ["types", "ctors"] {
                    for item in body
                        .get(field)
                        .and_then(Value::as_array)
                        .into_iter()
                        .flatten()
                    {
                        exprs.push(field_u64(item, "type")?);
                    }
                }
                for field in ["types", "ctors", "recs"] {
                    for item in body
                        .get(field)
                        .and_then(Value::as_array)
                        .into_iter()
                        .flatten()
                    {
                        seen.insert(self.name(field_u64(item, "name")?)?.to_owned());
                    }
                }
            } else {
                exprs.push(field_u64(body, "type")?);
                if include_value(kind, &name, subjects, bound) {
                    exprs.push(field_u64(body, "value")?);
                }
                seen.insert(name.clone());
            }
            for e in exprs {
                for c in self.consts(e, memo)? {
                    if !seen.contains(&c) {
                        work.push(c);
                    }
                }
            }
        }
        Ok(seen)
    }

    fn aggregate(
        &self,
        context: &str,
        targets: &[&str],
        cone: &BTreeSet<String>,
        subjects: &BTreeSet<&str>,
        bound: bool,
        memo: &mut Memo,
    ) -> Result<ContentDigest, LangError> {
        let mut hasher = blake3::Hasher::new_derive_key(context);
        feed_len(&mut hasher, targets.len());
        for t in targets {
            feed_str(&mut hasher, t);
        }
        feed_len(&mut hasher, cone.len());
        for name in cone {
            feed_str(&mut hasher, name);
            hasher.update(&self.decl_digest(name, subjects, bound, memo)?);
        }
        Ok(ContentDigest::from_bytes(*hasher.finalize().as_bytes()))
    }

    fn decl_digest(
        &self,
        name: &str,
        subjects: &BTreeSet<&str>,
        bound: bool,
        memo: &mut Memo,
    ) -> Result<[u8; 32], LangError> {
        let (kind, v) = self.decl_value(name)?;
        let body = decl_body(&v, kind)?;
        let mut hasher = blake3::Hasher::new_derive_key(DECL_CONTEXT);
        hasher.update(&[kind as u8]);
        if kind == DeclKind::Inductive {
            for (field, extra) in [
                ("types", &["numParams", "numIndices"][..]),
                ("ctors", &["numParams", "numFields", "cidx"][..]),
                ("recs", &[][..]),
            ] {
                let items: Vec<&Value> = body
                    .get(field)
                    .and_then(Value::as_array)
                    .into_iter()
                    .flatten()
                    .collect();
                feed_len(&mut hasher, items.len());
                for item in items {
                    feed_str(&mut hasher, self.name(field_u64(item, "name")?)?);
                    self.feed_level_params(&mut hasher, item)?;
                    for key in extra {
                        hasher.update(
                            &item
                                .get(*key)
                                .and_then(Value::as_u64)
                                .unwrap_or(0)
                                .to_le_bytes(),
                        );
                    }
                    if field != "recs" {
                        hasher.update(&self.expr_hash(field_u64(item, "type")?, memo)?);
                    }
                }
            }
            return Ok(*hasher.finalize().as_bytes());
        }
        feed_str(&mut hasher, name);
        self.feed_level_params(&mut hasher, body)?;
        hasher.update(&self.expr_hash(field_u64(body, "type")?, memo)?);
        if include_value(kind, name, subjects, bound) {
            hasher.update(&[1]);
            hasher.update(&self.expr_hash(field_u64(body, "value")?, memo)?);
        } else {
            hasher.update(&[0]);
        }
        if let Some(kind) = body.get("kind").and_then(Value::as_str) {
            feed_str(&mut hasher, kind);
        }
        Ok(*hasher.finalize().as_bytes())
    }

    fn feed_level_params(
        &self,
        hasher: &mut blake3::Hasher,
        item: &Value,
    ) -> Result<(), LangError> {
        let params: Vec<&Value> = item
            .get("levelParams")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .collect();
        feed_len(hasher, params.len());
        for p in params {
            let id = p
                .as_u64()
                .ok_or_else(|| error(format!("malformed levelParams {item}")))?;
            feed_str(hasher, self.name(id)?);
        }
        Ok(())
    }

    fn level_hash(&self, id: u64, memo: &mut Memo) -> Result<[u8; 32], LangError> {
        if let Some(h) = memo.levels.get(&id) {
            return Ok(*h);
        }
        let mut hasher = blake3::Hasher::new_derive_key(EXPR_CONTEXT);
        match self.level(id)? {
            Level::Zero => {
                hasher.update(b"L0");
            }
            Level::Succ(p) => {
                hasher.update(b"Ls");
                hasher.update(&self.level_hash(p, memo)?);
            }
            Level::Max(a, b) => {
                hasher.update(b"Lm");
                hasher.update(&self.level_hash(a, memo)?);
                hasher.update(&self.level_hash(b, memo)?);
            }
            Level::IMax(a, b) => {
                hasher.update(b"Li");
                hasher.update(&self.level_hash(a, memo)?);
                hasher.update(&self.level_hash(b, memo)?);
            }
            Level::Param(n) => {
                hasher.update(b"Lp");
                feed_str(&mut hasher, self.name(n)?);
            }
        }
        let h = *hasher.finalize().as_bytes();
        memo.levels.insert(id, h);
        Ok(h)
    }

    fn children(node: &Node) -> Vec<u64> {
        match node {
            Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => vec![*a, *b],
            Node::Let(a, b, c) => vec![*a, *b, *c],
            Node::MData(e) | Node::Proj(_, _, e) => vec![*e],
            _ => Vec::new(),
        }
    }

    /// Structural hash of expression `root`, computed without recursion.
    fn expr_hash(&self, root: u64, memo: &mut Memo) -> Result<[u8; 32], LangError> {
        let mut stack = vec![(root, false)];
        while let Some((id, expanded)) = stack.pop() {
            if memo.exprs.contains_key(&id) {
                continue;
            }
            let node = self.node(id)?;
            if !expanded {
                stack.push((id, true));
                for child in Self::children(&node) {
                    if !memo.exprs.contains_key(&child) {
                        stack.push((child, false));
                    }
                }
                continue;
            }
            let child = |memo: &Memo, c: &u64| {
                memo.exprs
                    .get(c)
                    .copied()
                    .ok_or_else(|| error(format!("cyclic leanexport expression {c}")))
            };
            let h = if let Node::MData(e) = node {
                child(memo, &e)?
            } else {
                let mut hasher = blake3::Hasher::new_derive_key(EXPR_CONTEXT);
                match &node {
                    Node::BVar(i) => {
                        hasher.update(b"Eb");
                        hasher.update(&i.to_le_bytes());
                    }
                    Node::Sort(l) => {
                        hasher.update(b"Es");
                        hasher.update(&self.level_hash(*l, memo)?);
                    }
                    Node::Const(n, us) => {
                        hasher.update(b"Ec");
                        feed_str(&mut hasher, self.name(*n)?);
                        feed_len(&mut hasher, us.len());
                        for u in us {
                            hasher.update(&self.level_hash(*u, memo)?);
                        }
                    }
                    Node::App(..) | Node::Lam(..) | Node::Pi(..) | Node::Let(..) => {
                        hasher.update(match node {
                            Node::App(..) => b"Ea",
                            Node::Lam(..) => b"El",
                            Node::Pi(..) => b"Ep",
                            _ => b"Ez",
                        });
                        for c in Self::children(&node) {
                            hasher.update(&child(memo, &c)?);
                        }
                    }
                    Node::NatLit(n) => {
                        hasher.update(b"En");
                        feed_str(&mut hasher, n);
                    }
                    Node::StrLit(s) => {
                        hasher.update(b"Et");
                        feed_str(&mut hasher, s);
                    }
                    Node::Proj(t, i, e) => {
                        hasher.update(b"Ej");
                        feed_str(&mut hasher, self.name(*t)?);
                        hasher.update(&i.to_le_bytes());
                        hasher.update(&child(memo, e)?);
                    }
                    Node::MData(_) => {}
                }
                *hasher.finalize().as_bytes()
            };
            memo.exprs.insert(id, h);
        }
        memo.exprs
            .get(&root)
            .copied()
            .ok_or_else(|| error(format!("unhashed leanexport expression {root}")))
    }

    /// Constant names referenced by expression `root`.
    fn consts(&self, root: u64, memo: &mut Memo) -> Result<Vec<String>, LangError> {
        let mut out = BTreeSet::new();
        let mut stack = vec![root];
        let mut visited = std::collections::HashSet::new();
        while let Some(id) = stack.pop() {
            if !visited.insert(id) {
                continue;
            }
            if let Some(cached) = memo.consts.get(&id) {
                out.extend(cached.iter().cloned());
                continue;
            }
            let node = self.node(id)?;
            match &node {
                Node::Const(n, _) => {
                    out.insert(self.name(*n)?.to_owned());
                }
                Node::Proj(t, _, _) => {
                    out.insert(self.name(*t)?.to_owned());
                }
                _ => {}
            }
            stack.extend(Self::children(&node));
        }
        let out: Vec<String> = out.into_iter().collect();
        memo.consts.insert(root, out.clone());
        Ok(out)
    }
}

#[derive(Default)]
struct Memo {
    exprs: HashMap<u64, [u8; 32]>,
    levels: HashMap<u64, [u8; 32]>,
    consts: HashMap<u64, Vec<String>>,
}

fn include_value(kind: DeclKind, name: &str, subjects: &BTreeSet<&str>, bound: bool) -> bool {
    match kind {
        DeclKind::Def => bound || !subjects.contains(name),
        DeclKind::Opaque => bound,
        DeclKind::Thm | DeclKind::Axiom | DeclKind::Quot | DeclKind::Inductive => false,
    }
}

fn decl_kind(line: &str) -> Option<DeclKind> {
    [
        ("{\"def\":", DeclKind::Def),
        ("{\"thm\":", DeclKind::Thm),
        ("{\"opaque\":", DeclKind::Opaque),
        ("{\"axiom\":", DeclKind::Axiom),
        ("{\"quot\":", DeclKind::Quot),
        ("{\"inductive\":", DeclKind::Inductive),
    ]
    .into_iter()
    .find_map(|(prefix, kind)| line.starts_with(prefix).then_some(kind))
}

fn decl_body(v: &Value, kind: DeclKind) -> Result<&Value, LangError> {
    let key = match kind {
        DeclKind::Def => "def",
        DeclKind::Thm => "thm",
        DeclKind::Opaque => "opaque",
        DeclKind::Axiom => "axiom",
        DeclKind::Quot => "quot",
        DeclKind::Inductive => "inductive",
    };
    v.get(key)
        .ok_or_else(|| error(format!("malformed leanexport `{key}` record")))
}

fn feed_len(hasher: &mut blake3::Hasher, len: usize) {
    hasher.update(&u64::try_from(len).unwrap_or(u64::MAX).to_le_bytes());
}

fn feed_str(hasher: &mut blake3::Hasher, text: &str) {
    feed_len(hasher, text.len());
    hasher.update(text.as_bytes());
}

/// Compute the statement digest and the Subject-bound digest of `targets` over one export.
///
/// `subject_roots` names the hidden Subject definitions whose bodies stay outside the statement
/// digest.
///
/// # Errors
/// Returns an error for malformed exports or targets missing from the export.
pub fn compute_export_digests(
    leanexport_ndjson: &str,
    targets: &[String],
    subject_roots: &[String],
) -> Result<ExportDigests, LangError> {
    ExportIndex::parse(leanexport_ndjson)?.digests(targets, subject_roots)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Minimal export: `Nat` as an axiom-typed sort, an exposed `spec : Nat → Nat`, a hidden
    /// Subject `impl : Nat → Nat` whose body is `body`, and theorem `t : impl = spec` with proof
    /// term `proof`.
    fn export(body: &str, proof: &str, binder: &str) -> String {
        format!(
            r#"{{"meta":{{"exporter":{{"name":"lean4export","version":"3.1.0"}}}}}}
{{"in":1,"str":{{"pre":0,"str":"Nat"}}}}
{{"in":2,"str":{{"pre":0,"str":"spec"}}}}
{{"in":3,"str":{{"pre":0,"str":"impl"}}}}
{{"in":4,"str":{{"pre":0,"str":"t"}}}}
{{"in":5,"str":{{"pre":0,"str":"{binder}"}}}}
{{"in":6,"str":{{"pre":0,"str":"Eq"}}}}
{{"in":7,"str":{{"pre":0,"str":"helper"}}}}
{{"in":8,"str":{{"pre":0,"str":"u"}}}}
{{"il":1,"succ":0}}
{{"ie":0,"sort":1}}
{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}}}
{{"const":{{"name":1,"us":[]}},"ie":1}}
{{"forallE":{{"binderInfo":"default","body":1,"name":5,"type":1}},"ie":2}}
{{"bvar":0,"ie":3}}
{{"lam":{{"binderInfo":"default","body":3,"name":5,"type":1}},"ie":4}}
{{"def":{{"all":[2],"hints":{{"regular":1}},"levelParams":[],"name":2,"safety":"safe","type":2,"value":4}}}}
{{"const":{{"name":7,"us":[]}},"ie":5}}
{{"lam":{{"binderInfo":"default","body":{body},"name":5,"type":1}},"ie":6}}
{{"def":{{"all":[3],"hints":{{"regular":1}},"levelParams":[],"name":3,"safety":"safe","type":2,"value":6}}}}
{{"def":{{"all":[7],"hints":{{"regular":1}},"levelParams":[],"name":7,"safety":"safe","type":1,"value":1}}}}
{{"const":{{"name":6,"us":[1]}},"ie":7}}
{{"const":{{"name":2,"us":[]}},"ie":8}}
{{"const":{{"name":3,"us":[]}},"ie":9}}
{{"app":{{"arg":8,"fn":7}},"ie":10}}
{{"app":{{"arg":9,"fn":10}},"ie":11}}
{{"axiom":{{"isUnsafe":false,"levelParams":[8],"name":6,"type":0}}}}
{{"natVal":"{proof}","ie":12}}
{{"thm":{{"all":[4],"levelParams":[],"name":4,"type":11,"value":12}}}}
"#
        )
    }

    fn digests(text: &str) -> ExportDigests {
        compute_export_digests(text, &["t".to_owned()], &["impl".to_owned()]).expect("digests")
    }

    #[test]
    fn stmt_digest_ignores_proofs_binder_names_and_hidden_subject_bodies() {
        let base = digests(&export("3", "0", "x"));
        let proof_edit = digests(&export("3", "1", "x"));
        let renamed = digests(&export("3", "0", "y"));
        let hidden_edit = digests(&export("5", "0", "x"));
        assert_eq!(base.stmt_digest, proof_edit.stmt_digest);
        assert_eq!(base.subject_bound_digest, proof_edit.subject_bound_digest);
        assert_eq!(base.stmt_digest, renamed.stmt_digest);
        assert_eq!(base.stmt_digest, hidden_edit.stmt_digest);
        assert_ne!(base.subject_bound_digest, hidden_edit.subject_bound_digest);
        assert!(base.stmt_cone.contains("spec") && base.stmt_cone.contains("impl"));
        assert!(!base.stmt_cone.contains("helper"));
        assert!(hidden_edit.subject_cone_len > base.stmt_cone.len());
        assert_eq!(base.per_target["t"], base.stmt_digest);
    }

    #[test]
    fn exposed_body_edits_change_the_statement_digest() {
        let base = export("5", "0", "x");
        let spec_edit = base.replace(
            r#""name":2,"safety":"safe","type":2,"value":4"#,
            r#""name":2,"safety":"safe","type":2,"value":6"#,
        );
        assert_ne!(digests(&base).stmt_digest, digests(&spec_edit).stmt_digest);
        let unhidden = compute_export_digests(&base, &["t".to_owned()], &[]).expect("digests");
        assert_ne!(unhidden.stmt_digest, digests(&base).stmt_digest);
        assert!(unhidden.stmt_cone.contains("helper"));
        assert!(!digests(&base).stmt_cone.contains("helper"));
    }

    #[test]
    fn missing_targets_and_constants_fail_closed() {
        let base = export("5", "0", "x");
        assert!(compute_export_digests(&base, &["missing".to_owned()], &[]).is_err());
        assert!(compute_export_digests(&base, &[], &[]).is_err());
        let helper = r#"{"def":{"all":[7],"hints":{"regular":1},"levelParams":[],"name":7,"safety":"safe","type":1,"value":1}}"#;
        assert!(base.contains(helper));
        let dangling = base.replace(helper, "");
        assert!(
            compute_export_digests(&dangling, &["t".to_owned()], &["impl".to_owned()]).is_err()
        );
        let broken = base.replace(r#"{"bvar":0,"ie":3}"#, r#"{"bvar":0,"ie":30}"#);
        assert!(compute_export_digests(&broken, &["t".to_owned()], &[]).is_err());
    }
}
