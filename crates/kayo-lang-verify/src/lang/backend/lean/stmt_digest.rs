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
//! fully qualified name. Names are hashed as tagged, length-prefixed component lists, so
//! `«Pkg.helper»` (one string component) and `Pkg.helper` (two) never collide, and a numeric
//! component never collides with a string component. Each constant contributes
//! `name ‖ local digest`; the aggregate digest hashes the targets and the cone sorted by their
//! (root-normalized) name encodings, so mutually recursive constants and inductive blocks need
//! no traversal order and a root-normalized digest does not depend on where the package root
//! sorts among other names. An export that declares one name twice is rejected.
//!
//! A root-normalized digest requires the package root to be a namespace owned by the package:
//! it must pass [`check_lean_root`], the export must not declare the bare root as a constant,
//! and no private declaration of a module outside the root may live in the root namespace.
//! When the caller passes the constants declared by the modules the package built, every
//! exported constant that carries the root must also be one of them, which needs no list of
//! core namespaces. Otherwise normalization would also rewrite constants of the Lean core
//! library, the Kayo prelude or an imported dependency (for example `Nat.succ` under the root
//! `Nat`, or `Break.runK.match_1` under the root `Break`) and mint a fresh digest for an
//! unchanged claim.

use super::v2::check_lean_root;
use crate::lang::span::LangError;
use kayo_cas_core::ContentDigest;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;

/// BLAKE3 derive-key context of the statement digest.
pub const STMT_DIGEST_CONTEXT: &str = "kayo/v2/StmtDigest/1";
/// BLAKE3 derive-key context of the Subject-bound digest.
pub const SUBJECT_BOUND_CONTEXT: &str = "kayo/v2/SubjectBound/1";
/// BLAKE3 derive-key context of the claim digest ([`claim_digest`]).
pub const CLAIM_DIGEST_CONTEXT: &str = "kayo/v2/ClaimDigest/1";
/// Placeholder that replaces the package root component in root-normalized digests.
pub const PACKAGE_ROOT_PLACEHOLDER: &str = "<pkg>";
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

/// One component of a hierarchical Lean name.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Deserialize)]
#[serde(untagged)]
pub enum NamePart {
    /// String component.
    Str(String),
    /// Numeric component.
    Num(u64),
}

/// Structural Lean name: its components from the root.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Deserialize)]
pub struct LeanName(pub Vec<NamePart>);

fn simple_part(part: &str) -> bool {
    let mut chars = part.chars();
    chars
        .next()
        .is_some_and(|c| c.is_alphabetic() || c == '_')
        && part.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?'))
}

impl LeanName {
    /// Parse the rendering of [`fmt::Display`]: components separated by `.`, a `«…»` component
    /// is one string component, and an unescaped all-digit component is numeric.
    #[must_use]
    pub fn parse(text: &str) -> Self {
        let mut parts = Vec::new();
        if text.is_empty() {
            return Self(parts);
        }
        let mut rest = text;
        loop {
            let (part, tail) = if let Some(after) = rest.strip_prefix('«') {
                match after.find('»') {
                    Some(end) => (
                        NamePart::Str(after[..end].to_owned()),
                        &after[end + '»'.len_utf8()..],
                    ),
                    None => (NamePart::Str(rest.to_owned()), ""),
                }
            } else {
                let end = rest.find('.').unwrap_or(rest.len());
                let seg = &rest[..end];
                let part = match seg.parse::<u64>() {
                    Ok(n) if !seg.is_empty() && seg.bytes().all(|b| b.is_ascii_digit()) => {
                        NamePart::Num(n)
                    }
                    _ => NamePart::Str(seg.to_owned()),
                };
                (part, &rest[end..])
            };
            parts.push(part);
            match tail.strip_prefix('.') {
                Some(next) => rest = next,
                None if tail.is_empty() => break,
                None => {
                    parts.push(NamePart::Str(tail.to_owned()));
                    break;
                }
            }
        }
        Self(parts)
    }

    fn child(&self, part: NamePart) -> Self {
        let mut parts = self.0.clone();
        parts.push(part);
        Self(parts)
    }

    fn feed(&self, hasher: &mut blake3::Hasher) {
        self.feed_rooted(hasher, None);
    }

    /// Indices of the components naming the package root: the first component, and for a
    /// private name `_private.<root>.<module…>.<n>.<name…>` the module root and the root of the
    /// name after the numeric component.
    fn root_slots(&self, root: &str) -> Vec<usize> {
        let is_root = |i: usize| matches!(self.0.get(i), Some(NamePart::Str(s)) if s == root);
        let mut slots = Vec::new();
        if matches!(self.0.first(), Some(NamePart::Str(s)) if s == "_private") {
            if is_root(1) {
                slots.push(1);
            }
            if let Some(n) = self.0.iter().position(|p| matches!(p, NamePart::Num(_)))
                && is_root(n + 1)
            {
                slots.push(n + 1);
            }
        } else if is_root(0) {
            slots.push(0);
        }
        slots
    }

    /// Feed the name, with every component naming the package `root` (see [`Self::root_slots`])
    /// replaced by a placeholder tag that no string or numeric component can produce.
    fn feed_rooted(&self, hasher: &mut blake3::Hasher, root: Option<&str>) {
        hasher.update(&self.rooted_key(root));
    }

    /// Canonical encoding fed by [`Self::feed_rooted`]: tagged, length-prefixed components with
    /// the package `root` slots replaced by the placeholder tag. It is injective for a fixed
    /// root, and it is identical for one claim emitted under any two package roots, so it is
    /// also the sort key of every set of names a digest aggregates.
    fn rooted_key(&self, root: Option<&str>) -> Vec<u8> {
        let slots = root.map(|r| self.root_slots(r)).unwrap_or_default();
        let mut out = Vec::new();
        push_len(&mut out, self.0.len());
        for (i, part) in self.0.iter().enumerate() {
            if slots.contains(&i) {
                out.push(2);
                push_str(&mut out, PACKAGE_ROOT_PLACEHOLDER);
                continue;
            }
            match part {
                NamePart::Str(s) => {
                    out.push(0);
                    push_str(&mut out, s);
                }
                NamePart::Num(n) => {
                    out.push(1);
                    out.extend_from_slice(&n.to_le_bytes());
                }
            }
        }
        out
    }
}

impl fmt::Display for LeanName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, part) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str(".")?;
            }
            match part {
                NamePart::Num(n) => write!(f, "{n}")?,
                NamePart::Str(s) if simple_part(s) => f.write_str(s)?,
                NamePart::Str(s) => write!(f, "«{s}»")?,
            }
        }
        Ok(())
    }
}

/// Render the name component `part` after the rendered prefix `pre`, escaping a string
/// component that is not a plain identifier.
#[must_use]
pub fn render_child(pre: &str, part: &NamePart) -> String {
    let leaf = LeanName(vec![part.clone()]).to_string();
    if pre.is_empty() {
        leaf
    } else {
        format!("{pre}.{leaf}")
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
    names: Vec<Option<LeanName>>,
    levels: Vec<Level>,
    exprs: Vec<usize>,
    decls: HashMap<LeanName, DeclRef>,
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
            names: vec![Some(LeanName::default())],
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
            let seg = s
                .get("str")
                .and_then(Value::as_str)
                .ok_or_else(|| error(format!("malformed name record {line}")))?;
            self.name(field_u64(s, "pre")?)?
                .child(NamePart::Str(seg.to_owned()))
        } else if let Some(n) = v.get("num") {
            let i = field_u64(n, "i")?;
            self.name(field_u64(n, "pre")?)?.child(NamePart::Num(i))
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
            let name = self.name(id)?.clone();
            if self.decls.contains_key(&name) {
                return Err(error(format!(
                    "leanexport declares `{name}` more than once"
                )));
            }
            self.decls.insert(name, DeclRef { kind, line: at });
        }
        Ok(())
    }

    fn name(&self, id: u64) -> Result<&LeanName, LangError> {
        self.names
            .get(index(id)?)
            .and_then(Option::as_ref)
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
        self.decls.contains_key(&LeanName::parse(name))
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

    fn decl_value(&self, name: &LeanName) -> Result<(DeclKind, Value), LangError> {
        let decl = self
            .decls
            .get(name)
            .ok_or_else(|| error(format!("leanexport lacks constant `{name}`")))?;
        let v: Value =
            serde_json::from_str(self.lines[decl.line]).map_err(|e| error(e.to_string()))?;
        Ok((decl.kind, v))
    }

    /// Policy violations of every exported declaration, in any namespace: non-`safe`
    /// definitions, `opaque` constants whose rendered name is not in `permitted_opaques`, axioms
    /// other than `permitted_axioms`, and unsafe inductive types.
    ///
    /// # Errors
    /// Returns an error for malformed declaration records.
    pub fn package_violations(
        &self,
        permitted_opaques: &BTreeSet<String>,
        permitted_axioms: &[&str],
    ) -> Result<Vec<String>, LangError> {
        let mut out = BTreeSet::new();
        for (name, decl) in &self.decls {
            let rendered = name.to_string();
            let v: Value =
                serde_json::from_str(self.lines[decl.line]).map_err(|e| error(e.to_string()))?;
            let body = decl_body(&v, decl.kind)?;
            match decl.kind {
                DeclKind::Def if body.get("safety").and_then(Value::as_str) != Some("safe") => {
                    out.insert(format!("non-safe definition `{name}`"));
                }
                DeclKind::Opaque if !permitted_opaques.contains(&rendered) => {
                    out.insert(format!("opaque or partial declaration `{name}`"));
                }
                DeclKind::Axiom if !permitted_axioms.contains(&rendered.as_str()) => {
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
        self.digests_in(targets, subject_roots, None)
    }

    /// [`Self::digests`] with every reference to the Lean package `root` normalized to
    /// [`PACKAGE_ROOT_PLACEHOLDER`], so the digests of one claim do not depend on the package
    /// name it was emitted under. `per_target` and `stmt_cone` keep the exact names.
    ///
    /// # Errors
    /// Returns an error when a target or a referenced constant is missing from the export.
    pub fn root_normalized_digests(
        &self,
        targets: &[String],
        subject_roots: &[String],
        root: &str,
    ) -> Result<ExportDigests, LangError> {
        self.root_normalized_digests_owned(targets, subject_roots, root, None)
    }

    /// [`Self::root_normalized_digests`] that also requires every exported constant whose name
    /// carries the package `root` (as its first component, or as the module or name root of a
    /// private name) to be one of `package_owned`, the constants declared by the modules the
    /// package itself built.
    ///
    /// # Errors
    /// Returns an error when the root is not owned by the package, or when a target or a
    /// referenced constant is missing from the export.
    pub fn root_normalized_digests_owned(
        &self,
        targets: &[String],
        subject_roots: &[String],
        root: &str,
        package_owned: Option<&BTreeSet<LeanName>>,
    ) -> Result<ExportDigests, LangError> {
        self.check_package_root(root, package_owned)?;
        self.digests_in(targets, subject_roots, Some(root))
    }

    /// Checks that the package `root` is a namespace the package owns (see the module
    /// documentation), so that normalizing it rewrites only package constants. With
    /// `package_owned`, every exported constant that carries the root must be one of them.
    fn check_package_root(
        &self,
        root: &str,
        package_owned: Option<&BTreeSet<LeanName>>,
    ) -> Result<(), LangError> {
        check_lean_root(root).map_err(error)?;
        let bare = LeanName(vec![NamePart::Str(root.to_owned())]);
        if self.decls.contains_key(&bare) {
            return Err(error(format!(
                "the export declares the package root `{root}` as a constant; a package root must be a namespace"
            )));
        }
        let mut foreign: Vec<String> = self
            .decls
            .keys()
            .filter(|name| {
                let slots = name.root_slots(root);
                matches!(name.0.first(), Some(NamePart::Str(s)) if s == "_private")
                    && !slots.is_empty()
                    && !slots.contains(&1)
            })
            .map(ToString::to_string)
            .collect();
        if !foreign.is_empty() {
            foreign.sort_unstable();
            return Err(error(format!(
                "modules outside the package root `{root}` declare into its namespace: {}",
                foreign.join(", ")
            )));
        }
        package_owned.map_or(Ok(()), |owned| self.check_root_ownership(root, owned))
    }

    /// Checks that every exported constant whose name carries the package `root` is one of
    /// `owned`, the constants declared by the modules the package built.
    fn check_root_ownership(
        &self,
        root: &str,
        owned: &BTreeSet<LeanName>,
    ) -> Result<(), LangError> {
        let mut foreign: Vec<String> = self
            .decls
            .keys()
            .filter(|name| !name.root_slots(root).is_empty() && !owned.contains(*name))
            .map(ToString::to_string)
            .collect();
        if foreign.is_empty() {
            return Ok(());
        }
        foreign.sort_unstable();
        Err(error(format!(
            "package root `{root}` collides with foreign/imported constant(s) that the package did not declare: {}",
            foreign.join(", ")
        )))
    }

    fn digests_in(
        &self,
        targets: &[String],
        subject_roots: &[String],
        root: Option<&str>,
    ) -> Result<ExportDigests, LangError> {
        let subjects: BTreeSet<LeanName> =
            subject_roots.iter().map(|s| LeanName::parse(s)).collect();
        let mut memo = Memo {
            root: root.map(str::to_owned),
            ..Memo::default()
        };
        let mut sorted: Vec<LeanName> = targets.iter().map(|t| LeanName::parse(t)).collect();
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
            let one = [target.clone()];
            let cone = self.cone(&one, &subjects, false, &mut memo)?;
            let digest = self.aggregate(
                STMT_DIGEST_CONTEXT,
                &one,
                &cone,
                &subjects,
                false,
                &mut memo,
            )?;
            per_target.insert(target.to_string(), digest);
        }
        Ok(ExportDigests {
            stmt_digest,
            subject_bound_digest,
            per_target,
            stmt_cone: stmt_cone.iter().map(ToString::to_string).collect(),
            subject_cone_len: bound_cone.len(),
        })
    }

    /// Constants reached from the types of `roots` (and from bodies as described in the module
    /// documentation).
    fn cone(
        &self,
        roots: &[LeanName],
        subjects: &BTreeSet<LeanName>,
        bound: bool,
        memo: &mut Memo,
    ) -> Result<BTreeSet<LeanName>, LangError> {
        let mut seen = BTreeSet::new();
        let mut work: Vec<LeanName> = roots.to_vec();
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
                        seen.insert(self.name(field_u64(item, "name")?)?.clone());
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
        targets: &[LeanName],
        cone: &BTreeSet<LeanName>,
        subjects: &BTreeSet<LeanName>,
        bound: bool,
        memo: &mut Memo,
    ) -> Result<ContentDigest, LangError> {
        let mut target_keys: Vec<Vec<u8>> = targets.iter().map(|t| memo.name_key(t)).collect();
        target_keys.sort_unstable();
        target_keys.dedup();
        let mut entries = Vec::with_capacity(cone.len());
        for name in cone {
            entries.push((memo.name_key(name), self.decl_digest(name, subjects, bound, memo)?));
        }
        entries.sort_unstable();
        let mut hasher = blake3::Hasher::new_derive_key(context);
        feed_len(&mut hasher, target_keys.len());
        for key in &target_keys {
            hasher.update(key);
        }
        feed_len(&mut hasher, entries.len());
        for (key, digest) in &entries {
            hasher.update(key);
            hasher.update(digest);
        }
        Ok(ContentDigest::from_bytes(*hasher.finalize().as_bytes()))
    }

    fn decl_digest(
        &self,
        name: &LeanName,
        subjects: &BTreeSet<LeanName>,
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
                    memo.feed_name(self.name(field_u64(item, "name")?)?, &mut hasher);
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
        memo.feed_name(name, &mut hasher);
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
            self.name(id)?.feed(hasher);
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
                self.name(n)?.feed(&mut hasher);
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
                        memo.feed_name(self.name(*n)?, &mut hasher);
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
                        memo.feed_name(self.name(*t)?, &mut hasher);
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
    fn consts(&self, root: u64, memo: &mut Memo) -> Result<Vec<LeanName>, LangError> {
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
                    out.insert(self.name(*n)?.clone());
                }
                Node::Proj(t, _, _) => {
                    out.insert(self.name(*t)?.clone());
                }
                _ => {}
            }
            stack.extend(Self::children(&node));
        }
        let out: Vec<LeanName> = out.into_iter().collect();
        memo.consts.insert(root, out.clone());
        Ok(out)
    }
}

#[derive(Default)]
struct Memo {
    /// Package root normalized to [`PACKAGE_ROOT_PLACEHOLDER`], if any.
    root: Option<String>,
    exprs: HashMap<u64, [u8; 32]>,
    levels: HashMap<u64, [u8; 32]>,
    consts: HashMap<u64, Vec<LeanName>>,
}

impl Memo {
    fn feed_name(&self, name: &LeanName, hasher: &mut blake3::Hasher) {
        name.feed_rooted(hasher, self.root.as_deref());
    }

    fn name_key(&self, name: &LeanName) -> Vec<u8> {
        name.rooted_key(self.root.as_deref())
    }
}

fn include_value(
    kind: DeclKind,
    name: &LeanName,
    subjects: &BTreeSet<LeanName>,
    bound: bool,
) -> bool {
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

fn len_bytes(len: usize) -> [u8; 8] {
    u64::try_from(len).unwrap_or(u64::MAX).to_le_bytes()
}

fn feed_len(hasher: &mut blake3::Hasher, len: usize) {
    hasher.update(&len_bytes(len));
}

fn feed_str(hasher: &mut blake3::Hasher, text: &str) {
    feed_len(hasher, text.len());
    hasher.update(text.as_bytes());
}

fn push_len(out: &mut Vec<u8>, len: usize) {
    out.extend_from_slice(&len_bytes(len));
}

fn push_str(out: &mut Vec<u8>, text: &str) {
    push_len(out, text.len());
    out.extend_from_slice(text.as_bytes());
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

/// Claim digest of a frozen statement: the root-normalized
/// ([`ExportIndex::root_normalized_digests`]) statement digest and both Subject-bound digests.
/// It identifies the claim independently of the Lean package name it was emitted under.
#[must_use]
pub fn claim_digest(
    stmt_digest: &ContentDigest,
    subject_bound_impl: &ContentDigest,
    subject_bound_spec: &ContentDigest,
) -> ContentDigest {
    let mut hasher = blake3::Hasher::new_derive_key(CLAIM_DIGEST_CONTEXT);
    for d in [stmt_digest, subject_bound_impl, subject_bound_spec] {
        hasher.update(d.as_bytes());
    }
    ContentDigest::from_bytes(*hasher.finalize().as_bytes())
}

/// [`compute_export_digests`] normalized to the Lean package `root`
/// ([`ExportIndex::root_normalized_digests`]).
///
/// # Errors
/// Returns an error for malformed exports or targets missing from the export.
pub fn compute_claim_digests(
    leanexport_ndjson: &str,
    targets: &[String],
    subject_roots: &[String],
    root: &str,
) -> Result<ExportDigests, LangError> {
    ExportIndex::parse(leanexport_ndjson)?.root_normalized_digests(targets, subject_roots, root)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt::Write as _;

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

    fn rooted(text: &str, pkg: &str) -> String {
        let mut out = text.replacen(
            "\n{\"in\":1,",
            &format!("\n{{\"in\":20,\"str\":{{\"pre\":0,\"str\":\"{pkg}\"}}}}\n{{\"in\":1,"),
            1,
        );
        for name in ["spec", "impl", "t", "helper"] {
            out = out.replace(
                &format!("\"pre\":0,\"str\":\"{name}\""),
                &format!("\"pre\":20,\"str\":\"{name}\""),
            );
        }
        out
    }

    /// [`rooted`] with the frozen theorem also stating over the prelude constant
    /// `KayoPrelude.lift`, so `Eq`, `Nat` and a `KayoPrelude` constant all sit in the cone.
    fn with_prelude(text: &str) -> String {
        let thm = r#"{"thm":{"all":[4],"levelParams":[],"name":4,"type":11,"value":12}}"#;
        assert!(text.contains(thm));
        text.replacen(
            "\n{\"in\":1,",
            "\n{\"in\":21,\"str\":{\"pre\":0,\"str\":\"KayoPrelude\"}}\n{\"in\":22,\"str\":{\"pre\":21,\"str\":\"lift\"}}\n{\"in\":1,",
            1,
        )
        .replace(
            thm,
            r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":22,"type":1}}
{"const":{"name":22,"us":[]},"ie":13}
{"app":{"arg":13,"fn":11},"ie":14}
{"thm":{"all":[4],"levelParams":[],"name":4,"type":14,"value":12}}"#,
        )
    }

    /// Exact and claim digests of the rooted export under `pkg`, plus the verdict digest of a
    /// certificate over them.
    fn rooted_claim(body: &str, pkg: &str) -> (ExportDigests, ContentDigest, ContentDigest) {
        use crate::lang::v2_store::{JudgeKey, ObligationKey, ToolchainDigest};
        let text = with_prelude(&rooted(&export(body, "0", "x"), pkg));
        let targets = [format!("{pkg}.t")];
        let subjects = [format!("{pkg}.impl")];
        let exact = compute_export_digests(&text, &targets, &subjects).expect("digests");
        let claim = compute_claim_digests(&text, &targets, &subjects, pkg).expect("digests");
        for c in ["Eq", "Nat", "KayoPrelude.lift", &format!("{pkg}.spec")] {
            assert!(claim.stmt_cone.contains(c), "{c} not in {:?}", claim.stmt_cone);
        }
        let claim_d = claim_digest(
            &claim.stmt_digest,
            &claim.subject_bound_digest,
            &claim.subject_bound_digest,
        );
        let verdict = JudgeKey {
            stmt_digest: exact.stmt_digest,
            subject_bound_impl: exact.subject_bound_digest,
            subject_bound_spec: exact.subject_bound_digest,
            claim_digest: claim_d,
            obligation: ObligationKey::Generic,
            toolchain_id: ToolchainDigest::from_lean_toolchain(ContentDigest::from_bytes([7; 32])),
            comparator_cfg_digest: ContentDigest::from_bytes([9; 32]),
            import_pins: Vec::new(),
        }
        .verdict_digest();
        (claim, claim_d, verdict)
    }

    #[test]
    fn claim_digests_do_not_depend_on_the_package_root_name() {
        let roots = ["Counter", "Counter2", "Abc", "Zeta"];
        let (base, base_claim, base_verdict) = rooted_claim("3", "Counter");
        for pkg in roots {
            let (claim, claim_d, verdict) = rooted_claim("3", pkg);
            assert_eq!(claim.stmt_digest, base.stmt_digest, "{pkg}");
            assert_eq!(claim.subject_bound_digest, base.subject_bound_digest, "{pkg}");
            assert_eq!(claim_d, base_claim, "{pkg}");
            assert_eq!(verdict, base_verdict, "{pkg}");
        }
        let exact = |pkg: &str| {
            let text = with_prelude(&rooted(&export("3", "0", "x"), pkg));
            compute_export_digests(&text, &[format!("{pkg}.t")], &[format!("{pkg}.impl")])
                .expect("digests")
                .stmt_digest
        };
        assert_ne!(exact("Abc"), exact("Zeta"), "exact digests keep the package name");
        assert_ne!(exact("Counter"), base.stmt_digest);
        let (edited, edited_claim, edited_verdict) = rooted_claim("5", "Zeta");
        assert_eq!(edited.stmt_digest, base.stmt_digest);
        assert_ne!(
            edited.subject_bound_digest, base.subject_bound_digest,
            "a hidden body edit still changes the claim"
        );
        assert_ne!(edited_claim, base_claim);
        assert_ne!(edited_verdict, base_verdict);
    }

    #[test]
    fn package_roots_naming_core_namespaces_fail_closed() {
        let text = with_prelude(&rooted(&export("3", "0", "x"), "Counter"));
        let targets = ["Counter.t".to_owned()];
        let subjects = ["Counter.impl".to_owned()];
        let nat = "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Nat\"}}\n";
        let succ = text.replacen(
            nat,
            &format!("{nat}{{\"in\":23,\"str\":{{\"pre\":1,\"str\":\"succ\"}}}}\n"),
            1,
        ) + r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":23,"type":2}}
"#;
        let index = ExportIndex::parse(&succ).expect("parse");
        assert!(index.declares("Nat") && index.declares("Nat.succ"));
        for root in ["Nat", "Eq", "KayoPrelude", "Function", "counter", ""] {
            let err = compute_claim_digests(&succ, &targets, &subjects, root)
                .err()
                .unwrap_or_else(|| panic!("root `{root}` must fail closed"))
                .to_string();
            assert!(err.contains("package name"), "{root}: {err}");
        }
        assert!(compute_claim_digests(&succ, &targets, &subjects, "Counter").is_ok());

        let renamed = succ.replace(
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":1,"str":{"pre":0,"str":"Natural"}}"#,
        );
        let err = compute_claim_digests(&renamed, &targets, &subjects, "Natural")
            .expect_err("a root declared as a bare constant fails closed even when unreserved")
            .to_string();
        assert!(err.contains("must be a namespace"), "{err}");
        assert!(compute_claim_digests(&renamed, &targets, &subjects, "Counter").is_ok());

        let private = text.replacen(
            "\n{\"in\":1,",
            "\n{\"in\":24,\"str\":{\"pre\":0,\"str\":\"_private\"}}\n{\"in\":25,\"str\":{\"pre\":24,\"str\":\"Init\"}}\n{\"in\":26,\"num\":{\"pre\":25,\"i\":0}}\n{\"in\":27,\"str\":{\"pre\":26,\"str\":\"Counter\"}}\n{\"in\":28,\"str\":{\"pre\":27,\"str\":\"aux\"}}\n{\"in\":1,",
            1,
        ) + r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":28,"type":0}}
"#;
        let err = compute_claim_digests(&private, &targets, &subjects, "Counter")
            .expect_err("foreign private declaration")
            .to_string();
        assert!(err.contains("_private.Init.0.Counter.aux"), "{err}");
        let own = private.replace(
            r#"{"in":25,"str":{"pre":24,"str":"Init"}}"#,
            r#"{"in":25,"str":{"pre":24,"str":"Counter"}}"#,
        );
        assert!(compute_claim_digests(&own, &targets, &subjects, "Counter").is_ok());
    }

    /// `text` with one more axiom, named by the string components `parts`.
    fn with_foreign(text: &str, parts: &[&str]) -> String {
        let mut names = String::new();
        let mut pre = 0;
        for (i, part) in parts.iter().enumerate() {
            let id = 40 + i;
            writeln!(names, r#"{{"in":{id},"str":{{"pre":{pre},"str":"{part}"}}}}"#).expect("write");
            pre = id;
        }
        text.replacen("\n{\"in\":1,", &format!("\n{names}{{\"in\":1,"), 1)
            + &format!(
                "{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":{pre},\"type\":0}}}}\n"
            )
    }

    fn owned(pkg: &str, names: &[&str]) -> BTreeSet<LeanName> {
        names
            .iter()
            .map(|n| LeanName::parse(&format!("{pkg}.{n}")))
            .collect()
    }

    const PACKAGE_DECLS: [&str; 4] = ["spec", "impl", "t", "helper"];

    #[test]
    fn package_roots_colliding_with_foreign_constants_fail_closed_structurally() {
        for (root, foreign) in [
            ("Pi", &["Pi", "instInhabited"][..]),
            ("Break", &["Break", "runK", "match_1"][..]),
            ("Relation", &["Relation", "TransGen"][..]),
            ("Ghost", &["Ghost", "imported"][..]),
        ] {
            let text = with_foreign(&with_prelude(&rooted(&export("3", "0", "x"), root)), foreign);
            let index = ExportIndex::parse(&text).expect("parse");
            let foreign = foreign.join(".");
            assert!(index.declares(&foreign), "{foreign}");
            let mine = owned(root, &PACKAGE_DECLS);
            let err = index
                .check_root_ownership(root, &mine)
                .expect_err("a foreign constant under the root fails closed")
                .to_string();
            assert!(err.contains("foreign/imported") && err.contains(&foreign), "{root}: {err}");
            let targets = [format!("{root}.t")];
            let subjects = [format!("{root}.impl")];
            assert!(
                index
                    .root_normalized_digests_owned(&targets, &subjects, root, Some(&mine))
                    .is_err(),
                "{root}"
            );
        }
        let text = with_prelude(&rooted(&export("3", "0", "x"), "Ghost"));
        let index = ExportIndex::parse(&text).expect("parse");
        let targets = ["Ghost.t".to_owned()];
        let subjects = ["Ghost.impl".to_owned()];
        assert!(check_lean_root("Ghost").is_ok(), "Ghost needs no reservation");
        let err = index
            .root_normalized_digests_owned(
                &targets,
                &subjects,
                "Ghost",
                Some(&owned("Ghost", &["spec", "impl", "t"])),
            )
            .expect_err("an exported root constant the package did not declare fails closed")
            .to_string();
        assert!(err.contains("foreign/imported") && err.contains("Ghost.helper"), "{err}");
        assert!(
            index
                .root_normalized_digests_owned(
                    &targets,
                    &subjects,
                    "Ghost",
                    Some(&owned("Ghost", &PACKAGE_DECLS))
                )
                .is_ok()
        );
        for root in ["Pi", "Break", "Relation", "Continue", "EarlyReturn", "Runtime"] {
            assert!(check_lean_root(root).is_err(), "{root} must be reserved");
        }
    }

    #[test]
    fn owned_package_roots_keep_claim_digests_independent_of_the_root_name() {
        let claim = |pkg: &str| {
            let text = with_prelude(&rooted(&export("3", "0", "x"), pkg));
            ExportIndex::parse(&text)
                .expect("parse")
                .root_normalized_digests_owned(
                    &[format!("{pkg}.t")],
                    &[format!("{pkg}.impl")],
                    pkg,
                    Some(&owned(pkg, &PACKAGE_DECLS)),
                )
                .expect("an owned root normalizes")
        };
        let (counter, zeta) = (claim("Counter"), claim("Zeta"));
        assert_eq!(counter.stmt_digest, zeta.stmt_digest);
        assert_eq!(counter.subject_bound_digest, zeta.subject_bound_digest);
        let unowned = rooted(&export("3", "0", "x"), "Counter");
        let plain = compute_claim_digests(
            &with_prelude(&unowned),
            &["Counter.t".to_owned()],
            &["Counter.impl".to_owned()],
            "Counter",
        )
        .expect("digests");
        assert_eq!(plain.stmt_digest, counter.stmt_digest);
    }

    #[test]
    fn root_normalization_covers_private_names_and_only_root_slots() {
        let slots = |n: &str| LeanName::parse(n).root_slots("Counter");
        assert_eq!(slots("Counter.Spec.Counter.step"), [0]);
        assert_eq!(slots("_private.Counter.Impl.0.Counter.Impl.helper"), [1, 4]);
        assert_eq!(slots("Other.Counter"), Vec::<usize>::new());
        assert_eq!(slots("«<pkg>».x"), Vec::<usize>::new());
        let feed = |n: &str, root: Option<&str>| {
            let mut h = blake3::Hasher::new();
            LeanName::parse(n).feed_rooted(&mut h, root);
            *h.finalize().as_bytes()
        };
        assert_eq!(
            feed("Counter.Spec.x", Some("Counter")),
            feed("Counter2.Spec.x", Some("Counter2"))
        );
        assert_ne!(
            feed("Counter.Spec.x", Some("Counter")),
            feed("«<pkg>».Spec.x", Some("Counter2")),
            "the placeholder is not a string component"
        );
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

    fn helper_export(defs: &[(u64, &str)], referenced: u64) -> String {
        let mut out = String::from(
            r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"Nat"}}
{"in":2,"str":{"pre":0,"str":"Pkg"}}
{"in":3,"str":{"pre":2,"str":"helper"}}
{"in":4,"str":{"pre":0,"str":"Pkg.helper"}}
{"in":5,"str":{"pre":0,"str":"t"}}
{"in":6,"num":{"pre":2,"i":1}}
{"in":7,"str":{"pre":2,"str":"1"}}
{"il":1,"succ":0}
{"ie":0,"sort":1}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
{"const":{"name":1,"us":[]},"ie":1}
{"natVal":"0","ie":2}
{"natVal":"1","ie":3}
"#,
        );
        for (name, value) in defs {
            let value = if *value == "zero" { 2 } else { 3 };
            let _ = writeln!(
                out,
                "{{\"def\":{{\"all\":[{name}],\"hints\":{{\"regular\":1}},\"levelParams\":[],\"name\":{name},\"safety\":\"safe\",\"type\":1,\"value\":{value}}}}}"
            );
        }
        let _ = writeln!(
            out,
            "{{\"const\":{{\"name\":{referenced},\"us\":[]}},\"ie\":4}}\n{{\"thm\":{{\"all\":[5],\"levelParams\":[],\"name\":5,\"type\":4,\"value\":2}}}}"
        );
        out
    }

    fn t_digests(text: &str) -> ExportDigests {
        compute_export_digests(text, &["t".to_owned()], &[]).expect("digests")
    }

    #[test]
    fn escaped_single_component_names_never_collide_with_dotted_names() {
        let two_part = t_digests(&helper_export(&[(3, "zero")], 3));
        let one_part = t_digests(&helper_export(&[(4, "zero")], 4));
        assert_ne!(two_part.stmt_digest, one_part.stmt_digest);
        assert_ne!(two_part.subject_bound_digest, one_part.subject_bound_digest);
        assert!(two_part.stmt_cone.contains("Pkg.helper"));
        assert!(one_part.stmt_cone.contains("«Pkg.helper»"));
        assert!(!one_part.stmt_cone.contains("Pkg.helper"));

        let both = helper_export(&[(3, "zero"), (4, "one")], 3);
        let index = ExportIndex::parse(&both).expect("distinct structural names");
        assert!(index.declares("Pkg.helper") && index.declares("«Pkg.helper»"));
        assert_eq!(t_digests(&both).stmt_digest, two_part.stmt_digest);
        let impostor_first = helper_export(&[(4, "one"), (3, "zero")], 3);
        assert_eq!(t_digests(&impostor_first).stmt_digest, two_part.stmt_digest);
        let edited = t_digests(&helper_export(&[(3, "one"), (4, "zero")], 3));
        assert_ne!(edited.stmt_digest, two_part.stmt_digest);

        let numeric = t_digests(&helper_export(&[(6, "zero")], 6));
        let string = t_digests(&helper_export(&[(7, "zero")], 7));
        assert_ne!(numeric.stmt_digest, string.stmt_digest);
        assert!(numeric.stmt_cone.contains("Pkg.1") && string.stmt_cone.contains("Pkg.«1»"));
    }

    #[test]
    fn duplicate_declaration_records_are_rejected() {
        let dup = helper_export(&[(3, "zero"), (3, "one")], 3);
        let err = ExportIndex::parse(&dup)
            .err()
            .expect("duplicate record")
            .to_string();
        assert!(err.contains("more than once"), "{err}");
    }

    #[test]
    fn lean_names_parse_and_render_structurally() {
        for (text, parts) in [
            (
                "Pkg.helper",
                vec![
                    NamePart::Str("Pkg".to_owned()),
                    NamePart::Str("helper".to_owned()),
                ],
            ),
            ("«Pkg.helper»", vec![NamePart::Str("Pkg.helper".to_owned())]),
            (
                "Pkg.1",
                vec![NamePart::Str("Pkg".to_owned()), NamePart::Num(1)],
            ),
            (
                "Pkg.«1»",
                vec![
                    NamePart::Str("Pkg".to_owned()),
                    NamePart::Str("1".to_owned()),
                ],
            ),
            (
                "A.«b c».d",
                vec![
                    NamePart::Str("A".to_owned()),
                    NamePart::Str("b c".to_owned()),
                    NamePart::Str("d".to_owned()),
                ],
            ),
        ] {
            let name = LeanName::parse(text);
            assert_eq!(name.0, parts, "{text}");
            assert_eq!(name.to_string(), text);
        }
    }

    #[test]
    fn package_violations_cover_every_namespace() {
        let export = helper_export(&[(3, "zero")], 3)
            .replace(r#""name":3,"safety":"safe""#, r#""name":3,"safety":"unsafe""#)
            + r#"{"opaque":{"all":[4],"isUnsafe":false,"levelParams":[],"name":4,"type":1,"value":2}}
"#;
        let index = ExportIndex::parse(&export).expect("parse");
        let permitted = BTreeSet::from(["Nat".to_owned()]);
        let violations = index
            .package_violations(&BTreeSet::new(), &["Nat"])
            .expect("violations");
        assert!(violations.iter().any(|v| v.contains("non-safe definition `Pkg.helper`")));
        assert!(violations.iter().any(|v| v.contains("opaque or partial declaration `«Pkg.helper»`")));
        assert!(!violations.iter().any(|v| v.contains("axiom")));
        let strict = index
            .package_violations(&permitted, &[])
            .expect("violations");
        assert!(strict.iter().any(|v| v == "axiom `Nat`"), "{strict:?}");
        let mut stdlib = BTreeSet::new();
        stdlib.insert("Pkg.helper".to_owned());
        let rendered = index.package_violations(&stdlib, &["Nat"]).expect("violations");
        assert!(
            rendered.iter().any(|v| v.contains("`«Pkg.helper»`")),
            "a dotted permitted opaque must not admit the escaped single-component name: {rendered:?}"
        );
    }
}
