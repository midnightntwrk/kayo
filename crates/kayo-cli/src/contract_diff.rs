//! Mechanical `.kayo` contract diff (`contract-diff.kayo`).
//!
//! Only Reviewed contract items are compared: `abi`, `effect`, `pub transparent fn` (a
//! `disclosed` projection is a transparent `fn` that takes a `Trace<_>`), `relation`, the
//! specification `machine` of every refinement, `refinement`, `premise`, `law_group`, and every
//! `struct`/`enum` reachable from those items. An item changes exactly when its interface or
//! local semantic digest changes, so formatting, hidden Subject bodies (opaque `fn`s and the
//! callees of transparent ones) and proofs never appear; a refinement whose relation, spec
//! machine, or types change shows those items. Items are
//! rendered from their exact source text; the file contains only comments, so it always lexes as
//! `.kayo`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use kayo_cas_core::v2::EdgeSet;
use kayo_dsl::lang::ast::TypeExpr;
use kayo_dsl::lang::core_hash::DefDigest;
use kayo_dsl::lang::core_ir::{DeclKey, DeclNamespace};
use serde::Serialize;

use crate::v2_pkg::{LoadedPackage, b3};

/// Reviewed item kinds in rendering order.
pub const REVIEWED_KINDS: [&str; 10] = [
    "abi",
    "effect",
    "pub transparent fn",
    "disclosed",
    "relation",
    "spec machine",
    "type",
    "refinement",
    "premise",
    "law_group",
];

/// Change of one Reviewed item.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ContractChange {
    /// `added`, `removed`, or `changed`.
    pub change: &'static str,
    /// Reviewed kind.
    pub kind: &'static str,
    /// `pkg::module::name`.
    pub path: String,
    /// Whether the interface digest changed.
    pub interface_changed: bool,
    /// Whether the local semantic digest changed.
    pub semantic_changed: bool,
    /// Base digests.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub base: Option<String>,
    /// Head digests.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub head: Option<String>,
    /// Base source.
    #[serde(skip)]
    pub base_src: Option<String>,
    /// Head source.
    #[serde(skip)]
    pub head_src: Option<String>,
}

/// Contract diff between a base and a head package.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ContractDiff {
    /// Base package name.
    pub base_package: String,
    /// Head package name.
    pub head_package: String,
    /// Base World-1 digest.
    pub base_world1: String,
    /// Head World-1 digest.
    pub head_world1: String,
    /// Reviewed items compared.
    pub reviewed: usize,
    /// Unchanged Reviewed items.
    pub unchanged: usize,
    /// Changes in kind, then path order.
    pub changes: Vec<ContractChange>,
}

struct Item {
    kind: &'static str,
    digest: DefDigest,
    src: Option<String>,
}

/// Whether `ty` mentions a `Trace<_>`.
fn mentions_trace(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Trace(_) => true,
        TypeExpr::Option(t) | TypeExpr::List(t) | TypeExpr::Set(t) | TypeExpr::Pool(t) => {
            mentions_trace(t)
        }
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            mentions_trace(a) || mentions_trace(b)
        }
        TypeExpr::Named(_, args) => args.iter().any(mentions_trace),
        _ => false,
    }
}

/// Machines that are the specification side of some refinement.
fn spec_machines(pkg: &LoadedPackage) -> BTreeSet<String> {
    pkg.core
        .refinements
        .iter()
        .filter_map(|r| match &r.spec_ty {
            TypeExpr::Named(n, _) => Some(n.clone()),
            _ => None,
        })
        .collect()
}

fn reviewed_kind(
    pkg: &LoadedPackage,
    key: &DeclKey,
    specs: &BTreeSet<String>,
) -> Option<&'static str> {
    match key.0 {
        DeclNamespace::Abi => Some("abi"),
        DeclNamespace::Effect => Some("effect"),
        DeclNamespace::Refinement => Some("refinement"),
        DeclNamespace::LawGroup => Some("law_group"),
        DeclNamespace::Relation => Some("relation"),
        DeclNamespace::Machine => specs.contains(&key.1).then_some("spec machine"),
        DeclNamespace::Law => pkg
            .core
            .laws
            .iter()
            .any(|l| l.name == key.1 && l.is_premise)
            .then_some("premise"),
        DeclNamespace::Value => pkg
            .core
            .fns
            .iter()
            .find(|f| f.name == key.1 && f.is_transparent)
            .map(|f| {
                if f.params.iter().any(|p| mentions_trace(&p.ty)) {
                    "disclosed"
                } else {
                    "pub transparent fn"
                }
            }),
        _ => None,
    }
}

/// Reviewed items of the root package and of every pinned dependency declaration.
fn reviewed_items(pkg: &LoadedPackage) -> BTreeMap<String, Item> {
    let mut scope: Vec<DeclKey> = pkg
        .table
        .defs
        .keys()
        .filter(|k| pkg.is_root(k))
        .cloned()
        .collect();
    let roots: Vec<DeclKey> = scope.clone();
    scope.extend(pkg.import_pins(&roots).iter().filter_map(|p| pkg.pin_key(p)));
    let specs = spec_machines(pkg);
    let reviewed: Vec<DeclKey> = scope
        .iter()
        .filter(|k| reviewed_kind(pkg, k, &specs).is_some())
        .cloned()
        .collect();
    let types: BTreeSet<DeclKey> = pkg
        .table
        .reach(&reviewed, EdgeSet::IFACE | EdgeSet::SEM | EdgeSet::REF_SPEC)
        .into_keys()
        .filter(|k| k.0 == DeclNamespace::Type)
        .collect();
    let sources = pkg.sources();
    let mut out = BTreeMap::new();
    for key in reviewed.into_iter().chain(types) {
        let kind = if key.0 == DeclNamespace::Type {
            Some("type")
        } else {
            reviewed_kind(pkg, &key, &specs)
        };
        let (Some(kind), Some(digest)) = (kind, pkg.table.get(&key)) else {
            continue;
        };
        out.insert(
            pkg.display_path(&key),
            Item {
                kind,
                digest: *digest,
                src: sources.get(&key).cloned(),
            },
        );
    }
    out
}

fn digests(d: &DefDigest) -> String {
    format!("interface={} semantic={}", b3(&d.interface), b3(&d.semantic))
}

fn kind_rank(kind: &str) -> usize {
    REVIEWED_KINDS
        .iter()
        .position(|k| *k == kind)
        .unwrap_or(REVIEWED_KINDS.len())
}

/// Computes the contract diff of `head` against `base`.
#[must_use]
pub fn contract_diff(base: &LoadedPackage, head: &LoadedPackage) -> ContractDiff {
    let before = reviewed_items(base);
    let after = reviewed_items(head);
    let mut changes = Vec::new();
    let mut unchanged = 0;
    for (path, item) in &after {
        match before.get(path) {
            None => changes.push(ContractChange {
                change: "added",
                kind: item.kind,
                path: path.clone(),
                interface_changed: true,
                semantic_changed: true,
                base: None,
                head: Some(digests(&item.digest)),
                base_src: None,
                head_src: item.src.clone(),
            }),
            Some(old) => {
                let iface = old.digest.interface != item.digest.interface;
                let sem = old.digest.semantic != item.digest.semantic;
                if iface || sem || old.kind != item.kind {
                    changes.push(ContractChange {
                        change: "changed",
                        kind: item.kind,
                        path: path.clone(),
                        interface_changed: iface,
                        semantic_changed: sem,
                        base: Some(digests(&old.digest)),
                        head: Some(digests(&item.digest)),
                        base_src: old.src.clone(),
                        head_src: item.src.clone(),
                    });
                } else {
                    unchanged += 1;
                }
            }
        }
    }
    for (path, old) in &before {
        if !after.contains_key(path) {
            changes.push(ContractChange {
                change: "removed",
                kind: old.kind,
                path: path.clone(),
                interface_changed: true,
                semantic_changed: true,
                base: Some(digests(&old.digest)),
                head: None,
                base_src: old.src.clone(),
                head_src: None,
            });
        }
    }
    changes.sort_by(|a, b| (kind_rank(a.kind), &a.path).cmp(&(kind_rank(b.kind), &b.path)));
    ContractDiff {
        base_package: base.name.clone(),
        head_package: head.name.clone(),
        base_world1: b3(&base.table.world1_digest),
        head_world1: b3(&head.table.world1_digest),
        reviewed: after.len(),
        unchanged,
        changes,
    }
}

/// Line-level LCS diff (`' '`, `'-'`, `'+'`), falling back to replace-all for large inputs.
fn line_diff<'a>(base: &[&'a str], head: &[&'a str]) -> Vec<(char, &'a str)> {
    const CAP: usize = 4_000_000;
    if base.len().saturating_mul(head.len()) > CAP {
        return base
            .iter()
            .map(|line| ('-', *line))
            .chain(head.iter().map(|line| ('+', *line)))
            .collect();
    }
    let (rows, cols) = (base.len(), head.len());
    let mut lcs = vec![vec![0usize; cols + 1]; rows + 1];
    for row in (0..rows).rev() {
        for col in (0..cols).rev() {
            lcs[row][col] = if base[row] == head[col] {
                lcs[row + 1][col + 1] + 1
            } else {
                lcs[row + 1][col].max(lcs[row][col + 1])
            };
        }
    }
    let (mut row, mut col) = (0, 0);
    let mut out = Vec::new();
    while row < rows && col < cols {
        if base[row] == head[col] {
            out.push((' ', base[row]));
            row += 1;
            col += 1;
        } else if lcs[row + 1][col] >= lcs[row][col + 1] {
            out.push(('-', base[row]));
            row += 1;
        } else {
            out.push(('+', head[col]));
            col += 1;
        }
    }
    out.extend(base[row..].iter().map(|line| ('-', *line)));
    out.extend(head[col..].iter().map(|line| ('+', *line)));
    out
}

impl ContractDiff {
    /// Mechanical diff lines of one change.
    #[must_use]
    pub fn hunk(change: &ContractChange) -> Vec<(char, String)> {
        let unavailable = "<source unavailable>";
        let base: Vec<&str> = match (&change.base_src, change.change) {
            (_, "added") => Vec::new(),
            (Some(s), _) => s.lines().collect(),
            (None, _) => vec![unavailable],
        };
        let head: Vec<&str> = match (&change.head_src, change.change) {
            (_, "removed") => Vec::new(),
            (Some(s), _) => s.lines().collect(),
            (None, _) => vec![unavailable],
        };
        line_diff(&base, &head)
            .into_iter()
            .map(|(c, l)| (c, l.to_owned()))
            .collect()
    }

    /// Renders `contract-diff.kayo`.
    #[must_use]
    pub fn render(&self) -> String {
        let mut s = String::new();
        let _ = writeln!(
            s,
            "// kayo contract-diff v1: mechanical structural diff of Reviewed contract items."
        );
        let _ = writeln!(s, "// reviewed-kinds: {}", REVIEWED_KINDS.join(", "));
        let _ = writeln!(
            s,
            "// excluded: formatting, hidden Subject bodies, proofs, World-2 tests."
        );
        let _ = writeln!(s, "// base: {} world1={}", self.base_package, self.base_world1);
        let _ = writeln!(s, "// head: {} world1={}", self.head_package, self.head_world1);
        let count = |c: &str| self.changes.iter().filter(|x| x.change == c).count();
        let _ = writeln!(
            s,
            "// summary: reviewed={} added={} removed={} changed={} unchanged={}",
            self.reviewed,
            count("added"),
            count("removed"),
            count("changed"),
            self.unchanged
        );
        for change in &self.changes {
            let mark = match change.change {
                "added" => '+',
                "removed" => '-',
                _ => '~',
            };
            let _ = writeln!(s);
            let _ = writeln!(s, "// {mark} {} {} {}", change.change, change.kind, change.path);
            if change.change == "changed" {
                let _ = writeln!(
                    s,
                    "//   interface_changed={} semantic_changed={}",
                    change.interface_changed, change.semantic_changed
                );
            }
            if let Some(b) = &change.base {
                let _ = writeln!(s, "//   base {b}");
            }
            if let Some(h) = &change.head {
                let _ = writeln!(s, "//   head {h}");
            }
            for (c, line) in Self::hunk(change) {
                let _ = writeln!(s, "//{c} {line}");
            }
        }
        s
    }
}
