//! `kayo resolve --explain`: imported-name impact analysis.
//!
//! Only the names a package imports are compared: the per-dependency [`ImportPin`]s of the
//! root package, backed by the [`kayo_dsl::lang::core_hash::CoreDigestTable`] of each side.
//! Every imported symbol is classified as
//! - `DropIn`: interface and semantics unchanged, an opaque `pub fn` body-only change (Eval and
//!   Native re-execute; no proof recheck), or a symbol no longer imported;
//! - `Recheck`: a `pub transparent fn` body, law, premise, `law_group`, refinement, machine, or
//!   type changed behind an unchanged interface, or a newly imported symbol;
//! - `Breaking`: the interface changed. For an `abi` or `effect`, impact is asymmetric: a
//!   provider (`CONFORM`) breaks when an operation is added or changed, a caller breaks only when
//!   an operation it uses is removed or changed.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::PathBuf;

use clap::Args;
use kayo_cas_core::v2::{EdgeSet, ImportPin};
use kayo_dsl::lang::core_ir::{CoreProgram, DeclKey, DeclNamespace};
use kayo_dsl::lang::lockfile::{KAYO_LOCK_FILE, KayoLock};
use kayo_dsl::lang::manifest::{KayoManifest, KayoWorkspace};
use serde::Serialize;
use serde_json::Value;

use crate::CliError;
use crate::tlog_cmd::{checkpoint_pin, log_pins, open_log, resolve_log_file};
use crate::v2_pkg::{LoadedPackage, PinView, load_package, ns_tag};

/// Command-line arguments for `kayo resolve`.
#[derive(Debug, Args)]
pub struct ResolveArgs {
    /// Package (`kayo.toml`, package directory, or `.kayo` file).
    pub path: PathBuf,
    /// Classify every imported symbol as `DropIn`, `Recheck`, or `Breaking`.
    #[arg(long)]
    pub explain: bool,
    /// Previous version of the package to diff imported names against.
    #[arg(long)]
    pub against: Option<PathBuf>,
    /// Restrict the roots to one refinement.
    #[arg(long)]
    pub refinement: Option<String>,
    /// Write or update `kayo.lock` beside `kayo.toml` (enforcing monotonic `min_checkpoint`).
    #[arg(long)]
    pub write_lock: bool,
    /// Optional transparency log whose current checkpoint is pinned as `min_checkpoint` when
    /// `--write-lock` is passed.
    #[arg(long, requires = "write_lock")]
    pub log: Option<PathBuf>,
}

/// Impact class of one imported symbol.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub enum Impact {
    /// No importer action.
    DropIn,
    /// Proof recheck needed.
    Recheck,
    /// Importer must change.
    Breaking,
}

/// One imported symbol.
#[derive(Clone, Debug, Serialize)]
pub struct SymbolImpact {
    /// Dependency package.
    pub pkg_id: String,
    /// Package-relative declaration path.
    pub decl_path: String,
    /// Declaration namespace tag.
    pub kind: String,
    /// `unchanged`, `changed`, `added`, or `removed`.
    pub status: &'static str,
    /// Impact class.
    pub impact: Impact,
    /// Importer roles (`provider`, `caller`, `user`).
    pub roles: Vec<&'static str>,
    /// Mechanical reasons.
    pub reasons: Vec<String>,
    /// Pin before.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub old: Option<PinView>,
    /// Pin after.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub new: Option<PinView>,
}

/// `kayo prove resolve` report.
#[derive(Clone, Debug, Serialize)]
pub struct ResolveReport {
    /// Schema identifier.
    pub schema: &'static str,
    /// Package name.
    pub package: String,
    /// Package compared against.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub against: Option<String>,
    /// Overall impact (maximum over symbols; `DropIn` when nothing is imported).
    pub verdict: Impact,
    /// Counts by impact.
    pub counts: BTreeMap<String, usize>,
    /// Imported symbols in package, then path order.
    pub symbols: Vec<SymbolImpact>,
    /// Elaboration refusal of the new package (its imports no longer resolve).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
    /// Written `kayo.lock` path when `--write-lock` is passed.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lockfile: Option<PathBuf>,
}

type PinMap = BTreeMap<(String, String), (ImportPin, Option<DeclKey>)>;

fn pin_map(pkg: &LoadedPackage, refinement: Option<&str>) -> Result<PinMap, CliError> {
    let roots = pkg.roots(refinement)?;
    Ok(pkg
        .import_pins(&roots)
        .into_iter()
        .map(|p| {
            let key = pkg.pin_key(&p);
            ((p.pkg_id.clone(), p.decl_path.clone()), (p, key))
        })
        .collect())
}

/// Operations (`name -> canonical signature`) of an `abi` or `effect`.
fn iface_ops(core: &CoreProgram, key: &DeclKey) -> Option<(BTreeMap<String, String>, String)> {
    let iface = match key.0 {
        DeclNamespace::Effect => core.hooks.iter().find(|h| h.name == key.1),
        DeclNamespace::Abi => core.abis.iter().find(|a| a.name == key.1),
        _ => None,
    }?;
    let mut ops = BTreeMap::new();
    for f in &iface.fns {
        let sig = serde_json::to_string(&(&f.params, &f.ret_ty)).unwrap_or_default();
        ops.insert(f.name.clone(), format!("fn {sig}"));
    }
    for r in &iface.rules {
        let sig = serde_json::to_string(&(&r.params, &r.ret_ty)).unwrap_or_default();
        ops.insert(r.name.clone(), format!("rule {sig}"));
    }
    let laws = serde_json::to_string(&iface.laws).unwrap_or_default();
    Some((ops, laws))
}

fn collect_hook_ops(v: &Value, effect: &str, out: &mut BTreeSet<String>) {
    match v {
        Value::Object(map) => {
            if let Some(h) = map.get("Hook")
                && h.get("effect").and_then(Value::as_str) == Some(effect)
                && let Some(op) = h.get("op").and_then(Value::as_str)
            {
                out.insert(op.to_owned());
            }
            for child in map.values() {
                collect_hook_ops(child, effect, out);
            }
        }
        Value::Array(items) => {
            for child in items {
                collect_hook_ops(child, effect, out);
            }
        }
        _ => {}
    }
}

/// Hook operations of `effect` called by any function or machine the importer's roots reach.
fn called_ops(pkg: &LoadedPackage, effect: &str) -> BTreeSet<String> {
    let roots = pkg.roots(None).unwrap_or_default();
    let reach = pkg.table.reach(&roots, EdgeSet::all());
    let mut out = BTreeSet::new();
    for f in &pkg.core.fns {
        if reach.contains_key(&(DeclNamespace::Value, f.name.clone()))
            && let Ok(v) = serde_json::to_value(f)
        {
            collect_hook_ops(&v, effect, &mut out);
        }
    }
    for m in &pkg.core.machines {
        if reach.contains_key(&(DeclNamespace::Machine, m.name.clone()))
            && let Ok(v) = serde_json::to_value(m)
        {
            collect_hook_ops(&v, effect, &mut out);
        }
    }
    out
}

fn roles(edges: EdgeSet) -> Vec<&'static str> {
    let mut out = Vec::new();
    if edges.contains(EdgeSet::CONFORM) {
        out.push("provider");
    }
    if edges.intersects(EdgeSet::EFFECT | EdgeSet::HOOK_EXEC | EdgeSet::HOOK_IFACE) {
        out.push("caller");
    }
    if out.is_empty() {
        out.push("user");
    }
    out
}

struct Ctx<'a> {
    old: &'a LoadedPackage,
    new: &'a LoadedPackage,
}

fn classify_iface(
    ctx: &Ctx<'_>,
    old_key: &DeclKey,
    new_key: &DeclKey,
    edges: EdgeSet,
    reasons: &mut Vec<String>,
) -> Impact {
    let (Some((old_ops, old_laws)), Some((new_ops, new_laws))) = (
        iface_ops(&ctx.old.core, old_key),
        iface_ops(&ctx.new.core, new_key),
    ) else {
        reasons.push("interface changed".to_owned());
        return Impact::Breaking;
    };
    let added: Vec<&String> = new_ops.keys().filter(|k| !old_ops.contains_key(*k)).collect();
    let removed: Vec<&String> = old_ops.keys().filter(|k| !new_ops.contains_key(*k)).collect();
    let changed: Vec<&String> = new_ops
        .iter()
        .filter(|(k, sig)| old_ops.get(*k).is_some_and(|o| o != *sig))
        .map(|(k, _)| k)
        .collect();
    let list = |v: &[&String]| {
        v.iter()
            .map(|s| s.as_str())
            .collect::<Vec<_>>()
            .join(", ")
    };
    let mut impact = Impact::DropIn;
    let mut raise = |i: Impact, why: String, reasons: &mut Vec<String>| {
        impact = impact.max(i);
        reasons.push(why);
    };
    let iface_drift = !added.is_empty() || !removed.is_empty() || !changed.is_empty();
    if edges.contains(EdgeSet::CONFORM) {
        if !added.is_empty() {
            raise(Impact::Breaking, format!("provider must implement added op(s): {}", list(&added)), reasons);
        }
        if !changed.is_empty() {
            raise(Impact::Breaking, format!("provider op signature(s) changed: {}", list(&changed)), reasons);
        }
        if !removed.is_empty() {
            raise(Impact::DropIn, format!("provider keeps removed op(s) as extras: {}", list(&removed)), reasons);
        }
    }
    let caller = edges.intersects(EdgeSet::EFFECT | EdgeSet::HOOK_EXEC | EdgeSet::HOOK_IFACE)
        || !edges.contains(EdgeSet::CONFORM);
    if caller {
        let used = if new_key.0 == DeclNamespace::Effect {
            called_ops(ctx.new, &new_key.1)
        } else {
            BTreeSet::new()
        };
        let exact = !used.is_empty();
        let hits = |ops: &[&String]| -> Vec<String> {
            ops.iter()
                .filter(|o| !exact || used.contains(o.as_str()))
                .map(|o| (*o).clone())
                .collect()
        };
        let gone = hits(&removed);
        let moved = hits(&changed);
        if !gone.is_empty() {
            raise(Impact::Breaking, format!("caller uses removed op(s): {}", gone.join(", ")), reasons);
        }
        if !moved.is_empty() {
            raise(Impact::Breaking, format!("caller uses changed op(s): {}", moved.join(", ")), reasons);
        }
        if !added.is_empty() {
            raise(Impact::DropIn, format!("caller ignores added op(s): {}", list(&added)), reasons);
        }
        if gone.is_empty() && moved.is_empty() && (!removed.is_empty() || !changed.is_empty()) {
            raise(Impact::DropIn, "caller uses none of the removed or changed ops".to_owned(), reasons);
        }
    }
    if old_laws != new_laws {
        raise(Impact::Recheck, "interface laws changed".to_owned(), reasons);
    }
    if !iface_drift && old_laws == new_laws {
        raise(Impact::Breaking, "interface header changed".to_owned(), reasons);
    }
    impact
}

fn is_transparent(pkg: &LoadedPackage, key: &DeclKey) -> bool {
    key.0 == DeclNamespace::Value
        && pkg
            .core
            .fns
            .iter()
            .any(|f| f.name == key.1 && f.is_transparent)
}

/// Canonical signature of a function: generics, parameter types (names are alpha-invariant),
/// return type, `partial`, `transparent`, and `requires`.
fn fn_signature(pkg: &LoadedPackage, key: &DeclKey) -> Option<String> {
    let f = pkg.core.fns.iter().find(|f| f.name == key.1)?;
    let params: Vec<_> = f.params.iter().map(|p| &p.ty).collect();
    serde_json::to_string(&(
        &f.generic_params,
        params,
        &f.ret_ty,
        f.is_partial,
        f.is_transparent,
        &f.requires,
    ))
    .ok()
}

fn classify_pair(
    ctx: &Ctx<'_>,
    old: &(ImportPin, Option<DeclKey>),
    new: &(ImportPin, Option<DeclKey>),
    reasons: &mut Vec<String>,
) -> (&'static str, Impact) {
    let (op, ok) = old;
    let (np, nk) = new;
    let iface = op.def_interface != np.def_interface;
    let sem = op.def_semantic.is_some() && np.def_semantic.is_some() && op.def_semantic != np.def_semantic;
    if op.edges != np.edges {
        reasons.push(format!(
            "importer edges {:?} -> {:?}",
            op.edges.names().collect::<Vec<_>>(),
            np.edges.names().collect::<Vec<_>>()
        ));
    }
    if !iface && !sem {
        if op.def_semantic.is_none() && np.def_semantic.is_some() {
            reasons.push(
                "semantic pin added by the importer (the body now enters proofs)".to_owned(),
            );
            return ("changed", Impact::Recheck);
        }
        if op.def_semantic.is_some() && np.def_semantic.is_none() {
            reasons.push("semantic pin dropped by the importer".to_owned());
        } else {
            reasons.push("interface and semantics unchanged".to_owned());
        }
        return ("unchanged", Impact::DropIn);
    }
    let (Some(ok), Some(nk)) = (ok, nk) else {
        reasons.push("declaration not found in digest table".to_owned());
        return ("changed", Impact::Breaking);
    };
    if iface {
        if matches!(nk.0, DeclNamespace::Abi | DeclNamespace::Effect) {
            let impact = classify_iface(ctx, ok, nk, np.edges | op.edges, reasons);
            return ("changed", impact);
        }
        let transparent = is_transparent(ctx.new, nk) || is_transparent(ctx.old, ok);
        let same_sig = nk.0 == DeclNamespace::Value
            && fn_signature(ctx.old, ok).is_some_and(|o| Some(o) == fn_signature(ctx.new, nk));
        if !(transparent && same_sig) {
            reasons.push("signature/interface changed".to_owned());
            return ("changed", Impact::Breaking);
        }
    }
    match nk.0 {
        DeclNamespace::Value if is_transparent(ctx.new, nk) || is_transparent(ctx.old, ok) => {
            reasons.push("pub transparent fn body changed (Reviewed body enters proofs)".to_owned());
            ("changed", Impact::Recheck)
        }
        DeclNamespace::Value | DeclNamespace::Mapping => {
            reasons.push("opaque pub fn body-only change (Eval/Native re-execute; no proof recheck)".to_owned());
            ("changed", Impact::DropIn)
        }
        ns => {
            reasons.push(format!("{} body/statement changed behind an unchanged interface", ns_tag(ns)));
            ("changed", Impact::Recheck)
        }
    }
}

fn write_workspace_lock(args: &ResolveArgs) -> Result<PathBuf, CliError> {
    let manifest_input = if args.path.is_dir() && args.path.join("kayo.toml").is_file() {
        args.path.clone()
    } else if args.path.file_name().is_some_and(|n| n == "kayo.toml") {
        args.path.clone()
    } else {
        return Err(CliError::InvalidArgument(
            "--write-lock requires a package directory or kayo.toml manifest".to_owned(),
        ));
    };
    let manifest = KayoManifest::load(&manifest_input)?;
    let ws = KayoWorkspace::load(manifest.clone())
        .map_err(|e| CliError::InvalidArgument(format!("kayo workspace: {e:?}")))?;
    let mut lock = KayoLock::from_workspace(&ws)
        .map_err(|e| CliError::PolicyViolation(format!("{KAYO_LOCK_FILE}: {e}")))?;
    let lock_path = manifest.root_dir.join(KAYO_LOCK_FILE);
    if let Some(log_arg) = &args.log {
        let log_file = resolve_log_file(log_arg);
        let pins = log_pins(&log_file, Some(&args.path))?;
        let log = open_log(&log_file, &pins)?;
        lock.min_checkpoint = Some(checkpoint_pin(&log)?);
    } else if lock_path.is_file() {
        let existing = KayoLock::load(&lock_path)
            .map_err(|e| CliError::PolicyViolation(format!("{KAYO_LOCK_FILE}: {e}")))?;
        lock.min_checkpoint = existing.min_checkpoint;
    }
    lock.store(&manifest)
        .map_err(|e| CliError::PolicyViolation(format!("{KAYO_LOCK_FILE}: {e}")))?;
    Ok(lock_path)
}

/// Builds the resolve report.
///
/// # Errors
/// Returns [`CliError`] when either package fails to elaborate.
pub fn build(args: &ResolveArgs) -> Result<ResolveReport, CliError> {
    let new = match (load_package(&args.path), &args.against) {
        (Ok(new), _) => new,
        (Err(err), Some(against)) => return unresolvable(args, against, &err),
        (Err(err), None) => return Err(err),
    };
    let new_pins = pin_map(&new, args.refinement.as_deref())?;
    let old = match &args.against {
        Some(path) => Some(load_package(path)?),
        None => None,
    };
    let old_pins = match &old {
        Some(o) => Some(pin_map(o, args.refinement.as_deref())?),
        None => None,
    };
    let mut symbols = Vec::new();
    let keys: BTreeSet<&(String, String)> = new_pins
        .keys()
        .chain(old_pins.iter().flat_map(BTreeMap::keys))
        .collect();
    for id in keys {
        let n = new_pins.get(id);
        let o = old_pins.as_ref().and_then(|m| m.get(id));
        let mut reasons = Vec::new();
        let edges = n.or(o).map(|(p, _)| p.edges).unwrap_or_default();
        let kind = n
            .or(o)
            .and_then(|(_, k)| k.as_ref())
            .map_or("?", |k| ns_tag(k.0))
            .to_owned();
        let (status, impact) = match (o, n, &old) {
            (Some(o), Some(n), Some(old)) => classify_pair(&Ctx { old, new: &new }, o, n, &mut reasons),
            (None, Some(_), Some(_)) => {
                reasons.push("newly imported symbol enters the proof cone".to_owned());
                ("added", Impact::Recheck)
            }
            (Some(_), None, _) => {
                reasons.push("no longer imported".to_owned());
                ("removed", Impact::DropIn)
            }
            _ => {
                reasons.push("imported (no --against baseline)".to_owned());
                ("unchanged", Impact::DropIn)
            }
        };
        symbols.push(SymbolImpact {
            pkg_id: id.0.clone(),
            decl_path: id.1.clone(),
            kind,
            status,
            impact,
            roles: roles(edges),
            reasons,
            old: o.map(|(p, _)| PinView::from(p)),
            new: n.map(|(p, _)| PinView::from(p)),
        });
    }
    let verdict = symbols.iter().map(|s| s.impact).max().unwrap_or(Impact::DropIn);
    let mut counts = BTreeMap::new();
    for name in ["DropIn", "Recheck", "Breaking"] {
        counts.insert(name.to_owned(), 0);
    }
    for s in &symbols {
        *counts.entry(format!("{:?}", s.impact)).or_insert(0) += 1;
    }
    let lockfile = if args.write_lock {
        Some(write_workspace_lock(args)?)
    } else {
        None
    };
    Ok(ResolveReport {
        schema: "kayo-prove-resolve/1",
        package: new.name.clone(),
        against: old.map(|o| o.name),
        verdict,
        counts,
        symbols,
        error: None,
        lockfile,
    })
}

/// Report for a new package that no longer elaborates against its dependencies: every old
/// import the refusal names is `Breaking`.
fn unresolvable(
    args: &ResolveArgs,
    against: &std::path::Path,
    err: &CliError,
) -> Result<ResolveReport, CliError> {
    let message = match err {
        CliError::Lang(e) => kayo_dsl::lang::render_lang_error(e, false),
        other => other.to_string(),
    };
    let old = load_package(against)?;
    let old_pins = pin_map(&old, args.refinement.as_deref())?;
    let words: BTreeSet<&str> = message
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .filter(|w| !w.is_empty())
        .collect();
    let mut symbols = Vec::new();
    for ((pkg_id, decl_path), (pin, key)) in &old_pins {
        let Some(key) = key else { continue };
        if !words.contains(key.1.as_str()) {
            continue;
        }
        symbols.push(SymbolImpact {
            pkg_id: pkg_id.clone(),
            decl_path: decl_path.clone(),
            kind: ns_tag(key.0).to_owned(),
            status: "unresolvable",
            impact: Impact::Breaking,
            roles: roles(pin.edges),
            reasons: vec![format!(
                "importer no longer elaborates: {}",
                message.lines().next().unwrap_or_default()
            )],
            old: Some(PinView::from(pin)),
            new: None,
        });
    }
    let counts = BTreeMap::from([
        ("DropIn".to_owned(), 0),
        ("Recheck".to_owned(), 0),
        ("Breaking".to_owned(), symbols.len()),
    ]);
    Ok(ResolveReport {
        schema: "kayo-prove-resolve/1",
        package: old.name.clone(),
        against: Some(old.name),
        verdict: Impact::Breaking,
        counts,
        symbols,
        error: Some(message),
        lockfile: None,
    })
}

/// Runs `kayo resolve` and returns `(clean_exit, rendered_output)`.
///
/// # Errors
/// Returns [`CliError`] on elaboration or JSON failure.
pub fn run(args: &ResolveArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let report = build(args)?;
    let clean = report.error.is_none() && report.verdict != Impact::Breaking;
    if json_output {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok((clean, out));
    }
    let mut out = String::new();
    let _ = writeln!(
        out,
        "resolve: {}{} — {} imported symbol(s), verdict {:?}",
        report.package,
        report
            .against
            .as_ref()
            .map(|a| format!(" against {a}"))
            .unwrap_or_default(),
        report.symbols.len(),
        report.verdict
    );
    for s in &report.symbols {
        let _ = writeln!(
            out,
            "  {:<9} {:<9} {}::{} [{}] roles={}",
            format!("{:?}", s.impact),
            s.status,
            s.pkg_id,
            s.decl_path,
            s.new.as_ref().or(s.old.as_ref()).map(|p| p.edges.join("|")).unwrap_or_default(),
            s.roles.join(",")
        );
        if args.explain {
            for r in &s.reasons {
                let _ = writeln!(out, "      - {r}");
            }
        }
    }
    if let Some(lock) = &report.lockfile {
        let _ = writeln!(out, "  wrote {}", lock.display());
    }
    if let Some(e) = &report.error {
        let _ = writeln!(out, "  new package no longer elaborates:\n{e}");
    }
    Ok((clean, out))
}
