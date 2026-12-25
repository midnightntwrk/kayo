#![forbid(unsafe_code)]
//! `CoreEval`-backed [`kayo_lang_core::lang::ide_contract::IdeSemanticProvider`] and structural
//! `struct` field projection into the fixed IDE contract.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use kayo_budget::NormativeLimits;
use kayo_lang_core::lang::core_ir::{
    BuiltinOp, CalleeTarget, CoreGrammar, CoreMachine, CoreProgram, CoreTy, CovSite, DeclKey,
    DeclNamespace, Expr, FloatWidth, GrammarOp, IntWidth, LawBody, MachineRef, Param, Pat,
    TestDecl, TypeExpr, VarId, VariantKind, for_each_child,
};
use kayo_lang_core::lang::slice::SliceProfile;
use kayo_lang_core::lang::ide::{
    IdeDiagnostic, IdeHover, IdeRange, IdeSeverity, IdeSymbol, LineIndex, LineText,
};
use kayo_lang_core::lang::ide_contract::{
    CancelToken, IdeCapabilities, IdeProviderError, IdeRef, IdeRelatedInfo, IdeSemanticOutput,
    IdeSemanticProvider,
};
use kayo_lang_core::lang::manifest::IdeManifestSpec;
use kayo_lang_core::lang::tool_contract::ToolHandlerInfo;
use kayo_lang_core::lang::u256::KayoU256;
use kayo_lang_core::lang::val::{CtorStructVal, CtorVal, EvalOutcome, StepVal, StructVal, Val, mask_width};
use serde_json::{Map as JsonMap, Number as JsonNumber, Value as JsonValue};

use crate::lang::core_eval::{
    CANCELLED_REFUSAL, eval_fn_with_cancel, eval_program_with_cancel, eval_query_with_cancel,
};

/// Precomputed per-URI [`LineIndex`] lookup table for resolving byte spans into 1-based
/// [`IdeRange`] values across one or more open documents.
#[derive(Debug, Clone, Default)]
pub struct DocLineTable {
    entries: BTreeMap<String, (String, LineIndex)>,
}

impl DocLineTable {
    /// Builds a lookup table from a `URI -> source text` map.
    #[must_use]
    pub fn from_docs(docs: &BTreeMap<String, String>) -> Self {
        let entries = docs
            .iter()
            .map(|(uri, text)| (uri.clone(), (text.clone(), LineIndex::new(text))))
            .collect();
        Self { entries }
    }

    /// Builds a lookup table from indexed `(doc_id, uri, text)` tuples.
    #[must_use]
    pub fn from_indexed_docs(docs: &[(u32, String, String)]) -> Self {
        let entries = docs
            .iter()
            .map(|(_, uri, text)| (uri.clone(), (text.clone(), LineIndex::new(text))))
            .collect();
        Self { entries }
    }

    /// Resolves a byte span `(start, end)` against `uri`, falling back to `fallback_uri` and
    /// then to the sole document when `self` contains exactly one document.
    #[must_use]
    pub fn resolve_bytes(
        &self,
        start: usize,
        end: usize,
        uri: Option<&str>,
        fallback_uri: Option<&str>,
        fallback_line_col: Option<(u32, u32)>,
    ) -> IdeRange {
        if start == 0
            && end == 0
            && let Some((line, col)) = fallback_line_col
            && (line > 1 || col > 1)
        {
            return IdeRange {
                start_line: line,
                start_col: col.max(1),
                end_line: line,
                end_col: col.max(1),
            };
        }
        if let Some((text, index)) = self.lookup(uri, fallback_uri) {
            return IdeRange::from_bytes(LineText::indexed(text, index), start, end.max(start));
        }
        if let Some((line, col)) = fallback_line_col
            && line > 0
        {
            let col = col.max(1);
            return IdeRange {
                start_line: line,
                start_col: col,
                end_line: line,
                end_col: col,
            };
        }
        default_ide_range()
    }

    /// Returns `true` when this table holds the exact same `(uri, text)` entries as `docs`.
    #[must_use]
    pub fn matches_docs(&self, docs: &BTreeMap<String, String>) -> bool {
        self.entries.len() == docs.len()
            && self
                .entries
                .iter()
                .zip(docs)
                .all(|((u1, (t1, _)), (u2, t2))| u1 == u2 && t1 == t2)
    }

    /// Converts a 1-based `(line, col)` position in `uri` to a byte offset.
    #[must_use]
    pub fn byte_offset(&self, uri: &str, line: u32, col: u32) -> Option<usize> {
        let (text, index) = self.entries.get(uri)?;
        index.offset(text, line, col)
    }

    fn lookup(&self, uri: Option<&str>, fallback_uri: Option<&str>) -> Option<(&str, &LineIndex)> {
        if let Some(u) = uri
            && !u.is_empty()
        {
            return self
                .entries
                .get(u)
                .map(|(text, index)| (text.as_str(), index));
        }
        if let Some(u) = fallback_uri
            && let Some((text, index)) = self.entries.get(u)
        {
            return Some((text.as_str(), index));
        }
        if self.entries.len() == 1
            && let Some((text, index)) = self.entries.values().next()
        {
            return Some((text.as_str(), index));
        }
        None
    }

    /// Projects a JSON value into [`IdeDiagnostic`] records using this precomputed table.
    #[must_use]
    pub fn project_diagnostics(
        &self,
        value: &JsonValue,
        focus_uri: Option<&str>,
    ) -> Vec<IdeDiagnostic> {
        let Some(items) = as_array_or_opt(value) else {
            return Vec::new();
        };
        items
            .iter()
            .filter_map(|item| project_one_diagnostic(item, self, focus_uri))
            .collect()
    }

    /// Projects a JSON value into [`IdeSymbol`] records using this precomputed table.
    #[must_use]
    pub fn project_symbols(&self, value: &JsonValue, focus_uri: Option<&str>) -> Vec<IdeSymbol> {
        let Some(items) = as_array_or_opt(value) else {
            return Vec::new();
        };
        items
            .iter()
            .filter_map(|item| project_one_symbol(item, self, focus_uri))
            .collect()
    }

    /// Projects a JSON value into [`IdeRef`] edges using this precomputed table.
    #[must_use]
    pub fn project_refs(&self, value: &JsonValue, focus_uri: Option<&str>) -> Vec<IdeRef> {
        let Some(items) = as_array_or_opt(value) else {
            return Vec::new();
        };
        items
            .iter()
            .filter_map(|item| project_one_ref(item, self, focus_uri))
            .collect()
    }

    /// Projects a JSON value into an optional [`IdeHover`] using this precomputed table.
    #[must_use]
    pub fn project_hover(&self, value: &JsonValue, focus_uri: Option<&str>) -> Option<IdeHover> {
        let obj = unwrap_opt_value(value)?.as_object()?;
        let markdown = obj.get("markdown").and_then(JsonValue::as_str)?.to_owned();
        let uri = extract_opt_string(obj.get("uri"));
        let range = extract_span_from_object(obj, "span", self, uri.as_deref(), focus_uri)
            .unwrap_or_else(default_ide_range);
        Some(IdeHover { markdown, range })
    }
}

const fn default_ide_range() -> IdeRange {
    IdeRange {
        start_line: 1,
        start_col: 1,
        end_line: 1,
        end_col: 1,
    }
}

/// Losslessly converts a `kayo-lang` runtime [`Val`] into a structured [`serde_json::Value`].
///
/// Nominal struct names are erased into plain JSON objects keyed by field name so structural
/// projectors can consume user-defined structs (`IdeDiag`, `LocalDiag`, `IsaDiag`, ...) uniformly.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive lossless conversion across all Val variants"
)]
pub fn val_to_json(val: &Val) -> JsonValue {
    match val {
        Val::Unit | Val::None => JsonValue::Null,
        Val::Bool(b) => JsonValue::Bool(*b),
        Val::Z(n) => {
            let s = n.to_string();
            if let Ok(i) = s.parse::<i64>() {
                JsonValue::Number(i.into())
            } else if let Ok(u) = s.parse::<u64>() {
                JsonValue::Number(u.into())
            } else {
                JsonValue::String(s)
            }
        }
        Val::Int(_, n) => {
            if *n >= 0
                && let Ok(u) = u64::try_from(*n)
            {
                JsonValue::Number(u.into())
            } else if let Ok(i) = i64::try_from(*n) {
                JsonValue::Number(i.into())
            } else {
                JsonValue::String(n.to_string())
            }
        }
        Val::U256(u) => JsonValue::String(u.to_dec_string()),
        Val::F32(f) => {
            let v = f64::from(f32::from_bits(f.to_bits()));
            JsonNumber::from_f64(v)
                .map_or_else(|| JsonValue::String(format!("{v}")), JsonValue::Number)
        }
        Val::F64(f) => {
            let v = f64::from_bits(f.to_bits());
            JsonNumber::from_f64(v)
                .map_or_else(|| JsonValue::String(format!("{v}")), JsonValue::Number)
        }
        Val::Bytes(bs) => JsonValue::Array(bs.iter().map(|&b| JsonValue::Number(b.into())).collect()),
        Val::Str(s) => JsonValue::String(String::clone(s)),
        Val::Some(inner) => val_to_json(inner),
        Val::Ok(v) => {
            let mut m = JsonMap::new();
            m.insert("Ok".to_owned(), val_to_json(v));
            JsonValue::Object(m)
        }
        Val::Err(e) => {
            let mut m = JsonMap::new();
            m.insert("Err".to_owned(), val_to_json(e));
            JsonValue::Object(m)
        }
        Val::Tuple(a, b) => JsonValue::Array(vec![val_to_json(a), val_to_json(b)]),
        Val::List(xs) => JsonValue::Array(xs.iter().map(val_to_json).collect()),
        Val::Set(xs) => JsonValue::Array(xs.iter().map(val_to_json).collect()),
        Val::Map(entries) => {
            let all_str = entries.keys().all(|k| matches!(k, Val::Str(_)));
            if all_str {
                let mut m = JsonMap::new();
                for (k, v) in entries.as_ref() {
                    if let Val::Str(ks) = k {
                        m.insert(String::clone(ks), val_to_json(v));
                    }
                }
                JsonValue::Object(m)
            } else {
                JsonValue::Array(
                    entries
                        .iter()
                        .map(|(k, v)| JsonValue::Array(vec![val_to_json(k), val_to_json(v)]))
                        .collect(),
                )
            }
        }
        Val::Struct(sv) => {
            let fields = &sv.fields;
            let mut m = JsonMap::new();
            for (k, v) in fields {
                m.insert(k.clone(), val_to_json(v));
            }
            JsonValue::Object(m)
        }
        Val::Ctor(cv) => {
            let CtorVal { enum_name, variant, args } = &**cv;
            let mut m = JsonMap::new();
            m.insert("enum".to_owned(), JsonValue::String(enum_name.clone()));
            m.insert("variant".to_owned(), JsonValue::String(variant.clone()));
            if !args.is_empty() {
                m.insert(
                    "args".to_owned(),
                    JsonValue::Array(args.iter().map(val_to_json).collect()),
                );
            }
            JsonValue::Object(m)
        }
        Val::CtorStruct(csv) => {
            let CtorStructVal { enum_name, variant, fields } = &**csv;
            let mut m = JsonMap::new();
            m.insert("enum".to_owned(), JsonValue::String(enum_name.clone()));
            m.insert("variant".to_owned(), JsonValue::String(variant.clone()));
            let mut fm = JsonMap::new();
            for (k, v) in fields {
                fm.insert(k.clone(), val_to_json(v));
            }
            m.insert("fields".to_owned(), JsonValue::Object(fm));
            JsonValue::Object(m)
        }
        Val::Step(step) => {
            let StepVal { machine, tapes, state, event } = &**step;
            let mut m = JsonMap::new();
            m.insert("machine".to_owned(), JsonValue::String(machine.clone()));
            let mut tm = JsonMap::new();
            for (k, v) in tapes {
                tm.insert(k.clone(), val_to_json(v));
            }
            m.insert("tapes".to_owned(), JsonValue::Object(tm));
            m.insert("state".to_owned(), val_to_json(state));
            m.insert("event".to_owned(), val_to_json(event));
            JsonValue::Object(m)
        }
    }
}

/// Structurally projects a JSON array of diagnostic objects into [`IdeDiagnostic`] values,
/// ignoring nominal struct names and resolving byte spans via `docs`.
#[must_use]
pub fn project_diagnostics_json(
    value: &JsonValue,
    docs: &BTreeMap<String, String>,
    focus_uri: Option<&str>,
) -> Vec<IdeDiagnostic> {
    DocLineTable::from_docs(docs).project_diagnostics(value, focus_uri)
}

/// Structurally projects a JSON array of symbol objects into [`IdeSymbol`] values,
/// ignoring nominal struct names and resolving byte spans via `docs`.
#[must_use]
pub fn project_symbols_json(
    value: &JsonValue,
    docs: &BTreeMap<String, String>,
    focus_uri: Option<&str>,
) -> Vec<IdeSymbol> {
    DocLineTable::from_docs(docs).project_symbols(value, focus_uri)
}

/// Structurally projects a JSON array of reference objects into [`IdeRef`] edges,
/// ignoring nominal struct names and resolving byte spans via `docs`.
#[must_use]
pub fn project_refs_json(
    value: &JsonValue,
    docs: &BTreeMap<String, String>,
    focus_uri: Option<&str>,
) -> Vec<IdeRef> {
    DocLineTable::from_docs(docs).project_refs(value, focus_uri)
}

/// Structurally projects a JSON hover object (or `null`) into an optional [`IdeHover`],
/// ignoring nominal struct names and resolving byte spans via `docs`.
#[must_use]
pub fn project_hover_json(
    value: &JsonValue,
    docs: &BTreeMap<String, String>,
    focus_uri: Option<&str>,
) -> Option<IdeHover> {
    DocLineTable::from_docs(docs).project_hover(value, focus_uri)
}

/// [`Val`] wrapper around [`project_diagnostics_json`].
#[must_use]
pub fn project_diagnostics_val(
    value: &Val,
    docs: &BTreeMap<String, String>,
    focus_uri: Option<&str>,
) -> Vec<IdeDiagnostic> {
    project_diagnostics_json(&val_to_json(value), docs, focus_uri)
}

/// [`Val`] wrapper around [`project_symbols_json`].
#[must_use]
pub fn project_symbols_val(
    value: &Val,
    docs: &BTreeMap<String, String>,
    focus_uri: Option<&str>,
) -> Vec<IdeSymbol> {
    project_symbols_json(&val_to_json(value), docs, focus_uri)
}

/// [`Val`] wrapper around [`project_refs_json`].
#[must_use]
pub fn project_refs_val(
    value: &Val,
    docs: &BTreeMap<String, String>,
    focus_uri: Option<&str>,
) -> Vec<IdeRef> {
    project_refs_json(&val_to_json(value), docs, focus_uri)
}

/// [`Val`] wrapper around [`project_hover_json`].
#[must_use]
pub fn project_hover_val(
    value: &Val,
    docs: &BTreeMap<String, String>,
    focus_uri: Option<&str>,
) -> Option<IdeHover> {
    project_hover_json(&val_to_json(value), docs, focus_uri)
}

fn unwrap_opt_value(v: &JsonValue) -> Option<&JsonValue> {
    match v {
        JsonValue::Null => None,
        JsonValue::String(s) if s == "None" => None,
        JsonValue::Object(map) if map.len() == 1 && map.contains_key("Some") => map.get("Some"),
        other => Some(other),
    }
}

fn as_array_or_opt(v: &JsonValue) -> Option<&[JsonValue]> {
    unwrap_opt_value(v)?.as_array().map(Vec::as_slice)
}

fn extract_opt_string(v: Option<&JsonValue>) -> Option<String> {
    unwrap_opt_value(v?)?.as_str().map(str::to_owned)
}

fn json_to_usize(v: &JsonValue) -> Option<usize> {
    v.as_u64()
        .and_then(|u| usize::try_from(u).ok())
        .or_else(|| v.as_i64().and_then(|i| usize::try_from(i).ok()))
}

fn json_to_u32(v: &JsonValue) -> Option<u32> {
    v.as_u64()
        .and_then(|u| u32::try_from(u).ok())
        .or_else(|| v.as_i64().and_then(|i| u32::try_from(i).ok()))
}

fn extract_span_value(
    span_val: &JsonValue,
    table: &DocLineTable,
    uri: Option<&str>,
    fallback_uri: Option<&str>,
) -> Option<IdeRange> {
    let v = unwrap_opt_value(span_val)?;
    match v {
        JsonValue::Object(map) => {
            if let (Some(sl), Some(sc), Some(el), Some(ec)) = (
                map.get("start_line").and_then(json_to_u32),
                map.get("start_col").and_then(json_to_u32),
                map.get("end_line").and_then(json_to_u32),
                map.get("end_col").and_then(json_to_u32),
            ) {
                return Some(IdeRange {
                    start_line: sl.max(1),
                    start_col: sc.max(1),
                    end_line: el.max(1),
                    end_col: ec.max(1),
                });
            }
            let start = map
                .get("start")
                .or_else(|| map.get("start_byte"))
                .and_then(json_to_usize)?;
            let end = map
                .get("end")
                .or_else(|| map.get("end_byte"))
                .and_then(json_to_usize)
                .unwrap_or(start);
            let line_col = map
                .get("line")
                .and_then(json_to_u32)
                .map(|line| (line, map.get("col").and_then(json_to_u32).unwrap_or(1)));
            Some(table.resolve_bytes(start, end, uri, fallback_uri, line_col))
        }
        JsonValue::Array(items) if items.len() >= 2 => {
            let start = json_to_usize(&items[0])?;
            let end = json_to_usize(&items[1])?;
            Some(table.resolve_bytes(start, end, uri, fallback_uri, None))
        }
        _ => None,
    }
}

fn extract_span_from_object(
    obj: &JsonMap<String, JsonValue>,
    field: &str,
    table: &DocLineTable,
    uri: Option<&str>,
    fallback_uri: Option<&str>,
) -> Option<IdeRange> {
    if let Some(span_val) = obj.get(field)
        && let Some(range) = extract_span_value(span_val, table, uri, fallback_uri)
    {
        return Some(range);
    }
    if field == "span"
        && let Some(start) = obj.get("start").and_then(json_to_usize)
    {
        let end = obj.get("end").and_then(json_to_usize).unwrap_or(start);
        let line_col = obj
            .get("line")
            .and_then(json_to_u32)
            .map(|line| (line, obj.get("col").and_then(json_to_u32).unwrap_or(1)));
        return Some(table.resolve_bytes(start, end, uri, fallback_uri, line_col));
    }
    None
}

fn parse_severity(v: Option<&JsonValue>) -> IdeSeverity {
    let Some(v) = v.and_then(unwrap_opt_value) else {
        return IdeSeverity::Error;
    };
    let label = v
        .as_str()
        .or_else(|| {
            v.as_object()
                .and_then(|m| m.get("variant"))
                .and_then(JsonValue::as_str)
        })
        .unwrap_or("");
    match label.to_ascii_lowercase().as_str() {
        "warning" | "warn" | "2" => IdeSeverity::Warning,
        "information" | "info" | "hint" | "3" | "4" => IdeSeverity::Information,
        _ => match v.as_u64() {
            Some(2) => IdeSeverity::Warning,
            Some(3 | 4) => IdeSeverity::Information,
            _ => IdeSeverity::Error,
        },
    }
}

fn matches_focus(item_uri: Option<&str>, focus_uri: Option<&str>) -> bool {
    match (item_uri, focus_uri) {
        (Some(item), Some(focus)) => item == focus,
        _ => true,
    }
}

fn project_one_diagnostic(
    item: &JsonValue,
    table: &DocLineTable,
    focus_uri: Option<&str>,
) -> Option<IdeDiagnostic> {
    let obj = unwrap_opt_value(item)?.as_object()?;
    let message = obj.get("message").and_then(JsonValue::as_str)?.to_owned();
    let uri = extract_opt_string(obj.get("uri"));
    if !matches_focus(uri.as_deref(), focus_uri) {
        return None;
    }
    let range = extract_span_from_object(obj, "span", table, uri.as_deref(), focus_uri)
        .unwrap_or_else(default_ide_range);
    let severity = parse_severity(obj.get("severity"));
    let code = extract_opt_string(obj.get("code"));
    let hint = extract_opt_string(obj.get("hint"));
    let related = obj
        .get("related")
        .and_then(as_array_or_opt)
        .map(|items| {
            items
                .iter()
                .filter_map(|r| project_one_related(r, table, uri.as_deref(), focus_uri))
                .collect()
        })
        .unwrap_or_default();
    Some(IdeDiagnostic {
        range,
        severity,
        code,
        message,
        hint,
        fix: None,
        related,
    })
}

fn project_one_related(
    item: &JsonValue,
    table: &DocLineTable,
    parent_uri: Option<&str>,
    focus_uri: Option<&str>,
) -> Option<IdeRelatedInfo> {
    let obj = unwrap_opt_value(item)?.as_object()?;
    let message = obj.get("message").and_then(JsonValue::as_str)?.to_owned();
    let uri = extract_opt_string(obj.get("uri"));
    let span_uri = uri.as_deref().or(parent_uri);
    let range = extract_span_from_object(obj, "span", table, span_uri, focus_uri)
        .unwrap_or_else(default_ide_range);
    Some(IdeRelatedInfo {
        uri,
        range,
        message,
    })
}

fn project_one_symbol(
    item: &JsonValue,
    table: &DocLineTable,
    focus_uri: Option<&str>,
) -> Option<IdeSymbol> {
    let obj = unwrap_opt_value(item)?.as_object()?;
    let name = obj.get("name").and_then(JsonValue::as_str)?.to_owned();
    let uri = extract_opt_string(obj.get("uri"));
    if !matches_focus(uri.as_deref(), focus_uri) {
        return None;
    }
    let kind = obj
        .get("kind")
        .and_then(JsonValue::as_str)
        .unwrap_or("symbol")
        .to_owned();
    let range = extract_span_from_object(obj, "span", table, uri.as_deref(), focus_uri)
        .unwrap_or_else(default_ide_range);
    let selection_range =
        extract_span_from_object(obj, "selection_span", table, uri.as_deref(), focus_uri)
            .unwrap_or(range);
    Some(IdeSymbol {
        name,
        kind,
        range,
        selection_range,
    })
}

fn project_one_ref(
    item: &JsonValue,
    table: &DocLineTable,
    focus_uri: Option<&str>,
) -> Option<IdeRef> {
    let obj = unwrap_opt_value(item)?.as_object()?;
    let use_uri = extract_opt_string(obj.get("use_uri"));
    if !matches_focus(use_uri.as_deref(), focus_uri) {
        return None;
    }
    let def_uri = extract_opt_string(obj.get("def_uri"));
    let use_range = extract_span_from_object(obj, "use_span", table, use_uri.as_deref(), focus_uri)?;
    let def_lookup_uri = def_uri.as_deref().or(use_uri.as_deref());
    let def_range = extract_span_from_object(obj, "def_span", table, def_lookup_uri, focus_uri)?;
    let name = extract_opt_string(obj.get("name"));
    let kind = extract_opt_string(obj.get("kind"));
    Some(IdeRef {
        use_uri,
        use_range,
        def_uri,
        def_range,
        name,
        kind,
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum HookKind {
    Query,
    Fn,
    MachineRule { machine: String, rule: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ResolvedHook {
    kind: HookKind,
    canonical_name: String,
    params: Vec<Param>,
    ret_ty: TypeExpr,
}

fn resolve_hook(core: &CoreProgram, raw_name: &str) -> Option<ResolvedHook> {
    let name = raw_name.trim();
    if name.is_empty() {
        return None;
    }
    if let Some(q) = resolve_decl_in_list(
        core,
        DeclNamespace::Query,
        name,
        &core.queries,
        |q| q.name.as_str(),
    ) {
        return Some(ResolvedHook {
            kind: HookKind::Query,
            canonical_name: q.name.clone(),
            params: q.params.clone(),
            ret_ty: q.ret_ty.clone(),
        });
    }
    if let Some(f) = resolve_decl_in_list(
        core,
        DeclNamespace::Value,
        name,
        &core.fns,
        |f| f.name.as_str(),
    ) {
        return Some(ResolvedHook {
            kind: HookKind::Fn,
            canonical_name: f.name.clone(),
            params: f.params.clone(),
            ret_ty: f.ret_ty.clone(),
        });
    }
    if let Some((machine_raw, rule_name)) = name.rsplit_once("::")
        && let Some(machine) = resolve_decl_in_list(
            core,
            DeclNamespace::Machine,
            machine_raw.trim(),
            &core.machines,
            |m| m.name.as_str(),
        )
        && let Some(rule) = machine
            .rules
            .iter()
            .find(|r| r.name == rule_name.trim() && r.else_of.is_none() && !r.is_autonomous())
    {
        let params = rule
            .input
            .iter()
            .chain(&rule.extra_inputs)
            .enumerate()
            .map(|(i, (pname, ty))| Param {
                name: pname.clone(),
                id: u32::try_from(i).unwrap_or(u32::MAX),
                ty: ty.clone(),
            })
            .collect();
        return Some(ResolvedHook {
            kind: HookKind::MachineRule {
                machine: machine.name.clone(),
                rule: rule.name.clone(),
            },
            canonical_name: format!("{}::{}", machine.name, rule.name),
            params,
            ret_ty: rule.ret_ty.clone().unwrap_or(TypeExpr::Unit),
        });
    }
    None
}

fn resolve_decl_in_list<'a, T>(
    core: &CoreProgram,
    ns: DeclNamespace,
    raw: &str,
    items: &'a [T],
    item_name: impl Fn(&T) -> &str,
) -> Option<&'a T> {
    if let Some(found) = items.iter().find(|it| item_name(it) == raw) {
        return Some(found);
    }
    if let Some((mod_prefix, local)) = raw.rsplit_once("::") {
        let mangled = format!("{}__{local}", mod_prefix.replace("::", "__"));
        if let Some(found) = items.iter().find(|it| item_name(it) == mangled) {
            return Some(found);
        }
        let suffix = format!("::{mod_prefix}");
        if let Some(found) = items.iter().find(|it| {
            let cname = item_name(it);
            core.decl_modules.source_name(cname) == local
                && core
                    .decl_modules
                    .get(ns, cname)
                    .is_some_and(|owner| owner == mod_prefix || owner.ends_with(&suffix))
        }) {
            return Some(found);
        }
        return None;
    }
    let root_mod = core.modules.last().map(|m| m.id.as_str());
    let mut matches = items
        .iter()
        .filter(|it| core.decl_modules.source_name(item_name(it)) == raw);
    let first = matches.next()?;
    let second = matches.next();
    if second.is_none() {
        return Some(first);
    }
    if let Some(root) = root_mod {
        for cand in std::iter::once(first).chain(second).chain(matches) {
            if core
                .decl_modules
                .get(ns, item_name(cand))
                .is_some_and(|owner| owner == root)
            {
                return Some(cand);
            }
        }
    }
    Some(first)
}

fn resolve_grammar<'a>(core: &'a CoreProgram, name: &str) -> Option<&'a CoreGrammar> {
    resolve_decl_in_list(
        core,
        DeclNamespace::Grammar,
        name.trim(),
        &core.grammars,
        |g| g.name.as_str(),
    )
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum CallNode {
    Query(String),
    Fn(String),
    Const(String),
    Law(String),
    MachineRule(String, String),
}

/// Per-hook CST `span_of` reachability map for an `[ide]` manifest specification.
#[expect(
    clippy::struct_excessive_bools,
    reason = "four independent [ide] hook roles (diag, symbols, refs, hover)"
)]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct IdeHookSpanOf {
    /// Whether the configured `diag` hook transitively calls `span_of`.
    pub diag: bool,
    /// Whether the configured `symbols` hook transitively calls `span_of`.
    pub symbols: bool,
    /// Whether the configured `refs` hook transitively calls `span_of`.
    pub refs: bool,
    /// Whether the configured `hover` hook transitively calls `span_of`.
    pub hover: bool,
}

impl IdeHookSpanOf {
    /// Returns `true` iff any configured `[ide]` hook transitively calls `span_of`.
    #[must_use]
    pub const fn any(self) -> bool {
        self.diag || self.symbols || self.refs || self.hover
    }

    /// Returns `true` iff at least one `[ide]` hook is configured and every configured hook
    /// transitively calls `span_of`.
    #[must_use]
    pub const fn all_configured_use_span_of(self, ide: &IdeManifestSpec) -> bool {
        let mut any_configured = false;
        if ide.diag.is_some() {
            any_configured = true;
            if !self.diag {
                return false;
            }
        }
        if ide.symbols.is_some() {
            any_configured = true;
            if !self.symbols {
                return false;
            }
        }
        if ide.refs.is_some() {
            any_configured = true;
            if !self.refs {
                return false;
            }
        }
        if ide.hover.is_some() {
            any_configured = true;
            if !self.hover {
                return false;
            }
        }
        any_configured
    }

    /// Converts per-hook `span_of` flags into a `BTreeMap<String, bool>` keyed by hook role.
    #[must_use]
    pub fn to_map(self) -> BTreeMap<String, bool> {
        BTreeMap::from([
            ("diag".to_owned(), self.diag),
            ("symbols".to_owned(), self.symbols),
            ("refs".to_owned(), self.refs),
            ("hover".to_owned(), self.hover),
        ])
    }
}

struct SpanOfGraph<'a> {
    core: &'a CoreProgram,
    queries: BTreeMap<&'a str, &'a Expr>,
    fns: BTreeMap<&'a str, &'a kayo_lang_core::lang::core_ir::FnDecl>,
    consts: BTreeMap<&'a str, &'a Expr>,
    laws: BTreeMap<&'a str, &'a Expr>,
    machines: BTreeMap<&'a str, &'a CoreMachine>,
}

impl<'a> SpanOfGraph<'a> {
    fn new(core: &'a CoreProgram) -> Self {
        let queries = core
            .queries
            .iter()
            .map(|q| (q.name.as_str(), &q.body))
            .collect();
        let fns = core.fns.iter().map(|f| (f.name.as_str(), f)).collect();
        let consts = core
            .consts
            .iter()
            .map(|c| (c.name.as_str(), &c.value))
            .collect();
        let laws = core
            .laws
            .iter()
            .map(|l| {
                let body = match &l.body {
                    LawBody::Expr(e)
                    | LawBody::ForallVal { body: e, .. }
                    | LawBody::Steps { body: e, .. }
                    | LawBody::Runs { body: e, .. } => e,
                };
                (l.name.as_str(), body)
            })
            .collect();
        let machines = core
            .machines
            .iter()
            .map(|m| (m.name.as_str(), m))
            .collect();
        Self {
            core,
            queries,
            fns,
            consts,
            laws,
            machines,
        }
    }

    fn node_uses_span_of(&self, start: CallNode) -> bool {
        let mut visited: BTreeSet<CallNode> = BTreeSet::from([start.clone()]);
        let mut worklist: Vec<CallNode> = vec![start];

        while let Some(node) = worklist.pop() {
            let found = match &node {
                CallNode::Query(name) => self.queries.get(name.as_str()).is_some_and(|body| {
                    scan_expr_for_span_of(body, &self.machines, &mut visited, &mut worklist)
                }),
                CallNode::Fn(name) => {
                    if let Some((machine, rule)) = self.core.origins.fired_rule(name) {
                        let next = CallNode::MachineRule(machine.to_owned(), rule.to_owned());
                        if visited.insert(next.clone()) {
                            worklist.push(next);
                        }
                    }
                    self.fns.get(name.as_str()).is_some_and(|f| {
                        scan_expr_for_span_of(&f.body, &self.machines, &mut visited, &mut worklist)
                            || f.requires.as_ref().is_some_and(|req| {
                                scan_expr_for_span_of(
                                    req,
                                    &self.machines,
                                    &mut visited,
                                    &mut worklist,
                                )
                            })
                            || f.decreases.as_ref().is_some_and(|dec| {
                                scan_expr_for_span_of(
                                    dec,
                                    &self.machines,
                                    &mut visited,
                                    &mut worklist,
                                )
                            })
                    })
                }
                CallNode::Const(name) => self.consts.get(name.as_str()).is_some_and(|val| {
                    scan_expr_for_span_of(val, &self.machines, &mut visited, &mut worklist)
                }),
                CallNode::Law(name) => self.laws.get(name.as_str()).is_some_and(|body| {
                    scan_expr_for_span_of(body, &self.machines, &mut visited, &mut worklist)
                }),
                CallNode::MachineRule(machine, rule) => {
                    self.machines.get(machine.as_str()).is_some_and(|m| {
                        let mut rule_found = false;
                        for r in &m.rules {
                            if r.name == *rule || r.family() == *rule {
                                r.for_each_expr(|e| {
                                    if !rule_found
                                        && scan_expr_for_span_of(
                                            e,
                                            &self.machines,
                                            &mut visited,
                                            &mut worklist,
                                        )
                                    {
                                        rule_found = true;
                                    }
                                });
                                if rule_found {
                                    return true;
                                }
                            }
                        }
                        false
                    })
                }
            };
            if found {
                return true;
            }
        }
        false
    }

    fn hook_uses_span_of(&self, raw: Option<&str>) -> bool {
        let Some(raw) = raw else {
            return false;
        };
        let Some(hook) = resolve_hook(self.core, raw) else {
            return false;
        };
        let start = match hook.kind {
            HookKind::Query => CallNode::Query(hook.canonical_name),
            HookKind::Fn => CallNode::Fn(hook.canonical_name),
            HookKind::MachineRule { machine, rule } => CallNode::MachineRule(machine, rule),
        };
        self.node_uses_span_of(start)
    }
}

/// Computes per-hook [`IdeHookSpanOf`] reachability for each configured `[ide]` hook (`diag`,
/// `symbols`, `refs`, `hover`), including transitive calls through `fn`, `query`, `const`, `law`,
/// and `machine` rules.
#[must_use]
pub fn ide_hook_span_of_map(core: &CoreProgram, ide_spec: &IdeManifestSpec) -> IdeHookSpanOf {
    let graph = SpanOfGraph::new(core);
    IdeHookSpanOf {
        diag: graph.hook_uses_span_of(ide_spec.diag.as_deref()),
        symbols: graph.hook_uses_span_of(ide_spec.symbols.as_deref()),
        refs: graph.hook_uses_span_of(ide_spec.refs.as_deref()),
        hover: graph.hook_uses_span_of(ide_spec.hover.as_deref()),
    }
}

/// Walks the call graph starting from configured `[ide]` hooks (`diag`, `symbols`, `refs`,
/// `hover`) and returns `true` iff any reachable declaration calls
/// [`CalleeTarget::Builtin`]`(`[`BuiltinOp::SpanOf`]`)`.
#[must_use]
pub fn ide_hooks_use_span_of(core: &CoreProgram, ide: &IdeManifestSpec) -> bool {
    ide_hook_span_of_map(core, ide).any()
}

/// Returns `true` iff the named function, query, or `Machine::rule` in `core` transitively calls
/// [`CalleeTarget::Builtin`]`(`[`BuiltinOp::SpanOf`]`)`.
#[must_use]
pub fn fn_or_rule_uses_span_of(core: &CoreProgram, name: &str) -> bool {
    let trimmed = name.trim();
    if trimmed.is_empty() {
        return false;
    }
    let graph = SpanOfGraph::new(core);
    if let Some(hook) = resolve_hook(core, trimmed) {
        let start = match hook.kind {
            HookKind::Query => CallNode::Query(hook.canonical_name),
            HookKind::Fn => CallNode::Fn(hook.canonical_name),
            HookKind::MachineRule { machine, rule } => CallNode::MachineRule(machine, rule),
        };
        return graph.node_uses_span_of(start);
    }
    if let Some((machine_raw, rule_name)) = trimmed.rsplit_once("::")
        && let Some(machine) = resolve_decl_in_list(
            core,
            DeclNamespace::Machine,
            machine_raw.trim(),
            &core.machines,
            |m| m.name.as_str(),
        )
    {
        return graph.node_uses_span_of(CallNode::MachineRule(
            machine.name.clone(),
            rule_name.trim().to_owned(),
        ));
    }
    false
}

fn expr_contains_span_of(expr: &Expr) -> bool {
    if matches!(
        expr,
        Expr::Call {
            target: CalleeTarget::Builtin(BuiltinOp::SpanOf),
            ..
        }
    ) {
        return true;
    }
    let mut found = false;
    for_each_child(expr, &mut |child| {
        if !found && expr_contains_span_of(child) {
            found = true;
        }
    });
    found
}

/// Returns `true` iff any expression anywhere in `core` directly calls `span_of`.
#[must_use]
pub fn program_contains_span_of(core: &CoreProgram) -> bool {
    let mut found = false;
    core.for_each_expr(|expr| {
        if !found && expr_contains_span_of(expr) {
            found = true;
        }
    });
    found
}

/// Returns a Native/Wasm-compilable [`CoreProgram`] containing all non-`span_of` functions and
/// queries of `core`. When `core` has no grammar/`Cst` or contains no `span_of` calls, returns
/// `Cow::Borrowed(core)` without slicing.
///
/// # Errors
///
/// Returns an error string if slicing or resealing pure queries fails.
pub fn slice_pure_for_native(core: &CoreProgram) -> Result<Cow<'_, CoreProgram>, String> {
    let has_cst = !core.grammars.is_empty() || core.structs.iter().any(|s| s.name == "Cst");
    if !has_cst || !program_contains_span_of(core) {
        return Ok(Cow::Borrowed(core));
    }
    let graph = SpanOfGraph::new(core);
    let mut roots: Vec<DeclKey> = Vec::new();
    for f in &core.fns {
        if !graph.node_uses_span_of(CallNode::Fn(f.name.clone())) {
            roots.push((DeclNamespace::Value, f.name.clone()));
        }
    }
    let pure_queries: Vec<_> = core
        .queries
        .iter()
        .filter(|q| !graph.node_uses_span_of(CallNode::Query(q.name.clone())))
        .cloned()
        .collect();
    if !pure_queries.is_empty() {
        for s in &core.structs {
            roots.push((DeclNamespace::Type, s.name.clone()));
        }
        for e in &core.enums {
            roots.push((DeclNamespace::Type, e.name.clone()));
        }
        for g in &core.grammars {
            roots.push((DeclNamespace::Grammar, g.name.clone()));
        }
        for c in &core.consts {
            if !graph.node_uses_span_of(CallNode::Const(c.name.clone())) {
                roots.push((DeclNamespace::Value, c.name.clone()));
            }
        }
        for l in &core.laws {
            if !graph.node_uses_span_of(CallNode::Law(l.name.clone())) {
                roots.push((DeclNamespace::Law, l.name.clone()));
            }
        }
        for m in &core.machines {
            if m.rules
                .iter()
                .all(|r| !graph.node_uses_span_of(CallNode::MachineRule(m.name.clone(), r.name.clone())))
            {
                roots.push((DeclNamespace::Machine, m.name.clone()));
            }
        }
    }
    let sliced = core
        .try_slice(&roots, SliceProfile::Native)
        .map_err(|e| e.to_string())?;
    let missing_tool_fns: Vec<_> = core
        .fns
        .iter()
        .filter(|f| {
            f.origin == kayo_lang_core::lang::core_ir::FnOrigin::Synthesized
                && f.name.starts_with("__tool__")
                && !graph.node_uses_span_of(CallNode::Fn(f.name.clone()))
                && !sliced.fns.iter().any(|sf| sf.name == f.name)
        })
        .cloned()
        .collect();
    if pure_queries.is_empty() && missing_tool_fns.is_empty() {
        return Ok(Cow::Owned(sliced));
    }
    let with_extras = sliced
        .try_reseal(|draft| {
            if !pure_queries.is_empty() {
                draft.queries = pure_queries;
            }
            draft.fns.extend(missing_tool_fns);
        })
        .map_err(|e| e.to_string())?;
    Ok(Cow::Owned(with_extras))
}

fn enqueue_autonomous_machine_rules(
    machine: &str,
    machines: &BTreeMap<&str, &CoreMachine>,
    visited: &mut BTreeSet<CallNode>,
    worklist: &mut Vec<CallNode>,
) {
    if let Some(m) = machines.get(machine) {
        for r in &m.rules {
            if r.is_autonomous() {
                let next = CallNode::MachineRule(m.name.clone(), r.name.clone());
                if visited.insert(next.clone()) {
                    worklist.push(next);
                }
            }
        }
    }
}

fn scan_expr_for_span_of(
    expr: &Expr,
    machines: &BTreeMap<&str, &CoreMachine>,
    visited: &mut BTreeSet<CallNode>,
    worklist: &mut Vec<CallNode>,
) -> bool {
    match expr {
        Expr::Call { target, .. } => match target {
            CalleeTarget::Builtin(BuiltinOp::SpanOf) => return true,
            CalleeTarget::Fn(callee) => {
                let next = CallNode::Fn(callee.clone());
                if visited.insert(next.clone()) {
                    worklist.push(next);
                }
            }
            CalleeTarget::Query(callee) => {
                let next = CallNode::Query(callee.clone());
                if visited.insert(next.clone()) {
                    worklist.push(next);
                }
            }
            CalleeTarget::Law(callee) => {
                let next = CallNode::Law(callee.clone());
                if visited.insert(next.clone()) {
                    worklist.push(next);
                }
            }
            CalleeTarget::Mapping { mapping, dir } => {
                let next = CallNode::Fn(format!("{mapping}{}", dir.suffix()));
                if visited.insert(next.clone()) {
                    worklist.push(next);
                }
            }
            CalleeTarget::Grammar { .. } | CalleeTarget::Builtin(_) => {}
        },
        Expr::Const(name, _) => {
            let next = CallNode::Const(name.clone());
            if visited.insert(next.clone()) {
                worklist.push(next);
            }
        }
        Expr::MachineRun {
            machine,
            handle_arms,
            ..
        } => {
            enqueue_autonomous_machine_rules(machine, machines, visited, worklist);
            for arm in handle_arms {
                let next = CallNode::MachineRule(machine.clone(), arm.rule_name.clone());
                if visited.insert(next.clone()) {
                    worklist.push(next);
                }
            }
        }
        Expr::MethodCall {
            base, method, args, ..
        } => {
            if let Some(machine) = base.ty().machine_name() {
                if method == "resume" && args.is_empty() {
                    enqueue_autonomous_machine_rules(machine, machines, visited, worklist);
                } else {
                    let next = CallNode::MachineRule(machine.to_owned(), method.clone());
                    if visited.insert(next.clone()) {
                        worklist.push(next);
                    }
                }
            }
        }
        _ => {}
    }
    let mut found = false;
    for_each_child(expr, &mut |child| {
        if !found && scan_expr_for_span_of(child, machines, visited, worklist) {
            found = true;
        }
    });
    found
}

#[derive(Debug)]
struct FilesListCache {
    table: Arc<DocLineTable>,
    hook_results: BTreeMap<String, JsonValue>,
}

/// Validates that a serialized IDE hook payload is either JSON null / `Option::None` or an array
/// (optionally wrapped in `Option::Some`), rejecting malformed non-array values.
///
/// # Errors
///
/// Returns [`IdeProviderError::SpecError`] when `value` unwraps to a non-array JSON value.
pub fn validate_array_or_null<'a>(
    value: &'a JsonValue,
    hook_role: &str,
) -> Result<Option<&'a [JsonValue]>, IdeProviderError> {
    match unwrap_opt_value(value) {
        None => Ok(None),
        Some(JsonValue::Array(items)) => Ok(Some(items.as_slice())),
        Some(other) => Err(IdeProviderError::SpecError(format!(
            "IDE `{hook_role}` hook returned malformed non-array value: {other}"
        ))),
    }
}

#[derive(Debug, Clone)]
struct StatefulMachineState {
    tapes: BTreeMap<String, Val>,
    state: Val,
}

/// `CoreEval`-backed implementation of [`IdeSemanticProvider`] supporting grammar-backed
/// CST (`span_of`-aware) hooks, multi-document `List<(Str, Str)>` hooks, stateful `[tools]`
/// machine rule sessions, and ad-hoc World-2 query/function evaluation with cooperative
/// [`CancelToken`] preemption.
#[derive(Debug, Clone)]
pub struct CoreEvalIdeProvider {
    core: Arc<CoreProgram>,
    ide: IdeManifestSpec,
    spec_name: String,
    world1_digest: String,
    grammar: Option<String>,
    diag_hook: Option<ResolvedHook>,
    symbols_hook: Option<ResolvedHook>,
    refs_hook: Option<ResolvedHook>,
    hover_hook: Option<ResolvedHook>,
    limits: NormativeLimits,
    files_cache: Arc<std::sync::Mutex<Option<FilesListCache>>>,
    machine_states: Arc<std::sync::Mutex<BTreeMap<String, StatefulMachineState>>>,
}

impl CoreEvalIdeProvider {
    /// Creates a new [`CoreEvalIdeProvider`] for a sealed [`CoreProgram`] and optional `[ide]`
    /// manifest section.
    #[must_use]
    pub fn new(core: Arc<CoreProgram>, ide: Option<IdeManifestSpec>, spec_name: String) -> Self {
        let ide = ide.unwrap_or_default();
        let world1_digest = core.compute_world1_digest();
        let grammar = ide
            .grammar
            .as_deref()
            .and_then(|name| resolve_grammar(&core, name))
            .map(|g| g.name.clone());
        let diag_hook = ide.diag.as_deref().and_then(|n| resolve_hook(&core, n));
        let symbols_hook = ide.symbols.as_deref().and_then(|n| resolve_hook(&core, n));
        let refs_hook = ide.refs.as_deref().and_then(|n| resolve_hook(&core, n));
        let hover_hook = ide.hover.as_deref().and_then(|n| resolve_hook(&core, n));
        Self {
            core,
            ide,
            spec_name,
            world1_digest,
            grammar,
            diag_hook,
            symbols_hook,
            refs_hook,
            hover_hook,
            limits: NormativeLimits::DEFAULT,
            files_cache: Arc::new(std::sync::Mutex::new(None)),
            machine_states: Arc::new(std::sync::Mutex::new(BTreeMap::new())),
        }
    }

    /// Overrides the [`NormativeLimits`] applied during `core_eval` invocations.
    #[must_use]
    pub fn with_limits(mut self, limits: NormativeLimits) -> Self {
        self.limits = limits;
        self.files_cache = Arc::new(std::sync::Mutex::new(None));
        self
    }

    fn cached_doc_table(&self, docs: &BTreeMap<String, String>) -> Arc<DocLineTable> {
        if let Ok(mut guard) = self.files_cache.lock() {
            if let Some(entry) = guard.as_ref()
                && entry.table.matches_docs(docs)
            {
                return Arc::clone(&entry.table);
            }
            let table = Arc::new(DocLineTable::from_docs(docs));
            *guard = Some(FilesListCache {
                table: Arc::clone(&table),
                hook_results: BTreeMap::new(),
            });
            return table;
        }
        Arc::new(DocLineTable::from_docs(docs))
    }

    fn eval_files_list_hook_cached(
        &self,
        hook: &ResolvedHook,
        docs: &BTreeMap<String, String>,
        cancel: &CancelToken,
        expected_gen: u64,
    ) -> Result<JsonValue, IdeProviderError> {
        if matches!(hook.kind, HookKind::MachineRule { .. }) {
            let val = self.eval_hook_direct(hook, vec![docs_to_val(docs)], cancel, expected_gen)?;
            return Ok(val_to_json(&val));
        }
        if let Ok(guard) = self.files_cache.lock()
            && let Some(entry) = guard.as_ref()
            && entry.table.matches_docs(docs)
            && let Some(cached) = entry.hook_results.get(&hook.canonical_name)
        {
            return Ok(cached.clone());
        }
        let val = self.eval_hook_direct(hook, vec![docs_to_val(docs)], cancel, expected_gen)?;
        let json = val_to_json(&val);
        if let Ok(mut guard) = self.files_cache.lock()
            && let Some(entry) = guard.as_mut()
            && entry.table.matches_docs(docs)
        {
            entry
                .hook_results
                .insert(hook.canonical_name.clone(), json.clone());
        }
        Ok(json)
    }

    /// Returns the underlying sealed [`CoreProgram`].
    #[must_use]
    pub const fn core_program(&self) -> &Arc<CoreProgram> {
        &self.core
    }

    /// Returns the `[ide]` manifest configuration used by this provider.
    #[must_use]
    pub const fn ide_spec(&self) -> &IdeManifestSpec {
        &self.ide
    }

    fn active_grammar(&self) -> Option<&CoreGrammar> {
        let name = self.grammar.as_deref()?;
        self.core.grammars.iter().find(|g| g.name == name)
    }

    fn classify_analyze_input(&self, hook: &ResolvedHook) -> AnalyzeInputMode {
        match hook.params.as_slice() {
            [p] if is_files_list_type(&p.ty) => AnalyzeInputMode::FilesList,
            [p] if self.is_grammar_ast_type(&p.ty) => AnalyzeInputMode::GrammarAst,
            [p] if self.is_grammar_cst_type(&p.ty) => AnalyzeInputMode::GrammarCst,
            [p] if matches!(p.ty, TypeExpr::Str) => AnalyzeInputMode::DocText,
            [p0, p1] if matches!((&p0.ty, &p1.ty), (TypeExpr::Str, TypeExpr::Str)) => {
                AnalyzeInputMode::UriAndText
            }
            _ => AnalyzeInputMode::Unsupported,
        }
    }

    fn is_grammar_ast_type(&self, ty: &TypeExpr) -> bool {
        let Some(g) = self.active_grammar() else {
            return false;
        };
        matches!(ty, TypeExpr::Named(name, args) if args.is_empty() && name == &g.ast_ty)
    }

    fn is_grammar_cst_type(&self, ty: &TypeExpr) -> bool {
        let Some(g) = self.active_grammar() else {
            return false;
        };
        matches!(
            ty,
            TypeExpr::Named(name, args)
                if name == "Cst"
                    && matches!(args.as_slice(), [TypeExpr::Named(inner, inner_args)] if inner_args.is_empty() && inner == &g.ast_ty)
        )
    }

    fn eval_hook_direct(
        &self,
        hook: &ResolvedHook,
        args: Vec<Val>,
        cancel: &CancelToken,
        expected_gen: u64,
    ) -> Result<Val, IdeProviderError> {
        if cancel.is_stale(expected_gen) || cancel.is_cancelled() {
            return Err(IdeProviderError::Cancelled);
        }
        let hooks = BTreeMap::new();
        match &hook.kind {
            HookKind::Query => outcome_to_result(eval_query_with_cancel(
                &self.core,
                &hook.canonical_name,
                args,
                &hooks,
                self.limits,
                cancel.clone(),
                expected_gen,
            )),
            HookKind::Fn => outcome_to_result(eval_fn_with_cancel(
                &self.core,
                &hook.canonical_name,
                args,
                &hooks,
                self.limits,
                cancel.clone(),
                expected_gen,
            )),
            HookKind::MachineRule { machine, rule } => {
                let info = ToolHandlerInfo {
                    tool: String::new(),
                    handler: machine.clone(),
                    stateless: false,
                    effects: Vec::new(),
                    rules: Vec::new(),
                };
                let (prev_tapes, prev_state) = {
                    let states = self
                        .machine_states
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    states.get(machine).map_or((None, None), |st| {
                        (Some(st.tapes.clone()), Some(st.state.clone()))
                    })
                };
                if cancel.is_stale(expected_gen) || cancel.is_cancelled() {
                    return Err(IdeProviderError::Cancelled);
                }
                let res = crate::lang::tool_registry::call_stateful_tool_rule_core(
                    &self.core,
                    &info,
                    rule,
                    &args,
                    prev_tapes,
                    prev_state,
                    self.limits,
                )
                .map_err(|err| match err {
                    kayo_lang_core::lang::span::LangError::Refusal {
                        code: "tool-eval-incomplete",
                        message,
                        ..
                    } => IdeProviderError::BudgetExceeded(message),
                    kayo_lang_core::lang::span::LangError::Refusal {
                        code: "tool-eval-soundness-fault",
                        message,
                        ..
                    } => IdeProviderError::SoundnessFault(message),
                    kayo_lang_core::lang::span::LangError::Refusal {
                        code: "tool-eval-refused",
                        message,
                        ..
                    } if message.contains(CANCELLED_REFUSAL) => IdeProviderError::Cancelled,
                    other => IdeProviderError::SpecError(other.to_string()),
                })?;
                if cancel.is_stale(expected_gen) || cancel.is_cancelled() {
                    return Err(IdeProviderError::Cancelled);
                }
                let mut states = self
                    .machine_states
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                states.insert(
                    machine.clone(),
                    StatefulMachineState {
                        tapes: res.next_tapes,
                        state: res.next_state,
                    },
                );
                drop(states);
                Ok(res.returned)
            }
        }
    }

    fn eval_synthetic_test(
        &self,
        body: Expr,
        cancel: &CancelToken,
        expected_gen: u64,
    ) -> Result<Val, IdeProviderError> {
        let test = TestDecl {
            name: "__ide_provider_eval".to_owned(),
            hook_binds: Vec::new(),
            body,
        };
        let program = self
            .core
            .with_tests(vec![test])
            .map_err(|err| IdeProviderError::SpecError(err.to_string()))?;
        let outcome = eval_program_with_cancel(
            &program,
            &BTreeMap::new(),
            self.limits,
            cancel.clone(),
            expected_gen,
        );
        outcome_to_result(outcome)
    }

    fn run_ast_analyze_batch(
        &self,
        grammar: &CoreGrammar,
        src: &str,
        slots: AstAnalyzeSlots<'_>,
        cancel: &CancelToken,
        expected_gen: u64,
    ) -> Result<Option<AstBatchOutput>, IdeProviderError> {
        let cst_var = VarId {
            id: 0,
            name_hint: "cst".to_owned(),
        };
        let doc_var = VarId {
            id: 1,
            name_hint: "doc".to_owned(),
        };
        let ast_ty = named_core_ty(&self.core, &grammar.ast_ty);
        let cst_ty = CoreTy::Struct("Cst".to_owned(), vec![ast_ty.clone()]);

        let build_slot = |slot: Option<(&ResolvedHook, AnalyzeInputMode)>| -> Result<(Expr, CoreTy), IdeProviderError> {
            let Some((hook, mode)) = slot else {
                return Ok((Expr::Unit(CoreTy::Unit), CoreTy::Unit));
            };
            let arg_expr = match mode {
                AnalyzeInputMode::GrammarCst => Expr::Var(cst_var.clone(), cst_ty.clone()),
                _ => Expr::Var(doc_var.clone(), ast_ty.clone()),
            };
            let ret_ty = type_expr_to_core_ty(&self.core, &hook.ret_ty);
            let call = hook_call_expr(hook, vec![arg_expr], ret_ty.clone())?;
            Ok((call, ret_ty))
        };

        let (diag_expr, diag_ty) = build_slot(slots.diag)?;
        let (sym_expr, sym_ty) = build_slot(slots.symbols)?;
        let (ref_expr, ref_ty) = build_slot(slots.refs)?;

        let right_ty = CoreTy::Pair(Box::new(sym_ty), Box::new(ref_ty));
        let right_pair = Expr::Tuple(Box::new(sym_expr), Box::new(ref_expr), right_ty.clone());
        let outer_ty = CoreTy::Pair(Box::new(diag_ty), Box::new(right_ty));
        let tuple_expr = Expr::Tuple(Box::new(diag_expr), Box::new(right_pair), outer_ty.clone());

        let match_expr = wrap_with_parse_cst(grammar, src, &cst_var, &doc_var, &ast_ty, &cst_ty, tuple_expr, outer_ty);
        let val = self.eval_synthetic_test(match_expr, cancel, expected_gen)?;
        match val {
            Val::None => Ok(None),
            Val::Some(inner) => match *inner {
                Val::Tuple(d, rest) => match *rest {
                    Val::Tuple(s, r) => Ok(Some(AstBatchOutput {
                        diag: slots.diag.map(|_| *d),
                        symbols: slots.symbols.map(|_| *s),
                        refs: slots.refs.map(|_| *r),
                    })),
                    other => Err(IdeProviderError::SpecError(format!(
                        "unexpected analyze batch result shape: {other:?}"
                    ))),
                },
                other => Err(IdeProviderError::SpecError(format!(
                    "unexpected analyze batch result shape: {other:?}"
                ))),
            },
            other => Err(IdeProviderError::SpecError(format!(
                "unexpected CST analyze outcome: {other:?}"
            ))),
        }
    }

    fn run_direct_hook_for_docs(
        &self,
        hook: &ResolvedHook,
        mode: AnalyzeInputMode,
        docs: &BTreeMap<String, String>,
        focus_uri: Option<&str>,
        cancel: &CancelToken,
        expected_gen: u64,
    ) -> Result<Vec<(Option<String>, JsonValue)>, IdeProviderError> {
        match mode {
            AnalyzeInputMode::FilesList => {
                let json = self.eval_files_list_hook_cached(hook, docs, cancel, expected_gen)?;
                Ok(vec![(focus_uri.map(str::to_owned), json)])
            }
            AnalyzeInputMode::DocText => {
                let mut out = Vec::new();
                for (uri, text) in target_docs(docs, focus_uri) {
                    if cancel.is_stale(expected_gen) || cancel.is_cancelled() {
                        return Err(IdeProviderError::Cancelled);
                    }
                    let val = self.eval_hook_direct(
                        hook,
                        vec![Val::str(text)],
                        cancel,
                        expected_gen,
                    )?;
                    out.push((Some(uri.to_owned()), val_to_json(&val)));
                }
                Ok(out)
            }
            AnalyzeInputMode::UriAndText => {
                let mut out = Vec::new();
                for (uri, text) in target_docs(docs, focus_uri) {
                    if cancel.is_stale(expected_gen) || cancel.is_cancelled() {
                        return Err(IdeProviderError::Cancelled);
                    }
                    let val = self.eval_hook_direct(
                        hook,
                        vec![Val::str(uri), Val::str(text)],
                        cancel,
                        expected_gen,
                    )?;
                    out.push((Some(uri.to_owned()), val_to_json(&val)));
                }
                Ok(out)
            }
            AnalyzeInputMode::GrammarAst | AnalyzeInputMode::GrammarCst => Ok(Vec::new()),
            AnalyzeInputMode::Unsupported => Err(IdeProviderError::Unsupported(format!(
                "unsupported parameter signature for IDE hook `{}`",
                hook.canonical_name
            ))),
        }
    }

    fn eval_hover_hook(
        &self,
        hook: &ResolvedHook,
        req: &HoverRequest<'_>,
        cancel: &CancelToken,
        expected_gen: u64,
    ) -> Result<Val, IdeProviderError> {
        let offset_u64 = u64::try_from(req.byte_offset).unwrap_or(u64::MAX);
        if let Some(res) =
            self.try_eval_grammar_hover_hook(hook, req, offset_u64, cancel, expected_gen)?
        {
            return Ok(res);
        }
        let args = match hook.params.as_slice() {
            [p0, p1, p2]
                if is_files_list_type(&p0.ty)
                    && matches!(p1.ty, TypeExpr::Str)
                    && is_int_type(&p2.ty) =>
            {
                vec![
                    docs_to_val(req.docs),
                    Val::str(req.uri.to_owned()),
                    int_val_for_type(offset_u64, &p2.ty),
                ]
            }
            [p0, p1, p2, p3]
                if is_files_list_type(&p0.ty)
                    && matches!(p1.ty, TypeExpr::Str)
                    && is_int_type(&p2.ty)
                    && is_int_type(&p3.ty) =>
            {
                vec![
                    docs_to_val(req.docs),
                    Val::str(req.uri.to_owned()),
                    int_val_for_type(u64::from(req.line), &p2.ty),
                    int_val_for_type(u64::from(req.col), &p3.ty),
                ]
            }
            [p0, p1] if matches!(p0.ty, TypeExpr::Str) && is_int_type(&p1.ty) => vec![
                Val::str(req.text.to_owned()),
                int_val_for_type(offset_u64, &p1.ty),
            ],
            [p0, p1, p2]
                if matches!(p0.ty, TypeExpr::Str) && is_int_type(&p1.ty) && is_int_type(&p2.ty) =>
            {
                vec![
                    Val::str(req.text.to_owned()),
                    int_val_for_type(u64::from(req.line), &p1.ty),
                    int_val_for_type(u64::from(req.col), &p2.ty),
                ]
            }
            [p0, p1, p2]
                if matches!((&p0.ty, &p1.ty), (TypeExpr::Str, TypeExpr::Str))
                    && is_int_type(&p2.ty) =>
            {
                vec![
                    Val::str(req.uri.to_owned()),
                    Val::str(req.text.to_owned()),
                    int_val_for_type(offset_u64, &p2.ty),
                ]
            }
            [p0, p1, p2, p3]
                if matches!((&p0.ty, &p1.ty), (TypeExpr::Str, TypeExpr::Str))
                    && is_int_type(&p2.ty)
                    && is_int_type(&p3.ty) =>
            {
                vec![
                    Val::str(req.uri.to_owned()),
                    Val::str(req.text.to_owned()),
                    int_val_for_type(u64::from(req.line), &p2.ty),
                    int_val_for_type(u64::from(req.col), &p3.ty),
                ]
            }
            _ => {
                return Err(IdeProviderError::Unsupported(format!(
                    "unsupported parameter signature for hover hook `{}`",
                    hook.canonical_name
                )));
            }
        };
        self.eval_hook_direct(hook, args, cancel, expected_gen)
    }

    fn try_eval_grammar_hover_hook(
        &self,
        hook: &ResolvedHook,
        req: &HoverRequest<'_>,
        offset_u64: u64,
        cancel: &CancelToken,
        expected_gen: u64,
    ) -> Result<Option<Val>, IdeProviderError> {
        let (takes_cst, extra_args) = match hook.params.as_slice() {
            [p0, p1, p2]
                if (self.is_grammar_ast_type(&p0.ty) || self.is_grammar_cst_type(&p0.ty))
                    && is_int_type(&p1.ty)
                    && is_int_type(&p2.ty) =>
            {
                (
                    self.is_grammar_cst_type(&p0.ty),
                    vec![
                        core_int_expr(u64::from(req.line), &p1.ty),
                        core_int_expr(u64::from(req.col), &p2.ty),
                    ],
                )
            }
            [p0, p1]
                if (self.is_grammar_ast_type(&p0.ty) || self.is_grammar_cst_type(&p0.ty))
                    && is_int_type(&p1.ty) =>
            {
                (
                    self.is_grammar_cst_type(&p0.ty),
                    vec![core_int_expr(offset_u64, &p1.ty)],
                )
            }
            _ => return Ok(None),
        };
        let Some(grammar) = self.active_grammar() else {
            return Ok(Some(Val::None));
        };
        self.eval_grammar_hover(
            grammar,
            hook,
            takes_cst,
            req.text,
            extra_args,
            cancel,
            expected_gen,
        )
        .map(Some)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "passes grammar, hook, CST mode, source text, extra args, and cancel snapshot"
    )]
    fn eval_grammar_hover(
        &self,
        grammar: &CoreGrammar,
        hook: &ResolvedHook,
        takes_cst: bool,
        src: &str,
        extra_args: Vec<Expr>,
        cancel: &CancelToken,
        expected_gen: u64,
    ) -> Result<Val, IdeProviderError> {
        let cst_var = VarId {
            id: 0,
            name_hint: "cst".to_owned(),
        };
        let doc_var = VarId {
            id: 1,
            name_hint: "doc".to_owned(),
        };
        let ast_ty = named_core_ty(&self.core, &grammar.ast_ty);
        let cst_ty = CoreTy::Struct("Cst".to_owned(), vec![ast_ty.clone()]);
        let first_arg = if takes_cst {
            Expr::Var(cst_var.clone(), cst_ty.clone())
        } else {
            Expr::Var(doc_var.clone(), ast_ty.clone())
        };
        let mut call_args = Vec::with_capacity(1 + extra_args.len());
        call_args.push(first_arg);
        call_args.extend(extra_args);
        let ret_ty = type_expr_to_core_ty(&self.core, &hook.ret_ty);
        let call = hook_call_expr(hook, call_args, ret_ty.clone())?;
        let match_expr =
            wrap_with_parse_cst(grammar, src, &cst_var, &doc_var, &ast_ty, &cst_ty, call, ret_ty);
        let val = self.eval_synthetic_test(match_expr, cancel, expected_gen)?;
        match val {
            Val::None => Ok(Val::None),
            Val::Some(inner) => Ok(*inner),
            other => Ok(other),
        }
    }

    fn eval_query_with_grammar_ast_arg(
        &self,
        hook: &ResolvedHook,
        args: &[JsonValue],
        cancel: &CancelToken,
        expected_gen: u64,
    ) -> Result<Option<Val>, IdeProviderError> {
        // Check whether any argument is a JSON string targeting a grammar's AST or Cst<Ast> type.
        let mut grammar_match: Option<(usize, &CoreGrammar, bool, &str)> = None;
        for (idx, (param, arg)) in hook.params.iter().zip(args).enumerate() {
            if let Some(src) = arg.as_str()
                && let Some((g, is_cst)) = find_grammar_for_param(&self.core, &param.ty)
            {
                if grammar_match.is_some() {
                    return Ok(None);
                }
                grammar_match = Some((idx, g, is_cst, src));
            }
        }
        let Some((ast_idx, grammar, is_cst, src)) = grammar_match else {
            return Ok(None);
        };

        let cst_var = VarId {
            id: 0,
            name_hint: "cst".to_owned(),
        };
        let doc_var = VarId {
            id: 1,
            name_hint: "doc".to_owned(),
        };
        let ast_ty = named_core_ty(&self.core, &grammar.ast_ty);
        let cst_ty = CoreTy::Struct("Cst".to_owned(), vec![ast_ty.clone()]);

        let mut arg_exprs = Vec::with_capacity(args.len());
        for (idx, (param, arg)) in hook.params.iter().zip(args).enumerate() {
            if idx == ast_idx {
                arg_exprs.push(if is_cst {
                    Expr::Var(cst_var.clone(), cst_ty.clone())
                } else {
                    Expr::Var(doc_var.clone(), ast_ty.clone())
                });
            } else {
                let val = json_to_val_for_type(&self.core, &param.ty, arg)?;
                let core_ty = type_expr_to_core_ty(&self.core, &param.ty);
                arg_exprs.push(val_to_core_expr(&self.core, &val, &core_ty)?);
            }
        }

        let ret_ty = type_expr_to_core_ty(&self.core, &hook.ret_ty);
        let call = hook_call_expr(hook, arg_exprs, ret_ty.clone())?;
        let match_expr =
            wrap_with_parse_cst(grammar, src, &cst_var, &doc_var, &ast_ty, &cst_ty, call, ret_ty);
        let out = self.eval_synthetic_test(match_expr, cancel, expected_gen)?;
        match out {
            Val::Some(inner) => Ok(Some(*inner)),
            Val::None => Err(IdeProviderError::SpecError(format!(
                "failed to parse source with grammar `{}` for query `{}`",
                grammar.name, hook.canonical_name
            ))),
            other => Ok(Some(other)),
        }
    }

    fn try_eval_grammar_op_query(
        &self,
        name: &str,
        args: &[JsonValue],
        cancel: &CancelToken,
        expected_gen: u64,
    ) -> Result<Option<JsonValue>, IdeProviderError> {
        let Some((grammar, op)) = parse_grammar_op_name(&self.core, name) else {
            return Ok(None);
        };
        if args.len() != 1 {
            return Err(IdeProviderError::SpecError(format!(
                "grammar operation `{name}` expects 1 argument, got {}",
                args.len()
            )));
        }
        let Some(src) = args[0].as_str() else {
            return Err(IdeProviderError::SpecError(format!(
                "grammar operation `{name}` expects a string argument"
            )));
        };
        let ast_ty = named_core_ty(&self.core, &grammar.ast_ty);
        let ret_ty = match op {
            GrammarOp::ParseStr => CoreTy::Option(Box::new(ast_ty)),
            GrammarOp::ParseCst => {
                CoreTy::Option(Box::new(CoreTy::Struct("Cst".to_owned(), vec![ast_ty])))
            }
            GrammarOp::ParseArena => CoreTy::Result(
                Box::new(CoreTy::Struct("SyntaxArena".to_owned(), Vec::new())),
                Box::new(CoreTy::Str),
            ),
            GrammarOp::Lex => CoreTy::List(Box::new(CoreTy::Str)),
            _ => {
                return Err(IdeProviderError::Unsupported(format!(
                    "grammar operation `{name}` is not supported via JSON query arguments"
                )));
            }
        };
        let call = Expr::Call {
            generic_args: Vec::new(),
            builtin: None,
            target: CalleeTarget::Grammar {
                grammar: grammar.name.clone(),
                op,
            },
            callee: format!("{}{}", grammar.name, op.suffix()),
            args: vec![Expr::Str(src.to_owned(), CoreTy::Str)],
            result_ty: ret_ty,
        };
        let val = self.eval_synthetic_test(call, cancel, expected_gen)?;
        Ok(Some(val_to_json(&val)))
    }
    /// Runs a selected subset of `[ide]` analyze hooks (`run_diag`, `run_symbols`, `run_refs`) on
    /// `CoreEval`.
    ///
    /// # Errors
    ///
    /// Returns [`IdeProviderError`] on cancellation, spec refusal, budget exhaustion, or malformed
    /// hook output.
    pub fn analyze_selected(
        &self,
        docs: &BTreeMap<String, String>,
        focus_uri: Option<&str>,
        run_diag: bool,
        run_symbols: bool,
        run_refs: bool,
        cancel: &CancelToken,
    ) -> Result<IdeSemanticOutput, IdeProviderError> {
        let expected_gen = cancel.snapshot_gen();
        if expected_gen != 0 || cancel.is_cancelled() {
            return Err(IdeProviderError::Cancelled);
        }
        let table = self.cached_doc_table(docs);
        let mut output = IdeSemanticOutput::default();

        let diag_mode = if run_diag {
            self.diag_hook
                .as_ref()
                .map(|h| (h, self.classify_analyze_input(h)))
        } else {
            None
        };
        let sym_mode = if run_symbols {
            self.symbols_hook
                .as_ref()
                .map(|h| (h, self.classify_analyze_input(h)))
        } else {
            None
        };
        let ref_mode = if run_refs {
            self.refs_hook
                .as_ref()
                .map(|h| (h, self.classify_analyze_input(h)))
        } else {
            None
        };

        let ast_diag = diag_mode.filter(|(_, m)| m.is_grammar());
        let ast_sym = sym_mode.filter(|(_, m)| m.is_grammar());
        let ast_ref = ref_mode.filter(|(_, m)| m.is_grammar());

        if (ast_diag.is_some() || ast_sym.is_some() || ast_ref.is_some())
            && let Some(grammar) = self.active_grammar()
        {
            for (uri, text) in target_docs(docs, focus_uri) {
                if cancel.is_stale(expected_gen) || cancel.is_cancelled() {
                    return Err(IdeProviderError::Cancelled);
                }
                let slots = AstAnalyzeSlots {
                    diag: ast_diag,
                    symbols: ast_sym,
                    refs: ast_ref,
                };
                if let Some(batch) =
                    self.run_ast_analyze_batch(grammar, text, slots, cancel, expected_gen)?
                {
                    let doc_focus = Some(uri);
                    if let Some(v) = batch.diag {
                        let json = val_to_json(&v);
                        let _ = validate_array_or_null(&json, "diag")?;
                        output
                            .diagnostics
                            .extend(table.project_diagnostics(&json, doc_focus));
                    }
                    if let Some(v) = batch.symbols {
                        let json = val_to_json(&v);
                        let _ = validate_array_or_null(&json, "symbols")?;
                        output
                            .symbols
                            .extend(table.project_symbols(&json, doc_focus));
                    }
                    if let Some(v) = batch.refs {
                        let json = val_to_json(&v);
                        let _ = validate_array_or_null(&json, "refs")?;
                        output.refs.extend(table.project_refs(&json, doc_focus));
                    }
                }
            }
        }

        if let Some((hook, mode)) = diag_mode.filter(|(_, m)| !m.is_grammar()) {
            for (proj_focus, json) in
                self.run_direct_hook_for_docs(hook, mode, docs, focus_uri, cancel, expected_gen)?
            {
                let _ = validate_array_or_null(&json, "diag")?;
                output
                    .diagnostics
                    .extend(table.project_diagnostics(&json, proj_focus.as_deref()));
            }
        }

        if let Some((hook, mode)) = sym_mode.filter(|(_, m)| !m.is_grammar()) {
            for (proj_focus, json) in
                self.run_direct_hook_for_docs(hook, mode, docs, focus_uri, cancel, expected_gen)?
            {
                let _ = validate_array_or_null(&json, "symbols")?;
                output
                    .symbols
                    .extend(table.project_symbols(&json, proj_focus.as_deref()));
            }
        }

        if let Some((hook, mode)) = ref_mode.filter(|(_, m)| !m.is_grammar()) {
            for (proj_focus, json) in
                self.run_direct_hook_for_docs(hook, mode, docs, focus_uri, cancel, expected_gen)?
            {
                let _ = validate_array_or_null(&json, "refs")?;
                output
                    .refs
                    .extend(table.project_refs(&json, proj_focus.as_deref()));
            }
        }

        Ok(output)
    }
}

impl IdeSemanticProvider for CoreEvalIdeProvider {
    fn capabilities(&self) -> IdeCapabilities {
        IdeCapabilities {
            spec_name: self.spec_name.clone(),
            world1_digest: self.world1_digest.clone(),
            has_grammar: self.grammar.is_some(),
            grammar_name: self.grammar.clone(),
            extensions: self.ide.extensions.clone(),
            has_diag: self.diag_hook.is_some(),
            has_symbols: self.symbols_hook.is_some(),
            has_refs: self.refs_hook.is_some(),
            has_hover: self.hover_hook.is_some(),
            law_count: self.core.laws.len(),
            machine_count: self.core.machines.len(),
        }
    }

    fn analyze(
        &self,
        docs: &BTreeMap<String, String>,
        focus_uri: Option<&str>,
        cancel: &CancelToken,
    ) -> Result<IdeSemanticOutput, IdeProviderError> {
        self.analyze_selected(docs, focus_uri, true, true, true, cancel)
    }

    fn hover(
        &self,
        docs: &BTreeMap<String, String>,
        uri: &str,
        line: u32,
        col: u32,
        cancel: &CancelToken,
    ) -> Result<Option<IdeHover>, IdeProviderError> {
        let expected_gen = cancel.snapshot_gen();
        if expected_gen != 0 || cancel.is_cancelled() {
            return Err(IdeProviderError::Cancelled);
        }
        let Some(hook) = &self.hover_hook else {
            return Ok(None);
        };
        let Some(text) = docs.get(uri) else {
            return Ok(None);
        };
        let table = self.cached_doc_table(docs);
        let Some(byte_offset) = table.byte_offset(uri, line, col) else {
            return Ok(None);
        };
        let req = HoverRequest {
            docs,
            uri,
            text,
            line,
            col,
            byte_offset,
        };
        let val = self.eval_hover_hook(hook, &req, cancel, expected_gen)?;
        Ok(table.project_hover(&val_to_json(&val), Some(uri)))
    }

    fn eval_query(
        &self,
        query_name: &str,
        args: &[JsonValue],
        cancel: &CancelToken,
    ) -> Result<JsonValue, IdeProviderError> {
        let expected_gen = cancel.snapshot_gen();
        if expected_gen != 0 || cancel.is_cancelled() {
            return Err(IdeProviderError::Cancelled);
        }
        let trimmed = query_name.trim();

        // Support inline call notation `fn_name(json_arg1, json_arg2)` when `args` is empty.
        let (effective_name, owned_args);
        let effective_args = if args.is_empty()
            && let Some((callee, parsed_args)) = parse_inline_call_query(trimmed)
        {
            effective_name = callee;
            owned_args = parsed_args;
            owned_args.as_slice()
        } else {
            effective_name = trimmed;
            args
        };

        if let Some(hook) = resolve_hook(&self.core, effective_name) {
            if hook.params.len() != effective_args.len() {
                return Err(IdeProviderError::SpecError(format!(
                    "query `{effective_name}` expects {} argument(s), got {}",
                    hook.params.len(),
                    effective_args.len()
                )));
            }
            if let Some(val) = self.eval_query_with_grammar_ast_arg(
                &hook,
                effective_args,
                cancel,
                expected_gen,
            )? {
                return Ok(val_to_json(&val));
            }
            let mut typed_args = Vec::with_capacity(effective_args.len());
            for (param, arg) in hook.params.iter().zip(effective_args) {
                typed_args.push(json_to_val_for_type(&self.core, &param.ty, arg)?);
            }
            let val = self.eval_hook_direct(&hook, typed_args, cancel, expected_gen)?;
            return Ok(val_to_json(&val));
        }

        if let Some(json) =
            self.try_eval_grammar_op_query(effective_name, effective_args, cancel, expected_gen)?
        {
            return Ok(json);
        }

        Err(IdeProviderError::Unsupported(format!(
            "unknown query or function `{query_name}`"
        )))
    }
}

#[derive(Debug, Clone, Copy)]
struct AstAnalyzeSlots<'a> {
    diag: Option<(&'a ResolvedHook, AnalyzeInputMode)>,
    symbols: Option<(&'a ResolvedHook, AnalyzeInputMode)>,
    refs: Option<(&'a ResolvedHook, AnalyzeInputMode)>,
}

struct AstBatchOutput {
    diag: Option<Val>,
    symbols: Option<Val>,
    refs: Option<Val>,
}

struct HoverRequest<'a> {
    docs: &'a BTreeMap<String, String>,
    uri: &'a str,
    text: &'a str,
    line: u32,
    col: u32,
    byte_offset: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AnalyzeInputMode {
    FilesList,
    GrammarAst,
    GrammarCst,
    DocText,
    UriAndText,
    Unsupported,
}

impl AnalyzeInputMode {
    const fn is_grammar(self) -> bool {
        matches!(self, Self::GrammarAst | Self::GrammarCst)
    }
}

fn target_docs<'a>(
    docs: &'a BTreeMap<String, String>,
    focus_uri: Option<&'a str>,
) -> Vec<(&'a str, &'a str)> {
    if let Some(uri) = focus_uri {
        return docs
            .get_key_value(uri)
            .map(|(k, v)| vec![(k.as_str(), v.as_str())])
            .unwrap_or_default();
    }
    docs.iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect()
}

fn docs_to_val(docs: &BTreeMap<String, String>) -> Val {
    let entries: Vec<Val> = docs
        .iter()
        .map(|(uri, text)| {
            Val::Tuple(
                Box::new(Val::str(uri.clone())),
                Box::new(Val::str(text.clone())),
            )
        })
        .collect();
    Val::List(entries.into())
}

fn outcome_to_result(outcome: EvalOutcome) -> Result<Val, IdeProviderError> {
    match outcome {
        EvalOutcome::Finished(val) => Ok(val),
        EvalOutcome::Refused(reason) if reason == CANCELLED_REFUSAL => {
            Err(IdeProviderError::Cancelled)
        }
        EvalOutcome::Refused(reason) => Err(IdeProviderError::SpecError(reason)),
        EvalOutcome::Incomplete { reason } => Err(IdeProviderError::BudgetExceeded(reason)),
        EvalOutcome::SoundnessFault { reason } => Err(IdeProviderError::SoundnessFault(reason)),
    }
}

fn is_files_list_type(ty: &TypeExpr) -> bool {
    let TypeExpr::List(inner) = ty else {
        return false;
    };
    matches!(
        inner.as_ref(),
        TypeExpr::Tuple(a, b, false) if matches!((a.as_ref(), b.as_ref()), (TypeExpr::Str, TypeExpr::Str))
    )
}

const fn is_int_type(ty: &TypeExpr) -> bool {
    matches!(
        ty,
        TypeExpr::Int
            | TypeExpr::U8
            | TypeExpr::U16
            | TypeExpr::U32
            | TypeExpr::U64
            | TypeExpr::I64
            | TypeExpr::U256
    )
}

fn int_val_for_type(value: u64, ty: &TypeExpr) -> Val {
    let width = IntWidth::from_type(ty);
    match width {
        IntWidth::Int => Val::Z(kayo_native_rt::KayoInt::from(value)),
        IntWidth::U256 => Val::U256(KayoU256::from_u64(value)),
        _ => Val::Int(width, mask_width(width, i128::from(value))),
    }
}

fn core_int_expr(value: u64, ty: &TypeExpr) -> Expr {
    let width = IntWidth::from_type(ty);
    Expr::Int(mask_width(width, i128::from(value)), CoreTy::Int(width))
}

fn hook_call_expr(
    hook: &ResolvedHook,
    args: Vec<Expr>,
    result_ty: CoreTy,
) -> Result<Expr, IdeProviderError> {
    let target = match &hook.kind {
        HookKind::Query => CalleeTarget::Query(hook.canonical_name.clone()),
        HookKind::Fn => CalleeTarget::Fn(hook.canonical_name.clone()),
        HookKind::MachineRule { .. } => {
            return Err(IdeProviderError::Unsupported(format!(
                "grammar AST/CST wrapper is not supported for stateful machine rule `{}`",
                hook.canonical_name
            )));
        }
    };
    Ok(Expr::Call {
        generic_args: Vec::new(),
        builtin: None,
        target,
        callee: hook.canonical_name.clone(),
        args,
        result_ty,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "constructs the canonical G_parse_cst match/let wrapper expression"
)]
fn wrap_with_parse_cst(
    grammar: &CoreGrammar,
    src: &str,
    cst_var: &VarId,
    doc_var: &VarId,
    ast_ty: &CoreTy,
    cst_ty: &CoreTy,
    body_expr: Expr,
    body_ty: CoreTy,
) -> Expr {
    let parse_call = Expr::Call {
        generic_args: Vec::new(),
        builtin: None,
        target: CalleeTarget::Grammar {
            grammar: grammar.name.clone(),
            op: GrammarOp::ParseCst,
        },
        callee: format!("{}_parse_cst", grammar.name),
        args: vec![Expr::Str(src.to_owned(), CoreTy::Str)],
        result_ty: CoreTy::Option(Box::new(cst_ty.clone())),
    };
    let opt_body_ty = CoreTy::Option(Box::new(body_ty));
    let ast_field = Expr::Field {
        base: Box::new(Expr::Var(cst_var.clone(), cst_ty.clone())),
        field: "ast".to_owned(),
        result_ty: ast_ty.clone(),
    };
    let let_doc = Expr::Let {
        pat: Pat::Bind(doc_var.clone()),
        ty: None,
        value: Box::new(ast_field),
        body: Box::new(Expr::Some(Box::new(body_expr), opt_body_ty.clone())),
        result_ty: opt_body_ty.clone(),
    };
    Expr::Match {
        scrutinee: Box::new(parse_call),
        arms: vec![
            (Pat::Some(Box::new(Pat::Bind(cst_var.clone()))), let_doc),
            (Pat::None, Expr::None(opt_body_ty.clone())),
        ],
        result_ty: opt_body_ty,
        site: CovSite::UNASSIGNED,
    }
}

fn find_grammar_for_param<'a>(
    core: &'a CoreProgram,
    ty: &TypeExpr,
) -> Option<(&'a CoreGrammar, bool)> {
    match ty {
        TypeExpr::Named(name, args) if args.is_empty() => core
            .grammars
            .iter()
            .find(|g| g.ast_ty == *name)
            .map(|g| (g, false)),
        TypeExpr::Named(name, args) if name == "Cst" => {
            if let [TypeExpr::Named(inner, inner_args)] = args.as_slice()
                && inner_args.is_empty()
            {
                return core
                    .grammars
                    .iter()
                    .find(|g| g.ast_ty == *inner)
                    .map(|g| (g, true));
            }
            None
        }
        _ => None,
    }
}

fn parse_grammar_op_name<'a>(
    core: &'a CoreProgram,
    name: &str,
) -> Option<(&'a CoreGrammar, GrammarOp)> {
    for op in [
        GrammarOp::ParseArena,
        GrammarOp::ParseCst,
        GrammarOp::ParseStr,
        GrammarOp::ParseBytes,
        GrammarOp::UnparseCst,
        GrammarOp::UnparseBytes,
        GrammarOp::Unparse,
        GrammarOp::Highlight,
        GrammarOp::Parse,
        GrammarOp::Lex,
    ] {
        if let Some(prefix) = name.strip_suffix(op.suffix())
            && let Some(g) = resolve_grammar(core, prefix)
        {
            return Some((g, op));
        }
    }
    None
}

fn parse_inline_call_query(raw: &str) -> Option<(&str, Vec<JsonValue>)> {
    let open = raw.find('(')?;
    let rest = raw.strip_suffix(')')?;
    let callee = raw[..open].trim();
    if callee.is_empty() {
        return None;
    }
    let arg_src = rest[open + 1..].trim();
    if arg_src.is_empty() {
        return Some((callee, Vec::new()));
    }
    let wrapped = format!("[{arg_src}]");
    let parsed: Vec<JsonValue> = serde_json::from_str(&wrapped).ok()?;
    Some((callee, parsed))
}

fn named_core_ty(core: &CoreProgram, name: &str) -> CoreTy {
    if name == "Span" || name == "Cst" || core.structs.iter().any(|s| s.name == name) {
        CoreTy::Struct(name.to_owned(), Vec::new())
    } else if core.enums.iter().any(|e| e.name == name) {
        CoreTy::Enum(name.to_owned(), Vec::new())
    } else if core.machines.iter().any(|m| m.name == name) {
        CoreTy::MachineState(MachineRef::plain(name.to_owned()))
    } else {
        CoreTy::Unit
    }
}

fn type_expr_to_core_ty(core: &CoreProgram, ty: &TypeExpr) -> CoreTy {
    match ty {
        TypeExpr::Unit | TypeExpr::Pool(_) | TypeExpr::ConstNat(_) => CoreTy::Unit,
        TypeExpr::MachineStates(machine, _) => type_expr_to_core_ty(core, machine),
        TypeExpr::Bool => CoreTy::Bool,
        TypeExpr::Str => CoreTy::Str,
        TypeExpr::Bytes => CoreTy::Bytes,
        TypeExpr::U8 => CoreTy::Int(IntWidth::U8),
        TypeExpr::U16 => CoreTy::Int(IntWidth::U16),
        TypeExpr::U32 => CoreTy::Int(IntWidth::U32),
        TypeExpr::U64 => CoreTy::Int(IntWidth::U64),
        TypeExpr::I64 => CoreTy::Int(IntWidth::I64),
        TypeExpr::U256 => CoreTy::Int(IntWidth::U256),
        TypeExpr::Int => CoreTy::Int(IntWidth::Int),
        TypeExpr::F32 => CoreTy::Float(FloatWidth::F32),
        TypeExpr::F64 => CoreTy::Float(FloatWidth::F64),
        TypeExpr::Option(inner) => CoreTy::Option(Box::new(type_expr_to_core_ty(core, inner))),
        TypeExpr::Result(ok, err) => CoreTy::Result(
            Box::new(type_expr_to_core_ty(core, ok)),
            Box::new(type_expr_to_core_ty(core, err)),
        ),
        TypeExpr::List(inner) => CoreTy::List(Box::new(type_expr_to_core_ty(core, inner))),
        TypeExpr::Set(inner) => CoreTy::Set(Box::new(type_expr_to_core_ty(core, inner))),
        TypeExpr::Map(k, v) => CoreTy::Map(
            Box::new(type_expr_to_core_ty(core, k)),
            Box::new(type_expr_to_core_ty(core, v)),
        ),
        TypeExpr::Tuple(a, b, _) => CoreTy::Pair(
            Box::new(type_expr_to_core_ty(core, a)),
            Box::new(type_expr_to_core_ty(core, b)),
        ),
        TypeExpr::Trace(inner) => match inner.unrestricted() {
            TypeExpr::Named(m, _) => CoreTy::Trace(MachineRef::plain(m.clone())),
            _ => CoreTy::Unit,
        },
        TypeExpr::Named(name, args) => {
            let conv_args: Vec<CoreTy> = args
                .iter()
                .map(|a| type_expr_to_core_ty(core, a))
                .collect();
            if name == "Span" || name == "Cst" || core.structs.iter().any(|s| s.name == *name) {
                CoreTy::Struct(name.clone(), conv_args)
            } else if core.enums.iter().any(|e| e.name == *name) {
                CoreTy::Enum(name.clone(), conv_args)
            } else if core.machines.iter().any(|m| m.name == *name) {
                CoreTy::MachineState(MachineRef::plain(name.clone()))
            } else {
                CoreTy::Unit
            }
        }
    }
}

/// Converts a JSON value into a typed `kayo-lang` runtime [`Val`] guided by `ty` and `core`.
///
/// # Errors
///
/// Returns [`IdeProviderError::SpecError`] when `value` cannot be decoded as `ty`.
#[expect(clippy::too_many_lines, reason = "exhaustive TypeExpr JSON decoder")]
pub fn json_to_val_for_type(
    core: &CoreProgram,
    ty: &TypeExpr,
    value: &JsonValue,
) -> Result<Val, IdeProviderError> {
    let bad = |expected: &str| {
        IdeProviderError::SpecError(format!("expected {expected}, got `{value}`"))
    };
    match ty {
        TypeExpr::MachineStates(machine, _) => {
            let val = json_to_val_for_type(core, machine, value)?;
            crate::lang::core_eval::check_runtime_state_set(&val, ty, core)
                .map_err(IdeProviderError::SpecError)?;
            Ok(val)
        }
        TypeExpr::Unit => match value {
            JsonValue::Null => Ok(Val::Unit),
            _ => Err(bad("null (`Unit`)")),
        },
        TypeExpr::Bool => value
            .as_bool()
            .map(Val::Bool)
            .ok_or_else(|| bad("boolean")),
        TypeExpr::Str => value
            .as_str()
            .map(Val::str)
            .ok_or_else(|| bad("string")),
        TypeExpr::Bytes => match value {
            JsonValue::Array(items) => {
                let mut out = Vec::with_capacity(items.len());
                for item in items {
                    let b = item
                        .as_u64()
                        .and_then(|u| u8::try_from(u).ok())
                        .ok_or_else(|| bad("byte array"))?;
                    out.push(b);
                }
                Ok(Val::Bytes(Arc::new(out)))
            }
            JsonValue::String(s) => Ok(Val::Bytes(Arc::new(s.as_bytes().to_vec()))),
            _ => Err(bad("bytes")),
        },
        TypeExpr::Int => match value {
            JsonValue::Number(n) => {
                let z = n
                    .to_string()
                    .parse::<kayo_native_rt::KayoInt>()
                    .map_err(|()| bad("integer"))?;
                Ok(Val::Z(z))
            }
            JsonValue::String(s) => {
                let z = s
                    .parse::<kayo_native_rt::KayoInt>()
                    .map_err(|()| bad("integer string"))?;
                Ok(Val::Z(z))
            }
            _ => Err(bad("integer")),
        },
        TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 | TypeExpr::I64 => {
            let width = IntWidth::from_type(ty);
            let n = match value {
                JsonValue::Number(num) => num
                    .as_i64()
                    .map(i128::from)
                    .or_else(|| num.as_u64().map(i128::from))
                    .ok_or_else(|| bad("fixed-width integer"))?,
                JsonValue::String(s) => s
                    .parse::<i128>()
                    .map_err(|_| bad("fixed-width integer string"))?,
                _ => return Err(bad("fixed-width integer")),
            };
            Ok(Val::Int(width, mask_width(width, n)))
        }
        TypeExpr::U256 => match value {
            JsonValue::Number(num) => num
                .as_u64()
                .map(|u| Val::U256(KayoU256::from_u64(u)))
                .ok_or_else(|| bad("U256")),
            JsonValue::String(s) => KayoU256::from_str_radix(s, 10)
                .map(Val::U256)
                .ok_or_else(|| bad("U256 decimal string")),
            _ => Err(bad("U256")),
        },
        TypeExpr::F32 => {
            let f = value.as_f64().ok_or_else(|| bad("F32"))?;
            #[expect(
                clippy::cast_possible_truncation,
                reason = "JSON numbers are f64 and narrow to F32 at this boundary"
            )]
            let bits = (f as f32).to_bits();
            Ok(Val::F32(kayo_native_rt::KayoF32::from_bits(bits)))
        }
        TypeExpr::F64 => {
            let f = value.as_f64().ok_or_else(|| bad("F64"))?;
            Ok(Val::F64(kayo_native_rt::KayoF64::from_bits(f.to_bits())))
        }
        TypeExpr::Option(inner) => match unwrap_opt_value(value) {
            None => Ok(Val::None),
            Some(v) => Ok(Val::Some(Box::new(json_to_val_for_type(core, inner, v)?))),
        },
        TypeExpr::Result(ok_ty, err_ty) => {
            let obj = value.as_object().ok_or_else(|| bad("Result object"))?;
            if let Some(ok_v) = obj.get("Ok") {
                Ok(Val::Ok(Box::new(json_to_val_for_type(core, ok_ty, ok_v)?)))
            } else if let Some(err_v) = obj.get("Err") {
                Ok(Val::Err(Box::new(json_to_val_for_type(
                    core, err_ty, err_v,
                )?)))
            } else {
                Err(bad("Result `{Ok: ...}` or `{Err: ...}`"))
            }
        }
        TypeExpr::List(elem_ty) | TypeExpr::Trace(elem_ty) => {
            let arr = value.as_array().ok_or_else(|| bad("JSON array"))?;
            let mut elems = Vec::with_capacity(arr.len());
            for item in arr {
                elems.push(json_to_val_for_type(core, elem_ty, item)?);
            }
            Ok(Val::List(elems.into()))
        }
        TypeExpr::Set(elem_ty) => {
            let arr = value.as_array().ok_or_else(|| bad("JSON array for Set"))?;
            let mut set = BTreeSet::new();
            for item in arr {
                set.insert(json_to_val_for_type(core, elem_ty, item)?);
            }
            Ok(Val::set(set))
        }
        TypeExpr::Map(k_ty, v_ty) => {
            let mut map = BTreeMap::new();
            match value {
                JsonValue::Object(obj) if matches!(k_ty.as_ref(), TypeExpr::Str) => {
                    for (k, v) in obj {
                        map.insert(Val::str(k.clone()), json_to_val_for_type(core, v_ty, v)?);
                    }
                }
                JsonValue::Array(pairs) => {
                    for pair in pairs {
                        let items = pair.as_array().ok_or_else(|| bad("map [k, v] entry"))?;
                        if items.len() != 2 {
                            return Err(bad("map [k, v] pair"));
                        }
                        let k = json_to_val_for_type(core, k_ty, &items[0])?;
                        let v = json_to_val_for_type(core, v_ty, &items[1])?;
                        map.insert(k, v);
                    }
                }
                _ => return Err(bad("JSON object or [k, v] array for Map")),
            }
            Ok(Val::Map(Arc::new(map)))
        }
        TypeExpr::Tuple(_, _, _) => {
            let elem_tys = flatten_tuple_type(ty);
            let arr = value.as_array().ok_or_else(|| bad("JSON array for Tuple"))?;
            if arr.len() == elem_tys.len() {
                let mut vals = Vec::with_capacity(arr.len());
                for (et, item) in elem_tys.iter().zip(arr) {
                    vals.push(json_to_val_for_type(core, et, item)?);
                }
                return Ok(nest_tuple_vals(vals));
            }
            if arr.len() == 2
                && let TypeExpr::Tuple(a, b, _) = ty
            {
                let va = json_to_val_for_type(core, a, &arr[0])?;
                let vb = json_to_val_for_type(core, b, &arr[1])?;
                return Ok(Val::Tuple(Box::new(va), Box::new(vb)));
            }
            Err(bad("tuple array with matching arity"))
        }
        TypeExpr::Named(name, _) => {
            if let Some(sd) = core.structs.iter().find(|s| s.name == *name) {
                let obj = value.as_object().ok_or_else(|| bad("struct JSON object"))?;
                let mut fields = BTreeMap::new();
                for f in &sd.fields {
                    let fv = obj.get(&f.name).unwrap_or(&JsonValue::Null);
                    fields.insert(f.name.clone(), json_to_val_for_type(core, &f.ty, fv)?);
                }
                return Ok(Val::structure(sd.name.clone(), fields));
            }
            if name == "Span" {
                let obj = value.as_object().ok_or_else(|| bad("Span object"))?;
                let mut fields = BTreeMap::new();
                for field in ["start", "end", "line", "col"] {
                    let n = obj
                        .get(field)
                        .and_then(JsonValue::as_u64)
                        .unwrap_or(0);
                    fields.insert(field.to_owned(), Val::Int(IntWidth::U64, i128::from(n)));
                }
                return Ok(Val::structure("Span", fields));
            }
            if let Some(ed) = core.enums.iter().find(|e| e.name == *name) {
                return json_to_enum_val(core, ed, value);
            }
            Err(IdeProviderError::Unsupported(format!(
                "cannot decode JSON into unsupported type `{name}`"
            )))
        }
        TypeExpr::Pool(_) | TypeExpr::ConstNat(_) => Err(IdeProviderError::Unsupported(
            "cannot decode JSON into Pool or ConstNat parameter".to_owned(),
        )),
    }
}

fn json_to_enum_val(
    core: &CoreProgram,
    ed: &kayo_lang_core::lang::core_ir::EnumDecl,
    value: &JsonValue,
) -> Result<Val, IdeProviderError> {
    let prefix = format!("{}::", ed.name);
    if let Some(s) = value.as_str() {
        let vname = s.strip_prefix(&prefix).unwrap_or(s);
        let variant = ed
            .variants
            .iter()
            .find(|v| v.name == vname)
            .ok_or_else(|| {
                IdeProviderError::SpecError(format!("unknown variant `{vname}` of `{}`", ed.name))
            })?;
        if matches!(variant.kind, VariantKind::Unit) {
            return Ok(Val::ctor(ed.name.clone(), variant.name.clone(), Vec::new()));
        }
        return Err(IdeProviderError::SpecError(format!(
            "variant `{}::{}` requires payload",
            ed.name, variant.name
        )));
    }
    let obj = value.as_object().ok_or_else(|| {
        IdeProviderError::SpecError(format!("expected `{}` enum object, got `{value}`", ed.name))
    })?;
    let vname = obj
        .get("variant")
        .and_then(JsonValue::as_str)
        .ok_or_else(|| {
            IdeProviderError::SpecError(format!("missing `variant` field for enum `{}`", ed.name))
        })?;
    let variant = ed
        .variants
        .iter()
        .find(|v| v.name == vname)
        .ok_or_else(|| {
            IdeProviderError::SpecError(format!("unknown variant `{vname}` of `{}`", ed.name))
        })?;
    match &variant.kind {
        VariantKind::Unit => Ok(Val::ctor(ed.name.clone(), variant.name.clone(), Vec::new())),
        VariantKind::Tuple(tys) => {
            let raw_args = obj
                .get("args")
                .and_then(JsonValue::as_array)
                .ok_or_else(|| {
                    IdeProviderError::SpecError(format!(
                        "missing `args` array for `{}::{}`",
                        ed.name, variant.name
                    ))
                })?;
            if raw_args.len() != tys.len() {
                return Err(IdeProviderError::SpecError(format!(
                    "arity mismatch for `{}::{}`",
                    ed.name, variant.name
                )));
            }
            let mut args = Vec::with_capacity(tys.len());
            for (t, a) in tys.iter().zip(raw_args) {
                args.push(json_to_val_for_type(core, t, a)?);
            }
            Ok(Val::ctor(ed.name.clone(), variant.name.clone(), args))
        }
        VariantKind::Struct(fdefs) => {
            let raw_fields = obj
                .get("fields")
                .and_then(JsonValue::as_object)
                .unwrap_or(obj);
            let mut fields = BTreeMap::new();
            for fd in fdefs {
                let fv = raw_fields.get(&fd.name).unwrap_or(&JsonValue::Null);
                fields.insert(fd.name.clone(), json_to_val_for_type(core, &fd.ty, fv)?);
            }
            Ok(Val::ctor_struct(ed.name.clone(), variant.name.clone(), fields))
        }
    }
}

fn flatten_tuple_type(ty: &TypeExpr) -> Vec<&TypeExpr> {
    let mut out = Vec::new();
    let mut cur = ty;
    loop {
        match cur {
            TypeExpr::Tuple(a, b, true) => {
                out.push(a.as_ref());
                cur = b.as_ref();
            }
            TypeExpr::Tuple(a, b, false) => {
                out.push(a.as_ref());
                out.push(b.as_ref());
                break;
            }
            other => {
                out.push(other);
                break;
            }
        }
    }
    out
}

fn nest_tuple_vals(mut vals: Vec<Val>) -> Val {
    let Some(mut acc) = vals.pop() else {
        return Val::Unit;
    };
    while let Some(prev) = vals.pop() {
        acc = Val::Tuple(Box::new(prev), Box::new(acc));
    }
    acc
}

fn val_to_core_expr(core: &CoreProgram, val: &Val, ty: &CoreTy) -> Result<Expr, IdeProviderError> {
    match val {
        Val::Unit => Ok(Expr::Unit(CoreTy::Unit)),
        Val::Bool(b) => Ok(Expr::Bool(*b, CoreTy::Bool)),
        Val::Str(s) => Ok(Expr::Str(String::clone(s), CoreTy::Str)),
        Val::Int(w, n) => Ok(Expr::Int(*n, CoreTy::Int(*w))),
        Val::Z(n) => {
            if let Ok(small) = n.to_string().parse::<i128>() {
                Ok(Expr::Int(small, CoreTy::Int(IntWidth::Int)))
            } else {
                Ok(Expr::BigInt(n.to_string(), CoreTy::Int(IntWidth::Int)))
            }
        }
        Val::U256(u) => Ok(Expr::BigInt(
            u.to_dec_string(),
            CoreTy::Int(IntWidth::U256),
        )),
        Val::F32(f) => Ok(Expr::Float(
            FloatWidth::F32,
            u64::from(f.to_bits()),
            CoreTy::Float(FloatWidth::F32),
        )),
        Val::F64(f) => Ok(Expr::Float(
            FloatWidth::F64,
            f.to_bits(),
            CoreTy::Float(FloatWidth::F64),
        )),
        Val::None => Ok(Expr::None(ty.clone())),
        Val::Some(inner) => {
            let inner_ty = match ty {
                CoreTy::Option(t) => t.as_ref(),
                _ => &CoreTy::Unit,
            };
            Ok(Expr::Some(
                Box::new(val_to_core_expr(core, inner, inner_ty)?),
                ty.clone(),
            ))
        }
        Val::Tuple(a, b) => {
            let (ta, tb) = match ty {
                CoreTy::Pair(pa, pb) => (pa.as_ref(), pb.as_ref()),
                _ => (&CoreTy::Unit, &CoreTy::Unit),
            };
            Ok(Expr::Tuple(
                Box::new(val_to_core_expr(core, a, ta)?),
                Box::new(val_to_core_expr(core, b, tb)?),
                ty.clone(),
            ))
        }
        Val::List(xs) => {
            let elem_ty = match ty {
                CoreTy::List(t) => t.as_ref(),
                _ => &CoreTy::Unit,
            };
            let mut items = Vec::with_capacity(xs.len());
            for x in xs {
                items.push(val_to_core_expr(core, x, elem_ty)?);
            }
            Ok(Expr::List(items, ty.clone()))
        }
        Val::Struct(sv) => {
            let StructVal { name, fields } = &**sv;
            let mut out = Vec::with_capacity(fields.len());
            let decl = core.structs.iter().find(|s| s.name == *name);
            for (k, v) in fields {
                let fty = decl
                    .and_then(|d| d.fields.iter().find(|fd| fd.name == *k))
                    .map_or(CoreTy::Unit, |fd| type_expr_to_core_ty(core, &fd.ty));
                out.push((k.clone(), val_to_core_expr(core, v, &fty)?));
            }
            Ok(Expr::StructLit {
                name: name.clone(),
                base: None,
                fields: out,
                result_ty: ty.clone(),
            })
        }
        _ => Err(IdeProviderError::Unsupported(
            "cannot lift complex argument value into synthetic CST query".to_owned(),
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use kayo_lang_core::lang::elaborate_spec;
    use kayo_lang_core::lang::ide::GenericDslEngine;
    use serde_json::json;

    #[cfg(not(target_arch = "wasm32"))]
    fn fixture_provider(name: &str) -> (crate::lang::project::LoadedProject, CoreEvalIdeProvider) {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/ide")
            .join(name);
        let project = crate::lang::project::load_project(&dir).expect("load IDE fixture");
        let provider = CoreEvalIdeProvider::new(
            Arc::new(project.core.clone()),
            project.manifest.ide.clone(),
            project.manifest.name.clone(),
        );
        (project, provider)
    }

    #[test]
    fn val_to_json_and_structural_projection_ignore_nominal_names() {
        let docs = BTreeMap::from([(
            "file:///demo.toy".to_owned(),
            "let x = 1;\nlet x = 2;\neval y;\n".to_owned(),
        )]);

        let span1 = Val::structure(
            "Span",
            BTreeMap::from([
                ("start".to_owned(), Val::Int(IntWidth::U64, 0)),
                ("end".to_owned(), Val::Int(IntWidth::U64, 10)),
                ("line".to_owned(), Val::Int(IntWidth::U64, 1)),
                ("col".to_owned(), Val::Int(IntWidth::U64, 1)),
            ]),
        );
        let span2 = Val::structure(
            "Span",
            BTreeMap::from([
                ("start".to_owned(), Val::Int(IntWidth::U64, 11)),
                ("end".to_owned(), Val::Int(IntWidth::U64, 21)),
                ("line".to_owned(), Val::Int(IntWidth::U64, 2)),
                ("col".to_owned(), Val::Int(IntWidth::U64, 1)),
            ]),
        );
        let diag_val = Val::List(
            vec![Val::structure(
                "TotallyCustomDiag",
                BTreeMap::from([
                    ("span".to_owned(), span2),
                    ("message".to_owned(), Val::str("dup x")),
                    ("severity".to_owned(), Val::str("warning")),
                    ("code".to_owned(), Val::Some(Box::new(Val::str("D001")))),
                    ("hint".to_owned(), Val::None),
                    (
                        "related".to_owned(),
                        Val::List(
                            vec![Val::structure(
                                "CustomRel",
                                BTreeMap::from([
                                    ("span".to_owned(), span1),
                                    ("message".to_owned(), Val::str("first here")),
                                ]),
                            )]
                            .into(),
                        ),
                    ),
                ]),
            )]
            .into(),
        );

        let diags = project_diagnostics_val(&diag_val, &docs, Some("file:///demo.toy"));
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].severity, IdeSeverity::Warning);
        assert_eq!(diags[0].code.as_deref(), Some("D001"));
        assert_eq!(diags[0].hint, None);
        assert_eq!(diags[0].range.start_line, 2);
        assert_eq!(diags[0].range.start_col, 1);
        assert_eq!(diags[0].range.end_line, 2);
        assert_eq!(diags[0].range.end_col, 11);
        assert_eq!(diags[0].related.len(), 1);
        assert_eq!(diags[0].related[0].range.start_line, 1);
        assert_eq!(diags[0].related[0].message, "first here");

        // Also test `[start, end]` array spans and top-level `start`/`end` fields in JSON.
        let json_diags = json!([
            {
                "span": [22, 29],
                "message": "undefined y"
            },
            {
                "start": 0,
                "end": 10,
                "message": "info note",
                "severity": "info"
            }
        ]);
        let projected = project_diagnostics_json(&json_diags, &docs, Some("file:///demo.toy"));
        assert_eq!(projected.len(), 2);
        assert_eq!(projected[0].severity, IdeSeverity::Error);
        assert_eq!(projected[0].range.start_line, 3);
        assert_eq!(projected[1].severity, IdeSeverity::Information);
        assert_eq!(projected[1].range.start_line, 1);

        // Indexed doc lookup table works with `(u32, String, String)` slices as well.
        let indexed = DocLineTable::from_indexed_docs(&[(
            7,
            "file:///demo.toy".to_owned(),
            docs["file:///demo.toy"].clone(),
        )]);
        let syms = indexed.project_symbols(
            &json!([{ "name": "x", "kind": "var", "span": [0, 10], "selection_span": [4, 5] }]),
            Some("file:///demo.toy"),
        );
        assert_eq!(syms.len(), 1);
        assert_eq!(syms[0].selection_range.start_col, 5);
        assert_eq!(syms[0].selection_range.end_col, 6);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn toy_lang_fixture_provider_emits_span_of_diagnostics_symbols_refs_hover_and_query() {
        let (project, provider) = fixture_provider("toy_lang");
        let caps = provider.capabilities();
        assert_eq!(caps.spec_name, "toy-lang");
        assert!(!caps.world1_digest.is_empty());
        assert!(caps.has_grammar);
        assert_eq!(caps.grammar_name.as_deref(), Some("ToyLang"));
        assert_eq!(caps.extensions, vec!["toy"]);
        assert!(caps.has_diag && caps.has_symbols && caps.has_refs && caps.has_hover);
        assert!(ide_hooks_use_span_of(
            &project.core,
            project.manifest.ide.as_ref().expect("toy_lang [ide]")
        ));

        let uri = "file:///sample.toy";
        let src = "let x = 1;\nlet x = 2;\neval x + y;\n";
        let docs = BTreeMap::from([(uri.to_owned(), src.to_owned())]);
        let cancel = CancelToken::new();

        let out = provider
            .analyze(&docs, Some(uri), &cancel)
            .expect("toy_lang analyze");
        assert_eq!(out.diagnostics.len(), 2, "{:?}", out.diagnostics);

        let dup = out
            .diagnostics
            .iter()
            .find(|d| d.code.as_deref() == Some("toy-dup-let"))
            .expect("duplicate binding diagnostic");
        assert_eq!(dup.severity, IdeSeverity::Warning);
        assert_eq!(dup.range.start_line, 2);
        assert_eq!(dup.range.start_col, 1);
        assert_eq!(dup.related.len(), 1);
        assert_eq!(dup.related[0].range.start_line, 1);
        assert_eq!(dup.related[0].message, "first bound here");

        let undef = out
            .diagnostics
            .iter()
            .find(|d| d.code.as_deref() == Some("toy-undef-var"))
            .expect("undefined var diagnostic");
        assert_eq!(undef.severity, IdeSeverity::Error);
        assert_eq!(undef.range.start_line, 3);
        assert_eq!(undef.range.start_col, 10);
        assert!(undef.hint.as_deref().is_some_and(|h| h.contains("`y`")));

        assert_eq!(out.symbols.len(), 2);
        assert_eq!(out.symbols[0].name, "x");
        assert_eq!(out.symbols[0].kind, "variable");
        assert_eq!(out.symbols[0].range.start_line, 1);
        assert_eq!(out.symbols[1].range.start_line, 2);

        assert_eq!(out.refs.len(), 1);
        assert_eq!(out.refs[0].name.as_deref(), Some("x"));
        assert_eq!(out.refs[0].use_range.start_line, 3);
        assert_eq!(out.refs[0].def_range.start_line, 2);

        let hover_line1 = provider
            .hover(&docs, uri, 1, 5, &cancel)
            .expect("toy_lang hover")
            .expect("hover payload");
        assert!(hover_line1.markdown.contains("let x"), "{}", hover_line1.markdown);
        assert_eq!(hover_line1.range.start_line, 1);

        let hover_line3 = provider
            .hover(&docs, uri, 3, 2, &cancel)
            .expect("toy_lang hover line 3")
            .expect("hover payload line 3");
        assert!(hover_line3.markdown.contains("eval"), "{}", hover_line3.markdown);
        assert_eq!(hover_line3.range.start_line, 3);

        // eval_query supports both `check(doc)` and `ide_diag(doc)` by parsing string AST args.
        let check_res = provider
            .eval_query("check", &[json!(src)], &cancel)
            .expect("eval_query check");
        assert_eq!(
            check_res,
            json!(["duplicate binding: x", "undefined variable: y"])
        );

        let diag_q = provider
            .eval_query("ide_diag", &[json!(src)], &cancel)
            .expect("eval_query ide_diag");
        assert_eq!(diag_q.as_array().map(Vec::len), Some(2));

        // End-to-end check inside GenericDslEngine.
        let grammar = project.core.grammars[0].clone();
        let mut engine = GenericDslEngine::with_providers(
            Some(grammar),
            Some(Arc::new(provider)),
            None,
        );
        let merged_diags = engine.update_document(uri, src.to_owned());
        assert_eq!(merged_diags.len(), 2);
        let def = engine.goto_definition(uri, 3, 6).expect("goto_definition for x");
        assert_eq!(def.range.start_line, 2);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn toy_ir_fixture_provider_projects_local_structs_without_kayo_ide_import() {
        let (project, provider) = fixture_provider("toy_ir");
        let caps = provider.capabilities();
        assert_eq!(caps.spec_name, "toy-ir");
        assert!(caps.has_grammar);
        assert_eq!(caps.grammar_name.as_deref(), Some("ToyIr"));
        assert!(ide_hooks_use_span_of(
            &project.core,
            project.manifest.ide.as_ref().expect("toy_ir [ide]")
        ));

        let uri = "file:///entry.tir";
        let src = "block entry {\n  %a = const 1;\n  %b = add %a, %missing;\n  ret %b;\n}\n";
        let docs = BTreeMap::from([(uri.to_owned(), src.to_owned())]);
        let cancel = CancelToken::new();

        let out = provider
            .analyze(&docs, Some(uri), &cancel)
            .expect("toy_ir analyze");
        assert_eq!(out.diagnostics.len(), 1);
        assert!(out.diagnostics[0].message.contains("%missing"));
        assert_eq!(out.diagnostics[0].range.start_line, 3);
        assert_eq!(out.diagnostics[0].severity, IdeSeverity::Error);

        assert_eq!(out.symbols.len(), 3);
        assert_eq!(out.symbols[0].name, "entry");
        assert_eq!(out.symbols[0].kind, "block");
        assert_eq!(out.symbols[0].range.start_line, 1);
        assert_eq!(out.symbols[1].name, "%a");
        assert_eq!(out.symbols[1].range.start_line, 2);
        assert_eq!(out.symbols[2].name, "%b");
        assert_eq!(out.symbols[2].range.start_line, 3);

        assert_eq!(out.refs.len(), 2);
        assert_eq!(out.refs[0].name.as_deref(), Some("%a"));
        assert_eq!(out.refs[0].use_range.start_line, 3);
        assert_eq!(out.refs[0].def_range.start_line, 2);
        assert_eq!(out.refs[1].name.as_deref(), Some("%b"));
        assert_eq!(out.refs[1].use_range.start_line, 4);
        assert_eq!(out.refs[1].def_range.start_line, 3);

        let hov = provider
            .hover(&docs, uri, 2, 3, &cancel)
            .expect("toy_ir hover")
            .expect("hover on %a");
        assert!(hov.markdown.contains("%a = const"), "{}", hov.markdown);
        assert_eq!(hov.range.start_line, 2);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn toy_isa_fixture_provider_runs_grammarless_multi_doc_hooks() {
        let (project, provider) = fixture_provider("toy_isa");
        let caps = provider.capabilities();
        assert_eq!(caps.spec_name, "toy-isa");
        assert!(!caps.has_grammar);
        assert!(caps.has_diag && caps.has_symbols && !caps.has_refs && !caps.has_hover);
        assert_eq!(caps.law_count, 2);
        assert_eq!(caps.machine_count, 1);
        // `toy_isa` calls `span_of` directly in `isa_diag` and `isa_symbols`.
        assert!(ide_hooks_use_span_of(
            &project.core,
            project.manifest.ide.as_ref().expect("toy_isa [ide]")
        ));

        let docs = BTreeMap::from([
            ("file:///ok.isa".to_owned(), "ISA:0102".to_owned()),
            ("file:///bad.isa".to_owned(), "NOP".to_owned()),
            ("file:///empty.isa".to_owned(), String::new()),
        ]);
        let cancel = CancelToken::new();

        // Focused per-document queries filter by item `uri`.
        let ok_out = provider
            .analyze(&docs, Some("file:///ok.isa"), &cancel)
            .expect("ok.isa analyze");
        assert!(ok_out.diagnostics.is_empty(), "{:?}", ok_out.diagnostics);
        assert_eq!(ok_out.symbols.len(), 1);
        assert_eq!(ok_out.symbols[0].name, "file:///ok.isa");

        let bad_out = provider
            .analyze(&docs, Some("file:///bad.isa"), &cancel)
            .expect("bad.isa analyze");
        assert_eq!(bad_out.diagnostics.len(), 1);
        assert_eq!(bad_out.diagnostics[0].severity, IdeSeverity::Error);
        assert!(bad_out.diagnostics[0].message.contains("ISA:"));

        let empty_out = provider
            .analyze(&docs, Some("file:///empty.isa"), &cancel)
            .expect("empty.isa analyze");
        assert_eq!(empty_out.diagnostics.len(), 1);
        assert_eq!(empty_out.diagnostics[0].severity, IdeSeverity::Warning);

        // Workspace-wide (focus_uri = None) returns diagnostics and symbols across all docs.
        let all_out = provider
            .analyze(&docs, None, &cancel)
            .expect("workspace analyze");
        assert_eq!(all_out.diagnostics.len(), 2);
        assert_eq!(all_out.symbols.len(), 3);

        // No hover hook configured returns Ok(None).
        assert_eq!(
            provider
                .hover(&docs, "file:///ok.isa", 1, 1, &cancel)
                .expect("hover"),
            None
        );

        // eval_query directly calls `isa_diag` with JSON `List<(Str, Str)>`.
        let q = provider
            .eval_query(
                "isa_diag",
                &[json!([["file:///bad.isa", "NOP"], ["file:///ok.isa", "ISA:FF"]])],
                &cancel,
            )
            .expect("eval_query isa_diag");
        assert_eq!(q.as_array().map(Vec::len), Some(1));
    }

    #[test]
    fn ide_hooks_use_span_of_tracks_transitive_reachability_precisely() {
        let src = r#"
pub struct ByteSpan {
    start: U64,
    end: U64,
}

pub struct MiniDiag {
    span: ByteSpan,
    message: Str,
}

pub struct SpanDiag {
    span: Span,
    message: Str,
}

pub struct MiniHover {
    markdown: Str,
    span: ByteSpan,
}

fn zero_span() -> ByteSpan {
    new ByteSpan { start: 0, end: 0 }
}

fn unreferenced_span_user(s: Str) -> Span {
    span_of(s)
}

fn transitive_span_user(s: Str) -> Span {
    unreferenced_span_user(s)
}

pub fn pure_diag(files: List<(Str, Str)>) -> List<MiniDiag> {
    List::fold(files, [], |acc, entry| {
        let (_uri, content) = entry;
        if Str::len(content) == 0 {
            List::push(acc, new MiniDiag { span: zero_span(), message: "empty" })
        } else {
            acc
        }
    })
}

pub fn span_diag(files: List<(Str, Str)>) -> List<SpanDiag> {
    List::fold(files, [], |acc, entry| {
        let (_uri, content) = entry;
        List::push(acc, new SpanDiag { span: transitive_span_user(content), message: "hit" })
    })
}

pub fn offset_hover_int(files: List<(Str, Str)>, uri: Str, offset: Int) -> Option<MiniHover> {
    let _ = files;
    let _ = uri;
    Option::Some(new MiniHover {
        markdown: "offset=" ++ Int::to_str(offset),
        span: zero_span(),
    })
}

pub fn offset_hover_u64(files: List<(Str, Str)>, uri: Str, offset: U64) -> Option<MiniHover> {
    let _ = files;
    let _ = uri;
    Option::Some(new MiniHover {
        markdown: "u64=" ++ U64::to_str(offset),
        span: zero_span(),
    })
}
"#;
        let core = Arc::new(elaborate_spec(src).expect("elaborate span_of reachability spec"));

        let pure_ide = IdeManifestSpec {
            diag: Some("pure_diag".to_owned()),
            hover: Some("offset_hover_int".to_owned()),
            ..IdeManifestSpec::default()
        };
        assert!(
            !ide_hooks_use_span_of(&core, &pure_ide),
            "unreferenced span_of helper must not poison pure [ide] hooks"
        );

        let transitive_ide = IdeManifestSpec {
            diag: Some("span_diag".to_owned()),
            ..IdeManifestSpec::default()
        };
        assert!(
            ide_hooks_use_span_of(&core, &transitive_ide),
            "transitive span_of call must be detected"
        );

        // Verify `hover(files, uri, offset)` with both `Int` and `U64` parameter types.
        let docs = BTreeMap::from([("file:///a.txt".to_owned(), "abc\ndef\n".to_owned())]);
        let cancel = CancelToken::new();

        let int_provider =
            CoreEvalIdeProvider::new(Arc::clone(&core), Some(pure_ide), "pure-int".to_owned());
        let h_int = int_provider
            .hover(&docs, "file:///a.txt", 2, 2, &cancel)
            .expect("hover Int")
            .expect("Some hover Int");
        assert_eq!(h_int.markdown, "offset=5");

        let u64_ide = IdeManifestSpec {
            hover: Some("offset_hover_u64".to_owned()),
            ..IdeManifestSpec::default()
        };
        let u64_provider = CoreEvalIdeProvider::new(core, Some(u64_ide), "pure-u64".to_owned());
        let h_u64 = u64_provider
            .hover(&docs, "file:///a.txt", 2, 2, &cancel)
            .expect("hover U64")
            .expect("Some hover U64");
        assert_eq!(h_u64.markdown, "u64=5");
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn resolves_module_qualified_ide_hook_names() {
        let tmp = std::env::temp_dir().join(format!(
            "kayo-ide-provider-modqual-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).expect("create temp dir");
        std::fs::write(
            tmp.join("checker.kayo"),
            r#"
pub struct ModSpan {
    start: U64,
    end: U64,
}

pub struct ModDiag {
    span: ModSpan,
    message: Str,
}

pub fn diag(files: List<(Str, Str)>) -> List<ModDiag> {
    List::fold(files, [], |acc, entry| {
        let (_uri, content) = entry;
        if Str::len(content) == 0 {
            List::push(acc, new ModDiag {
                span: new ModSpan { start: 0, end: 0 },
                message: "empty from checker module",
            })
        } else {
            acc
        }
    })
}
"#,
        )
        .expect("write checker.kayo");
        std::fs::write(
            tmp.join("main.kayo"),
            "import checker::{ModDiag, ModSpan, diag};\n\npub fn diag_main() -> U8 { 1 }\n",
        )
        .expect("write main.kayo");

        let (_, core) = kayo_lang_core::lang::load_and_elaborate_with_overrides(
            &tmp.join("main.kayo"),
            &BTreeMap::new(),
        )
        .expect("elaborate multi-module spec");
        let _ = std::fs::remove_dir_all(&tmp);

        let ide = IdeManifestSpec {
            diag: Some("checker::diag".to_owned()),
            ..IdeManifestSpec::default()
        };
        assert!(!ide_hooks_use_span_of(&core, &ide));
        let provider =
            CoreEvalIdeProvider::new(Arc::new(core), Some(ide), "modqual-spec".to_owned());
        assert!(provider.capabilities().has_diag);

        let docs = BTreeMap::from([("file:///empty.x".to_owned(), String::new())]);
        let out = provider
            .analyze(&docs, Some("file:///empty.x"), &CancelToken::new())
            .expect("analyze via checker::diag");
        assert_eq!(out.diagnostics.len(), 1);
        assert_eq!(out.diagnostics[0].message, "empty from checker module");
    }

    #[test]
    fn cancel_token_preempts_provider_and_maps_refusal_to_cancelled() {
        let src = r"
pub struct SpinDiag {
    span: Span,
    message: Str,
}

partial fn spin(n: Int) -> Int {
    spin(n + 1)
}

pub query slow_diag(files: List<(Str, Str)>) -> List<SpinDiag> {
    let _ = files;
    let _ = spin(0);
    []
}

pub query slow_query() -> Int {
    spin(0)
}
";
        let core = Arc::new(elaborate_spec(src).expect("elaborate cancel spec"));
        let ide = IdeManifestSpec {
            diag: Some("slow_diag".to_owned()),
            ..IdeManifestSpec::default()
        };
        let provider = CoreEvalIdeProvider::new(core, Some(ide), "cancel-spec".to_owned());
        let docs = BTreeMap::from([("file:///a".to_owned(), "x".to_owned())]);

        // Pre-cancelled token aborts immediately.
        let cancelled = CancelToken::new();
        cancelled.cancel();
        assert_eq!(
            provider.analyze(&docs, None, &cancelled),
            Err(IdeProviderError::Cancelled)
        );
        assert_eq!(
            provider.eval_query("slow_query", &[], &cancelled),
            Err(IdeProviderError::Cancelled)
        );

        // Mid-execution cancellation via background thread maps `CANCELLED_REFUSAL` cleanly.
        #[cfg(not(target_arch = "wasm32"))]
        {
            let provider = provider.with_limits(NormativeLimits {
                call_fuel: u64::MAX,
                ..NormativeLimits::DEFAULT
            });
            let token = CancelToken::new();
            let handle = token.clone();
            let bg_thread = std::thread::spawn(move || {
                std::thread::sleep(std::time::Duration::from_millis(5));
                handle.cancel();
            });
            let res = provider.analyze(&docs, None, &token);
            bg_thread.join().expect("canceller thread");
            assert_eq!(res, Err(IdeProviderError::Cancelled));
        }
    }

    #[test]
    fn eval_query_handles_inline_call_and_unknown_query_errors() {
        let src = r"
pub fn add(a: Int, b: Int) -> Int {
    a + b
}
";
        let core = Arc::new(elaborate_spec(src).expect("elaborate math spec"));
        let provider = CoreEvalIdeProvider::new(core, None, "math".to_owned());
        let cancel = CancelToken::new();

        assert_eq!(
            provider.eval_query("add", &[json!(19), json!(23)], &cancel),
            Ok(json!(42))
        );
        assert_eq!(
            provider.eval_query("add(19, 23)", &[], &cancel),
            Ok(json!(42))
        );
        assert!(matches!(
            provider.eval_query("nonexistent", &[], &cancel),
            Err(IdeProviderError::Unsupported(_))
        ));
    }

    #[test]
    fn hover_oob_returns_none_malformed_hook_returns_spec_error_and_user_span_wins() {
        let src = r#"
pub struct Span {
    tag: Str,
}

pub fn echo_span(s: Span) -> Str {
    s.tag
}

pub fn bad_diag(files: List<(Str, Str)>) -> Int {
    let _ = files;
    42
}

pub struct TinyHover {
    markdown: Str,
    span: Span,
}

pub fn tiny_hover(files: List<(Str, Str)>, uri: Str, offset: Int) -> Option<TinyHover> {
    let _ = files;
    let _ = uri;
    Option::Some(new TinyHover {
        markdown: "off=" ++ Int::to_str(offset),
        span: new Span { tag: "t" },
    })
}
"#;
        let core = Arc::new(elaborate_spec(src).expect("elaborate provider edge-case spec"));
        let cancel = CancelToken::new();

        // 1. User-defined `struct Span` takes precedence over built-in `Span` in `json_to_val_for_type`.
        let user_span_val = json_to_val_for_type(
            &core,
            &TypeExpr::Named("Span".to_owned(), Vec::new()),
            &json!({ "tag": "custom-span" }),
        )
        .expect("decode user Span struct");
        assert_eq!(
            val_to_json(&user_span_val),
            json!({ "tag": "custom-span" })
        );

        let ide = IdeManifestSpec {
            diag: Some("bad_diag".to_owned()),
            hover: Some("tiny_hover".to_owned()),
            ..IdeManifestSpec::default()
        };
        let provider = CoreEvalIdeProvider::new(core, Some(ide), "edge-spec".to_owned());
        let docs = BTreeMap::from([("file:///a.txt".to_owned(), "abc\n".to_owned())]);

        // 2. Malformed non-array/non-null diagnostics hook returns `IdeProviderError::SpecError`.
        assert!(
            matches!(
                provider.analyze(&docs, Some("file:///a.txt"), &cancel),
                Err(IdeProviderError::SpecError(_))
            ),
            "non-array diag hook must fail with SpecError"
        );

        // 3. Out-of-bounds hover positions return `Ok(None)` instead of clamping to offset 0.
        assert_eq!(
            provider
                .hover(&docs, "file:///a.txt", 99, 1, &cancel)
                .expect("oob line hover"),
            None
        );
        assert_eq!(
            provider
                .hover(&docs, "file:///a.txt", 0, 1, &cancel)
                .expect("zero line hover"),
            None
        );
        assert_eq!(
            provider
                .hover(&docs, "file:///a.txt", 1, 0, &cancel)
                .expect("zero col hover"),
            None
        );
        let valid_hov = provider
            .hover(&docs, "file:///a.txt", 1, 2, &cancel)
            .expect("valid hover")
            .expect("Some hover");
        assert_eq!(valid_hov.markdown, "off=1");
    }

    #[test]
    fn doc_line_table_does_not_fall_back_to_focused_doc_for_unopened_uri() {
        let docs = BTreeMap::from([
            (
                "file:///focused.dsl".to_owned(),
                "line1\nline2\nline3\n".to_owned(),
            ),
            (
                "file:///second.dsl".to_owned(),
                "alpha\nbeta_target\n".to_owned(),
            ),
        ]);
        let table = DocLineTable::from_docs(&docs);

        // Explicit URI present in `docs` resolves against that document's text.
        let second_range = table.resolve_bytes(
            6,
            17,
            Some("file:///second.dsl"),
            Some("file:///focused.dsl"),
            None,
        );
        assert_eq!(second_range.start_line, 2);
        assert_eq!(second_range.start_col, 1);
        assert_eq!(second_range.end_line, 2);
        assert_eq!(second_range.end_col, 12);

        // Explicit unopened URI NEVER indexes the focused document's text!
        let unopened_no_lc = table.resolve_bytes(
            6,
            11,
            Some("file:///unopened.dsl"),
            Some("file:///focused.dsl"),
            None,
        );
        assert_eq!(
            unopened_no_lc,
            IdeRange {
                start_line: 1,
                start_col: 1,
                end_line: 1,
                end_col: 1,
            }
        );

        // Unopened URI with explicit `(line, col)` metadata uses that fallback instead of focused text.
        let unopened_with_lc = table.resolve_bytes(
            6,
            11,
            Some("file:///unopened.dsl"),
            Some("file:///focused.dsl"),
            Some((4, 7)),
        );
        assert_eq!(
            unopened_with_lc,
            IdeRange {
                start_line: 4,
                start_col: 7,
                end_line: 4,
                end_col: 7,
            }
        );

        // `None` URI falls back cleanly to `focus_uri`.
        let implicit_focused =
            table.resolve_bytes(6, 11, None, Some("file:///focused.dsl"), None);
        assert_eq!(implicit_focused.start_line, 2);
        assert_eq!(implicit_focused.start_col, 1);
    }

    #[test]
    fn ide_hook_span_of_map_and_machine_rule_call_node_detection() {
        let src = r#"
pub struct ByteSpan {
    start: U64,
    end: U64,
}

pub struct MiniDiag {
    span: ByteSpan,
    message: Str,
}

pub machine SpanWorker {
    tapes { src: Str, count: U64 }
    rule auto_span {
        count: c => c + span_of(src).start
    } where {
        requires c == 0;
    }
    rule step_span(s: Str) {
        count: c => c + span_of(s).end
    }
    rule step_pure(s: Str) {
        count: c => c + Str::len(s)
    }
}

pub query diag_via_run(s: Str) -> List<MiniDiag> {
    let _t = SpanWorker::run({ src: s, count: 0 });
    []
}

pub query sym_via_method_span(s: Str) -> List<MiniDiag> {
    let _t = SpanWorker::init({ src: s, count: 0 }).step_span(s);
    []
}

pub query refs_via_method_pure(s: Str) -> List<MiniDiag> {
    let _t = SpanWorker::init({ src: s, count: 0 }).step_pure(s);
    []
}

pub fn pure_hover(s: Str, off: U64) -> Option<Str> {
    let _ = (s, off);
    Option::None
}
"#;
        let core = elaborate_spec(src).expect("elaborate machine rule span_of spec");
        let ide = IdeManifestSpec {
            diag: Some("diag_via_run".to_owned()),
            symbols: Some("sym_via_method_span".to_owned()),
            refs: Some("refs_via_method_pure".to_owned()),
            hover: Some("pure_hover".to_owned()),
            ..IdeManifestSpec::default()
        };

        let map = ide_hook_span_of_map(&core, &ide);
        assert_eq!(
            map,
            IdeHookSpanOf {
                diag: true,
                symbols: true,
                refs: false,
                hover: false,
            }
        );
        assert_eq!(
            map.to_map(),
            BTreeMap::from([
                ("diag".to_owned(), true),
                ("symbols".to_owned(), true),
                ("refs".to_owned(), false),
                ("hover".to_owned(), false),
            ])
        );
        assert!(map.any());
        assert!(!map.all_configured_use_span_of(&ide));
        assert!(ide_hooks_use_span_of(&core, &ide));

        assert!(fn_or_rule_uses_span_of(&core, "SpanWorker::auto_span"));
        assert!(fn_or_rule_uses_span_of(&core, "SpanWorker::step_span"));
        assert!(!fn_or_rule_uses_span_of(&core, "SpanWorker::step_pure"));
        assert!(fn_or_rule_uses_span_of(&core, "diag_via_run"));
        assert!(fn_or_rule_uses_span_of(&core, "sym_via_method_span"));
        assert!(!fn_or_rule_uses_span_of(&core, "refs_via_method_pure"));
        assert!(!fn_or_rule_uses_span_of(&core, "pure_hover"));
    }

    #[test]
    fn machine_rule_hook_maps_budget_exhaustion_and_respects_cancel() {
        let src = r#"
pub struct MiniDiag {
    uri: Str,
    start: U64,
    end: U64,
    severity: Str,
    message: Str,
}

#[decreases(n)]
fn spin(n: U64) -> U64 {
    if n == 0 { 0 } else { spin(n - 1) }
}

pub machine HeavyLint {
    tapes { calls: U64 }
    rule diag(files: List<(Str, Str)>) -> List<MiniDiag> {
        calls: c => c + 1 + spin(100)
    } where {
        let _ = files;
        []
    }
}
"#;
        let core = Arc::new(elaborate_spec(src).expect("elaborate HeavyLint"));
        let ide = IdeManifestSpec {
            diag: Some("HeavyLint::diag".to_owned()),
            ..IdeManifestSpec::default()
        };
        let tight_limits = NormativeLimits {
            call_fuel: 5,
            ..NormativeLimits::DEFAULT
        };
        let provider =
            CoreEvalIdeProvider::new(Arc::clone(&core), Some(ide.clone()), "heavy".to_owned())
                .with_limits(tight_limits);
        let docs = BTreeMap::from([("file:///a.kayo".to_owned(), "x".to_owned())]);

        let err = provider
            .analyze(&docs, None, &CancelToken::new())
            .expect_err("budget exhaustion must not be mislabeled as SpecError");
        assert!(
            matches!(err, IdeProviderError::BudgetExceeded(_)),
            "expected BudgetExceeded, got {err:?}"
        );

        let cancelled = CancelToken::new();
        cancelled.cancel();
        let cancel_err = provider
            .analyze(&docs, None, &cancelled)
            .expect_err("cancelled token must return Cancelled");
        assert!(
            matches!(cancel_err, IdeProviderError::Cancelled),
            "expected Cancelled, got {cancel_err:?}"
        );
    }
}
