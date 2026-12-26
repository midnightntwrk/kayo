#![forbid(unsafe_code)]
//! Machine structs, zero-cost session-typed coroutine handles, compiled atomic step/input rules,
//! `<M>Trace`, and typed `extern hook` tables for `NativeLayer` (`A3`).

use crate::lang::backend::native::expr::{EmitCtx, TryMode, state_pat_to_pat};
use crate::lang::backend::native::types::{
    TypeCtx, local_ident, prefixed_ident, rust_ident, rust_type, var_ident,
};
use crate::lang::core_ir::{CoreMachine, CoreOrigins};
use crate::lang::core_ir::{Expr, RuleDecl, TypeExpr, VariantDecl, VariantKind, WhereClause};
use crate::lang::core_ir::{state_expr_name, state_pat_name};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Emit all types, typestate handles, compiled atomic step/input functions, and `<M>Trace` for `m`.
pub fn emit_machine_native(out: &mut String, m: &CoreMachine, ctx: &TypeCtx) {
    emit_tapes_and_state(out, m, ctx);
    emit_step_struct(out, m, ctx);
    emit_step_and_input_fns(out, m, ctx);
    emit_trace_type(out, m, ctx);
    emit_typestate_handles(out, m, ctx);
}

fn emit_tapes_and_state(out: &mut String, m: &CoreMachine, ctx: &TypeCtx) {
    let mn = &m.name;
    out.push_str("#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]\n");
    let _ = writeln!(out, "pub struct {mn}Tapes {{");
    for t in &m.tapes {
        let _ = writeln!(
            out,
            "    pub {}: alloc::sync::Arc<{}>,",
            rust_ident(&t.name),
            rust_type(&t.ty, ctx)
        );
    }
    out.push_str("}\n");
    // `KayoCanon` for tapes
    let _ = writeln!(out, "impl KayoCanon for {mn}Tapes {{");
    super::emit_field_order(out, m.tapes.iter().map(|t| rust_ident(&t.name)));
    out.push_str("    fn kayo_canon(&self) -> String {\n");
    let mut sorted_tapes: Vec<&crate::lang::core_ir::CoreTape> = m.tapes.iter().collect();
    sorted_tapes.sort_by(|a, b| a.name.cmp(&b.name));
    let parts: Vec<String> = sorted_tapes
        .iter()
        .map(|t| {
            format!(
                "format!(\"{}: {{}}\", (*self.{}).kayo_canon())",
                t.name,
                rust_ident(&t.name)
            )
        })
        .collect();
    let joined = if parts.is_empty() {
        "\"\"".to_owned()
    } else {
        format!("[{}].join(\", \")", parts.join(", "))
    };
    let _ = writeln!(
        out,
        "        format!(\"struct(Tapes{{{{{{}}}}}})\", {joined})",
    );
    out.push_str("    }\n}\n");
    let _ = writeln!(
        out,
        "impl KayoJson for {mn}Tapes {{\n    fn kayo_json(&self, out: &mut alloc::string::String) {{\n        out.push('{{');"
    );
    for (i, t) in sorted_tapes.iter().enumerate() {
        if i != 0 {
            out.push_str("        out.push(',');\n");
        }
        let _ = writeln!(
            out,
            "        __kayo_json_escape_str({:?}, out);\n        out.push(':');\n        (*self.{}).kayo_json(out);",
            t.name,
            rust_ident(&t.name)
        );
    }
    out.push_str("        out.push('}');\n    }\n}\n\n");

    let owner = ctx.state_owner(mn);
    if owner != mn.as_str() {
        let _ = writeln!(out, "pub type {mn}State = {owner}State;\n");
    } else if !m.states.is_empty() {
        out.push_str("#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]\n");
        let _ = writeln!(out, "pub enum {mn}State {{");
        for s in &m.states {
            emit_state_variant(out, s, ctx);
        }
        out.push_str("}\n");
        emit_state_canon(out, m);
        emit_state_json(out, mn, &m.states);
    }
}

fn emit_state_variant(out: &mut String, v: &VariantDecl, ctx: &TypeCtx) {
    match &v.kind {
        VariantKind::Unit => {
            let _ = writeln!(out, "    {},", v.name);
        }
        VariantKind::Tuple(ts) => {
            let mapped: Vec<String> = ts.iter().map(|t| rust_type(t, ctx)).collect();
            let _ = writeln!(out, "    {}({}),", v.name, mapped.join(", "));
        }
        VariantKind::Struct(fs) => {
            let _ = writeln!(out, "    {} {{", v.name);
            for f in fs {
                let _ = writeln!(
                    out,
                    "        {}: {},",
                    rust_ident(&f.name),
                    rust_type(&f.ty, ctx)
                );
            }
            out.push_str("    },\n");
        }
    }
}

fn emit_state_canon(out: &mut String, m: &CoreMachine) {
    let (mn, shown, states) = (&m.name, m.source_name(), &m.states);
    let _ = writeln!(out, "impl KayoCanon for {mn}State {{");
    super::emit_variant_order(out, states);
    out.push_str("    fn kayo_canon(&self) -> String {\n        match self {\n");
    for s in states {
        match &s.kind {
            VariantKind::Unit => {
                let _ = writeln!(
                    out,
                    "            Self::{} => String::from(\"ctor({shown}::{})\"),",
                    s.name, s.name
                );
            }
            VariantKind::Tuple(ts) => {
                let vars: Vec<String> = (0..ts.len()).map(|i| format!("v{i}")).collect();
                let canons: Vec<String> =
                    vars.iter().map(|v| format!("{v}.kayo_canon()")).collect();
                let joined = if canons.is_empty() {
                    "\"\"".to_owned()
                } else {
                    format!("[{}].join(\", \")", canons.join(", "))
                };
                let _ = writeln!(
                    out,
                    "            Self::{}({}) => format!(\"ctor({shown}::{}({{}}))\", {joined}),",
                    s.name,
                    vars.join(", "),
                    s.name,
                );
            }
            VariantKind::Struct(fs) => {
                let mut sorted: Vec<&crate::lang::core_ir::FieldDecl> = fs.iter().collect();
                sorted.sort_by(|a, b| a.name.cmp(&b.name));
                let pats: Vec<String> = sorted.iter().map(|f| rust_ident(&f.name)).collect();
                let canons: Vec<String> = sorted
                    .iter()
                    .map(|f| {
                        format!(
                            "format!(\"{}: {{}}\", {}.kayo_canon())",
                            f.name,
                            rust_ident(&f.name)
                        )
                    })
                    .collect();
                let joined = if canons.is_empty() {
                    "\"\"".to_owned()
                } else {
                    format!("[{}].join(\", \")", canons.join(", "))
                };
                let _ = writeln!(
                    out,
                    "            Self::{} {{ {} }} => format!(\"ctor_struct({shown}::{}{{{{{{}}}}}})\", {joined}),",
                    s.name,
                    pats.join(", "),
                    s.name,
                );
            }
        }
    }
    out.push_str("        }\n    }\n}\n\n");
}

fn emit_state_json(out: &mut String, mn: &str, states: &[VariantDecl]) {
    let _ = writeln!(
        out,
        "impl KayoJson for {mn}State {{\n    fn kayo_json(&self, __kayo_out: &mut alloc::string::String) {{\n        match self {{"
    );
    for s in states {
        match &s.kind {
            VariantKind::Unit => {
                let _ = writeln!(
                    out,
                    "            Self::{} => {{\n                __kayo_out.push_str(\"{{\\\"enum\\\":\");\n                __kayo_json_escape_str({mn:?}, __kayo_out);\n                __kayo_out.push_str(\",\\\"variant\\\":\");\n                __kayo_json_escape_str({:?}, __kayo_out);\n                __kayo_out.push('}}');\n            }}",
                    s.name, s.name
                );
            }
            VariantKind::Tuple(ts) => {
                let vars: Vec<String> = (0..ts.len()).map(|i| format!("v{i}")).collect();
                let _ = writeln!(
                    out,
                    "            Self::{}({}) => {{\n                __kayo_out.push_str(\"{{\\\"enum\\\":\");\n                __kayo_json_escape_str({mn:?}, __kayo_out);\n                __kayo_out.push_str(\",\\\"variant\\\":\");\n                __kayo_json_escape_str({:?}, __kayo_out);",
                    s.name,
                    vars.join(", "),
                    s.name
                );
                if !vars.is_empty() {
                    out.push_str("                __kayo_out.push_str(\",\\\"args\\\":[\");\n");
                    for (i, var) in vars.iter().enumerate() {
                        if i != 0 {
                            out.push_str("                __kayo_out.push(',');\n");
                        }
                        let _ = writeln!(out, "                {var}.kayo_json(__kayo_out);");
                    }
                    out.push_str("                __kayo_out.push(']');\n");
                }
                out.push_str("                __kayo_out.push('}');\n            }\n");
            }
            VariantKind::Struct(fs) => {
                let mut sorted: Vec<&crate::lang::core_ir::FieldDecl> = fs.iter().collect();
                sorted.sort_by(|a, b| a.name.cmp(&b.name));
                let pats: Vec<String> = sorted.iter().map(|f| rust_ident(&f.name)).collect();
                let _ = writeln!(
                    out,
                    "            Self::{} {{ {} }} => {{\n                __kayo_out.push_str(\"{{\\\"enum\\\":\");\n                __kayo_json_escape_str({mn:?}, __kayo_out);\n                __kayo_out.push_str(\",\\\"variant\\\":\");\n                __kayo_json_escape_str({:?}, __kayo_out);\n                __kayo_out.push_str(\",\\\"fields\\\":{{\");",
                    s.name,
                    pats.join(", "),
                    s.name
                );
                for (i, f) in sorted.iter().enumerate() {
                    if i != 0 {
                        out.push_str("                __kayo_out.push(',');\n");
                    }
                    let _ = writeln!(
                        out,
                        "                __kayo_json_escape_str({:?}, __kayo_out);\n                __kayo_out.push(':');\n                {}.kayo_json(__kayo_out);",
                        f.name,
                        rust_ident(&f.name)
                    );
                }
                out.push_str("                __kayo_out.push_str(\"}}\");\n            }\n");
            }
        }
    }
    out.push_str("        }\n    }\n}\n\n");
}

fn emit_step_struct(out: &mut String, m: &CoreMachine, ctx: &TypeCtx) {
    let mn = &m.name;
    let st_ty = if m.states.is_empty() {
        "()".to_owned()
    } else {
        format!("{mn}State")
    };
    let ev_ty = m
        .emits
        .as_ref()
        .map_or_else(|| "()".to_owned(), |ty| rust_type(ty, ctx));
    out.push_str("#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]\n");
    let _ = writeln!(out, "pub struct {mn}Step {{");
    let _ = writeln!(out, "    pub tapes: {mn}Tapes,");
    let _ = writeln!(out, "    pub state: {st_ty},");
    let _ = writeln!(out, "    pub event: Option<{ev_ty}>,");
    out.push_str("}\n");
    let _ = writeln!(out, "impl KayoCanon for {mn}Step {{");
    super::emit_field_order(
        out,
        ["tapes", "state", "event"].into_iter().map(str::to_owned),
    );
    out.push_str("    fn kayo_canon(&self) -> String {\n");
    let mut sorted_tapes: Vec<&crate::lang::core_ir::CoreTape> = m.tapes.iter().collect();
    sorted_tapes.sort_by(|a, b| a.name.cmp(&b.name));
    let parts: Vec<String> = sorted_tapes
        .iter()
        .map(|t| {
            format!(
                "format!(\"{}: {{}}\", (*self.tapes.{}).kayo_canon())",
                t.name,
                rust_ident(&t.name)
            )
        })
        .collect();
    let joined = if parts.is_empty() {
        "\"\"".to_owned()
    } else {
        format!("[{}].join(\", \")", parts.join(", "))
    };
    let _ = writeln!(
        out,
        "        format!(\"step({}, state={{}}, tapes={{{{{{}}}}}}, event={{}})\", self.state.kayo_canon(), {joined}, self.event.kayo_canon())",
        m.source_name(),
    );
    out.push_str("    }\n}\n");
    let _ = writeln!(
        out,
        "impl KayoJson for {mn}Step {{\n    fn kayo_json(&self, out: &mut alloc::string::String) {{\n        out.push_str(\"{{\\\"machine\\\":\");\n        __kayo_json_escape_str({mn:?}, out);\n        out.push_str(\",\\\"tapes\\\":\");\n        self.tapes.kayo_json(out);\n        out.push_str(\",\\\"state\\\":\");\n        self.state.kayo_json(out);\n        out.push_str(\",\\\"event\\\":\");\n        self.event.kayo_json(out);\n        out.push('}}');\n    }}\n}}\n"
    );
}

#[derive(Clone, Copy)]
enum CommitMode<'a> {
    Step,
    StepNamed(&'a str),
    InputRet,
}

fn emit_step_and_input_fns(out: &mut String, m: &CoreMachine, ctx: &TypeCtx) {
    let mn = &m.name;
    let st_ty = if m.states.is_empty() {
        "()".to_owned()
    } else {
        format!("{mn}State")
    };
    let ev_ty = m
        .emits
        .as_ref()
        .map_or_else(|| "()".to_owned(), |ty| rust_type(ty, ctx));

    // Compiled automatic 1-step function with fired rule name (`__kayo_step_named_<M>`)
    out.push_str("#[allow(dead_code)]\n");
    let _ = writeln!(
        out,
        "pub fn __kayo_step_named_{mn}(__tapes: &{mn}Tapes, __cur_st: &{st_ty}, __kayo_hooks: &__KayoHooks) -> Result<Option<({mn}Tapes, {st_ty}, Option<{ev_ty}>, &'static str)>, &'static str> {{"
    );
    out.push_str("    let _ = (__tapes, __cur_st, __kayo_hooks);\n");
    for (idx, rule) in m.rules.iter().enumerate() {
        if rule.has_input_parens || rule.input.is_some() {
            continue;
        }
        emit_rule_variants(out, m, rule, idx, ctx, CommitMode::StepNamed(&rule.name));
    }
    out.push_str("    Ok(None)\n}\n\n");

    // Compiled automatic 1-step function (`__kayo_step_<M>`)
    let _ = writeln!(
        out,
        "pub fn __kayo_step_{mn}(__tapes: &{mn}Tapes, __cur_st: &{st_ty}, __kayo_hooks: &__KayoHooks) -> Result<Option<({mn}Tapes, {st_ty}, Option<{ev_ty}>)>, &'static str> {{\n    Ok(__kayo_step_named_{mn}(__tapes, __cur_st, __kayo_hooks)?.map(|(tapes, state, event, _)| (tapes, state, event)))\n}}\n"
    );

    // Compiled input-driven rule functions (`__kayo_input_<M>_<rule>`, plus `__kayo_input_ret_<M>_<rule>` when returning)
    for (idx, rule) in m.rules.iter().enumerate() {
        if !rule.has_input_parens && rule.input.is_none() {
            continue;
        }
        let prefix = super::super::rule_arg_prefix(m, rule);
        let mut param_sigs = Vec::new();
        let mut forward_args = Vec::new();
        if let Some((pname, pty)) = &rule.input {
            param_sigs.push(format!("{prefix}{pname}: {}", rust_type(pty, ctx)));
            forward_args.push(format!("{prefix}{pname}"));
        }
        for (pname, pty) in &rule.extra_inputs {
            param_sigs.push(format!("{prefix}{pname}: {}", rust_type(pty, ctx)));
            forward_args.push(format!("{prefix}{pname}"));
        }
        let extra_params = if param_sigs.is_empty() {
            String::new()
        } else {
            format!("{}, ", param_sigs.join(", "))
        };
        let input_fn = prefixed_ident(&format!("__kayo_input_{mn}_"), &rule.name);
        if rule.ret_expr.is_some() {
            let ret_ty_expr = rule
                .ret_ty
                .clone()
                .or_else(|| rule.ret_expr.as_ref().and_then(|e| e.ty().repr()));
            let ret_ty = ret_ty_expr
                .as_ref()
                .map_or_else(|| "()".to_owned(), |ty| rust_type(ty, ctx));
            let input_ret_fn = prefixed_ident(&format!("__kayo_input_ret_{mn}_"), &rule.name);
            out.push_str("#[allow(dead_code)]\n");
            let _ = writeln!(
                out,
                "pub fn {input_ret_fn}(__tapes: &{mn}Tapes, __cur_st: &{st_ty}, {extra_params}__kayo_hooks: &__KayoHooks) -> Result<Option<({mn}Tapes, {st_ty}, Option<{ev_ty}>, {ret_ty})>, &'static str> {{"
            );
            out.push_str("    let _ = (__tapes, __cur_st, __kayo_hooks);\n");
            emit_rule_variants(out, m, rule, idx, ctx, CommitMode::InputRet);
            out.push_str("    Ok(None)\n}\n\n");

            let forwarded = if forward_args.is_empty() {
                String::new()
            } else {
                format!("{}, ", forward_args.join(", "))
            };
            let _ = writeln!(
                out,
                "pub fn {input_fn}(__tapes: &{mn}Tapes, __cur_st: &{st_ty}, {extra_params}__kayo_hooks: &__KayoHooks) -> Result<Option<({mn}Tapes, {st_ty}, Option<{ev_ty}>)>, &'static str> {{\n    Ok({input_ret_fn}(__tapes, __cur_st, {forwarded}__kayo_hooks)?.map(|(tapes, state, event, _)| (tapes, state, event)))\n}}\n"
            );
        } else {
            let _ = writeln!(
                out,
                "pub fn {input_fn}(__tapes: &{mn}Tapes, __cur_st: &{st_ty}, {extra_params}__kayo_hooks: &__KayoHooks) -> Result<Option<({mn}Tapes, {st_ty}, Option<{ev_ty}>)>, &'static str> {{"
            );
            out.push_str("    let _ = (__tapes, __cur_st, __kayo_hooks);\n");
            emit_rule_variants(out, m, rule, idx, ctx, CommitMode::Step);
            out.push_str("    Ok(None)\n}\n\n");
        }
    }
}

fn emit_rule_variants(
    out: &mut String,
    m: &CoreMachine,
    rule: &RuleDecl,
    idx: usize,
    ctx: &TypeCtx,
    mode: CommitMode<'_>,
) {
    if let Some(variants) = ctx
        .alternatives
        .as_ref()
        .and_then(|a| a.rules.get(&(m.name.clone(), idx)))
    {
        for (id, variant) in variants {
            let _ = writeln!(out, "    if MUTANT_ID.get() == {id} {{");
            emit_rule_block(out, m, variant, idx, ctx, mode);
            out.push_str("    } else ");
        }
        out.push_str(
            "{
",
        );
        emit_rule_block(out, m, rule, idx, ctx, mode);
        out.push_str(
            "    }
",
        );
    } else {
        emit_rule_block(out, m, rule, idx, ctx, mode);
    }
}

fn emit_rule_block(
    out: &mut String,
    m: &CoreMachine,
    rule: &RuleDecl,
    idx: usize,
    ctx: &TypeCtx,
    mode: CommitMode<'_>,
) {
    let mn = &m.name;
    let mut ectx = EmitCtx::new(ctx, TryMode::RuleWhere(idx));
    let mut bound = BTreeSet::new();
    let fail_stmt = format!("break '__rule_{idx}");
    let mut body = String::new();

    // 1. Check state pattern FIRST (O(1) tag check; zero tape clones on mismatch!)
    if let Some(st) = &rule.state_trans {
        let sname = state_pat_name(&st.from);
        let pat = state_pat_to_pat(mn, &st.from);
        let st_ty = TypeExpr::Named(format!("{mn}State"), Vec::new());
        if let Some(sv) = m.states.iter().find(|s| s.name == sname) {
            bind_state_pat_types(&st.from, sv, ctx, &mut ectx.locals);
        }
        ectx.emit_pat_check(
            &mut body,
            "(*__cur_st)",
            &pat,
            Some(&st_ty),
            &mut bound,
            &fail_stmt,
        );
    }

    // 2. Match all tape `before` patterns directly through `&*__tapes.<t>` (zero full-tape clones!)
    for diff in &rule.diffs {
        let t_ty = m
            .tapes
            .iter()
            .find(|t| t.name == diff.tape)
            .map(|t| t.ty.clone());
        if let Some(ref ty) = t_ty {
            ctx.bind_pat_idents(&diff.pat, ty, &mut ectx.locals);
        }
        ectx.emit_pat_check(
            &mut body,
            &format!("(*__tapes.{})", rust_ident(&diff.tape)),
            &diff.pat,
            t_ty.as_ref(),
            &mut bound,
            &fail_stmt,
        );
    }

    // Bind the rule's entry names (tapes) only AFTER all head/state patterns matched.
    for t in &m.tapes {
        let Some(&id) = rule.inputs.get(&t.name) else {
            continue;
        };
        let local = local_ident(id, &t.name);
        if let std::collections::btree_map::Entry::Vacant(slot) = ectx.locals.entry(local.clone()) {
            let rt = rust_ident(&t.name);
            let _ = write!(body, "let {local} = (*__tapes.{rt}).clone(); ");
            slot.insert(t.ty.clone());
        }
    }

    let prefix = super::super::rule_arg_prefix(m, rule);
    for (name, ty) in rule.input.iter().chain(&rule.extra_inputs) {
        let Some(&id) = rule.inputs.get(name) else {
            continue;
        };
        let local = local_ident(id, name);
        let _ = write!(body, "let {local} = {prefix}{name}.clone(); ");
        ectx.locals.insert(local, ty.clone());
    }
    let coverage = ctx
        .coverage
        .as_ref()
        .filter(|slots| slots.schema.rule_id(mn, &rule.name).is_some());
    if let Some(slots) = coverage {
        ectx.local_sites = slots.schema.rule_local_sites(mn, rule);
        let matched = slots.id(&format!("matched::{mn}::{}", rule.name));
        let _ = write!(body, "let __cov_rule = __cov::matched(\"{mn}\", {matched}); ");
    }
    // 3. Evaluate all `where` clauses atomically
    let emitted_expr = emit_rule_where_clauses(&mut body, m, rule, &mut ectx, &fail_stmt);
    // 4. Next state, then the `after` updates.
    let step = emit_rule_commit(&mut body, m, rule, &mut ectx, &emitted_expr, mode);
    let _ = write!(out, "    '__rule_{idx}: {{ {body} ");
    if let Some(slots) = coverage {
        emit_covered_step(out, m, rule, slots, &step, &ctx.origins);
    } else {
        let _ = writeln!(out, "return Ok(Some({step})); }}");
    }
}

/// Binds the next state, then each `after` RHS in `rule.diffs` order, then evaluates `ret_expr`
/// against pre-step bindings; returns the step tuple matching `mode`.
fn emit_rule_commit(
    body: &mut String,
    m: &CoreMachine,
    rule: &RuleDecl,
    ectx: &mut EmitCtx<'_>,
    emitted_expr: &str,
    mode: CommitMode<'_>,
) -> String {
    let mn = &m.name;
    let next_st = if let Some(st) = &rule.state_trans {
        emit_state_expr(mn, m, &st.to, ectx)
    } else {
        "__cur_st.clone()".to_owned()
    };
    let next_st_v = ectx.fresh("next_st");
    let _ = write!(body, "let {next_st_v} = {next_st}; ");

    let mut updated: BTreeMap<&str, String> = BTreeMap::new();
    for diff in &rule.diffs {
        let Some(after) = &diff.after else { continue };
        if updated.contains_key(diff.tape.as_str()) {
            continue;
        }
        let t_ty = m.tapes.iter().find(|t| t.name == diff.tape).map(|t| &t.ty);
        let rhs = ectx.emit_expr(after, t_ty);
        let diff_v = ectx.fresh("diff");
        let _ = write!(body, "let {diff_v} = {rhs}; ");
        updated.insert(diff.tape.as_str(), diff_v);
    }
    let ret_val = match mode {
        CommitMode::InputRet => {
            let ret_e = rule.ret_expr.as_ref().map_or_else(
                || "()".to_owned(),
                |ret| ectx.emit_expr(ret, rule.ret_ty.as_ref()),
            );
            let ret_v = ectx.fresh("ret");
            let _ = write!(body, "let {ret_v} = {ret_e}; ");
            Some(ret_v)
        }
        CommitMode::Step | CommitMode::StepNamed(_) => {
            if let Some(ret) = &rule.ret_expr {
                let ret_e = ectx.emit_expr(ret, rule.ret_ty.as_ref());
                let _ = write!(body, "let _ = {ret_e}; ");
            }
            None
        }
    };

    let next_fields: Vec<String> = m
        .tapes
        .iter()
        .map(|t| {
            let field = rust_ident(&t.name);
            updated.get(t.name.as_str()).map_or_else(
                || format!("{field}: alloc::sync::Arc::clone(&__tapes.{field})"),
                |v| format!("{field}: alloc::sync::Arc::new({v})"),
            )
        })
        .collect();
    match mode {
        CommitMode::Step => format!(
            "({mn}Tapes {{ {} }}, {next_st_v}, {emitted_expr})",
            next_fields.join(", ")
        ),
        CommitMode::StepNamed(rule_name) => format!(
            "({mn}Tapes {{ {} }}, {next_st_v}, {emitted_expr}, {rule_name:?})",
            next_fields.join(", ")
        ),
        CommitMode::InputRet => format!(
            "({mn}Tapes {{ {} }}, {next_st_v}, {emitted_expr}, {})",
            next_fields.join(", "),
            ret_val.unwrap_or_else(|| "()".to_owned())
        ),
    }
}

fn emit_covered_step(
    out: &mut String,
    m: &CoreMachine,
    rule: &RuleDecl,
    slots: &super::coverage::Slots,
    step: &str,
    origins: &CoreOrigins,
) {
    let fired = slots.id(&format!("rule::{}::{}", m.name, rule.name));
    let _ = writeln!(out, "let __next = {step};");
    for tape in &m.tapes {
        let pool = match &tape.ty {
            TypeExpr::Pool(ty) => match ty.unrestricted() {
                TypeExpr::Named(n, _) => Some(n.as_str()),
                _ => None,
            },
            TypeExpr::Map(_, ty) => match ty.as_ref() {
                TypeExpr::Named(n, _) => origins.machine_of_states(n),
                _ => None,
            },
            _ => None,
        };
        if let Some(name) = pool {
            let field = rust_ident(&tape.name);
            let ids = ["size_0", "size_1", "size_ge2", "mixed_fate"]
                .map(|event| slots.id(&format!("pool::{name}::{event}")));
            let _ = writeln!(
                out,
                "__cov::pool(&__tapes.{field}, &__next.0.{field}, {ids:?});"
            );
        }
    }
    let _ = writeln!(
        out,
        "__cov_rule.commit({fired}); return Ok(Some(__next)); }}"
    );
}

fn bind_state_pat_types(
    sp: &crate::lang::core_ir::StatePat,
    sv: &VariantDecl,
    ctx: &TypeCtx,
    locals: &mut BTreeMap<String, TypeExpr>,
) {
    match (sp, &sv.kind) {
        (crate::lang::core_ir::StatePat::Tuple(_, ps), VariantKind::Tuple(ts)) => {
            for (p, t) in ps.iter().zip(ts) {
                ctx.bind_pat_idents(p, t, locals);
            }
        }
        (crate::lang::core_ir::StatePat::Struct(_, fps), VariantKind::Struct(fs)) => {
            let fm: BTreeMap<String, TypeExpr> =
                fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect();
            for fp in fps {
                match fp {
                    crate::lang::core_ir::FieldPat::Shorthand(f) => {
                        if let Some(ft) = fm.get(&f.name_hint) {
                            locals.insert(var_ident(f), ft.clone());
                        }
                    }
                    crate::lang::core_ir::FieldPat::Named(f, p) => {
                        if let Some(ft) = fm.get(f) {
                            ctx.bind_pat_idents(p, ft, locals);
                        }
                    }
                    crate::lang::core_ir::FieldPat::Rest => {}
                }
            }
        }
        _ => {}
    }
}

fn emit_state_expr(mn: &str, m: &CoreMachine, se: &Expr, ectx: &mut EmitCtx<'_>) -> String {
    match se {
        Expr::QualCall {
            op: v, args: None, ..
        } => format!("{mn}State::{v}"),
        Expr::QualCall {
            op: v,
            args: Some(es),
            ..
        } => {
            let ts = m.state_tuple(v);
            let args: Vec<String> = es
                .iter()
                .enumerate()
                .map(|(i, e)| ectx.emit_expr(e, ts.get(i)))
                .collect();
            format!("{mn}State::{v}({})", args.join(", "))
        }
        Expr::CtorStruct {
            variant: v,
            fields: fs,
            ..
        } => {
            let fm = m.state_fields(v);
            let parts: Vec<String> = fs
                .iter()
                .map(|(k, e)| {
                    let fty = fm.iter().find(|f| f.name == *k).map(|f| &f.ty);
                    format!("{}: {}", rust_ident(k), ectx.emit_expr(e, fty))
                })
                .collect();
            format!("{mn}State::{v} {{ {} }}", parts.join(", "))
        }
        Expr::If {
            cond,
            then_br: then_st,
            else_br: else_st,
            ..
        } => {
            let c = ectx.emit_expr(cond, Some(&TypeExpr::Bool));
            let t = emit_state_expr(mn, m, then_st, ectx);
            let e = emit_state_expr(mn, m, else_st, ectx);
            let [then_hit, else_hit] = ectx.if_hits(se);
            format!("if {c} {{ {then_hit}{t} }} else {{ {else_hit}{e} }}")
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            let st_ty = scrutinee.ty().repr();
            let (bind, access) = ectx.emit_subject(scrutinee, None, "st_scrut");
            let m_lbl = ectx.fresh("st_match");
            let mut out = format!("'{m_lbl}: {{ {bind} ");
            for (i, (pat, arm_st)) in arms.iter().enumerate() {
                let a_lbl = format!("{m_lbl}_a{i}");
                let saved = ectx.locals.clone();
                if let Some(ref ty) = st_ty {
                    ectx.types.bind_pat_idents(pat, ty, &mut ectx.locals);
                }
                let mut pat_code = String::new();
                let mut bound = BTreeSet::new();
                ectx.emit_pat_check(
                    &mut pat_code,
                    &access,
                    pat,
                    st_ty.as_ref(),
                    &mut bound,
                    &format!("break '{a_lbl}"),
                );
                pat_code.push_str(&ectx.arm_hits(se, i));
                let arm_code = emit_state_expr(mn, m, arm_st, ectx);
                ectx.locals = saved;
                let _ = write!(
                    out,
                    "'{a_lbl}: {{ {pat_code} break '{m_lbl} ({arm_code}); }} "
                );
            }
            out.push_str("return Err(\"non-exhaustive-match\"); }");
            out
        }
        _ => unreachable!("invalid state expression"),
    }
}

fn emit_trace_type(out: &mut String, m: &CoreMachine, ctx: &TypeCtx) {
    let mn = &m.name;
    let init_st = m.states.first().map_or_else(
        || "()".to_owned(),
        |first| format!("{mn}State::{}", first.name),
    );
    let st_ty = if m.states.is_empty() {
        "()".to_owned()
    } else {
        format!("{mn}State")
    };
    let ev_ty = m
        .emits
        .as_ref()
        .map_or_else(|| "()".to_owned(), |ty| rust_type(ty, ctx));

    out.push_str("#[derive(Debug, Clone)]\n");
    let _ = writeln!(out, "pub struct {mn}Trace {{");
    let _ = writeln!(out, "    steps: Vec<{mn}Step>,");
    out.push_str("    hooks: __KayoHooks,\n");
    out.push_str("}\n");
    let _ = writeln!(
        out,
        "impl PartialEq for {mn}Trace {{ fn eq(&self, rhs: &Self) -> bool {{ self.steps == rhs.steps }} }}\nimpl Eq for {mn}Trace {{}}\nimpl PartialOrd for {mn}Trace {{ fn partial_cmp(&self, rhs: &Self) -> Option<core::cmp::Ordering> {{ Some(self.cmp(rhs)) }} }}\nimpl Ord for {mn}Trace {{ fn cmp(&self, rhs: &Self) -> core::cmp::Ordering {{ self.steps.cmp(&rhs.steps) }} }}"
    );
    let _ = writeln!(out, "impl KayoCanon for {mn}Trace {{");
    super::emit_field_order(out, std::iter::once("steps".to_owned()));
    out.push_str("    fn kayo_canon(&self) -> String { self.steps.kayo_canon() }\n}\n");
    let _ = writeln!(
        out,
        "impl KayoJson for {mn}Trace {{\n    fn kayo_json(&self, out: &mut alloc::string::String) {{ self.steps.kayo_json(out); }}\n}}\n"
    );

    let _ = writeln!(out, "impl {mn}Trace {{");
    let _ = writeln!(
        out,
        "    pub fn steps(&self) -> &[{mn}Step] {{ &self.steps }}"
    );
    let _ = writeln!(
        out,
        "    pub fn init(tapes: {mn}Tapes, hooks: __KayoHooks) -> Self {{\n        Self {{ steps: vec![{mn}Step {{ tapes, state: {init_st}, event: None }}], hooks }}\n    }}\n    #[allow(dead_code)]\n    pub fn from_steps(steps: Vec<{mn}Step>, hooks: __KayoHooks) -> Self {{ Self {{ steps, hooks }} }}"
    );
    out.push_str(
        "    pub fn __kayo_with_hooks(mut self, hooks: &__KayoHooks) -> Self { self.hooks = hooks.clone(); self }\n",
    );
    let _ = writeln!(
        out,
        "    pub fn last_step(&self) -> Result<&{mn}Step, &'static str> {{ self.steps.last().ok_or(\"missing-field\") }}"
    );
    let _ = writeln!(
        out,
        "    pub fn first_step(&self) -> Result<&{mn}Step, &'static str> {{ self.steps.first().ok_or(\"missing-field\") }}"
    );
    let run = if ctx.coverage.is_some() {
        format!("let __cov_run = __cov::run(\"{mn}\"); ")
    } else {
        String::new()
    };
    let exhausted = super::MACHINE_STEPS_SENTINEL;
    let _ = writeln!(
        out,
        "    pub fn __kayo_resume(mut self) -> Result<Self, &'static str> {{\n        {run}let mut __taken: u64 = 0;\n        loop {{\n            let last = self.steps.last().ok_or(\"empty-trace\")?;\n            match __kayo_step_{mn}(&last.tapes, &last.state, &self.hooks)? {{\n                Some(_) if __taken == self.hooks.__machine_steps() => return Err({exhausted:?}),\n                Some((tapes, state, event)) => {{ __taken += 1; self.steps.push({mn}Step {{ tapes, state, event }}); }}\n                None => return Ok(self),\n            }}\n        }}\n    }}"
    );
    let _ = writeln!(
        out,
        "    pub fn resume(self) -> Result<Self, &'static str> {{ self.__kayo_resume() }}"
    );
    let _ = writeln!(
        out,
        "    pub fn run_auto(tapes: {mn}Tapes, hooks: __KayoHooks) -> Result<Self, &'static str> {{\n        Self::init(tapes, hooks).__kayo_resume()\n    }}"
    );
    let _ = writeln!(
        out,
        "    pub fn run_handled<F>(tapes: {mn}Tapes, hooks: __KayoHooks, mut handler: F) -> Result<Self, &'static str>\n    where F: FnMut(&{mn}Tapes, &{st_ty}, &__KayoHooks) -> Result<Option<({mn}Tapes, {st_ty}, Option<{ev_ty}>)>, &'static str> {{\n        let mut tr = Self::init(tapes, hooks);\n        {run}let mut __taken: u64 = 0;\n        loop {{\n            let last = tr.steps.last().ok_or(\"empty-trace\")?;\n            let next = match __kayo_step_{mn}(&last.tapes, &last.state, &tr.hooks)? {{\n                Some(step) => Some(step),\n                None => handler(&last.tapes, &last.state, &tr.hooks)?,\n            }};\n            match next {{\n                Some(_) if __taken == tr.hooks.__machine_steps() => return Err({exhausted:?}),\n                Some((tapes, state, event)) => {{ __taken += 1; tr.steps.push({mn}Step {{ tapes, state, event }}); }}\n                None => return Ok(tr),\n            }}\n        }}\n    }}"
    );
    for rule in &m.rules {
        if !rule.has_input_parens && rule.input.is_none() {
            continue;
        }
        let rn = prefixed_ident("__kayo_rule_", &rule.name);
        let input_fn = prefixed_ident(&format!("__kayo_input_{mn}_"), &rule.name);
        let mut param_sigs = Vec::new();
        let mut param_args = Vec::new();
        for (i, (_, pty)) in rule.input.iter().chain(&rule.extra_inputs).enumerate() {
            param_sigs.push(format!("__a{i}: {}", rust_type(pty, ctx)));
            param_args.push(format!("__a{i}"));
        }
        let sig_str = if param_sigs.is_empty() {
            String::new()
        } else {
            format!(", {}", param_sigs.join(", "))
        };
        let call_args = if param_args.is_empty() {
            String::new()
        } else {
            format!("{}, ", param_args.join(", "))
        };
        let _ = writeln!(
            out,
            "    pub fn {rn}(mut self{sig_str}) -> Result<Self, &'static str> {{\n        {run}let last = self.steps.last().ok_or(\"empty-trace\")?;\n        match {input_fn}(&last.tapes, &last.state, {call_args}&self.hooks)? {{\n            Some((tapes, state, event)) => {{ self.steps.push({mn}Step {{ tapes, state, event }}); Ok(self) }}\n            None => Err(\"input-rule-not-enabled\"),\n        }}\n    }}",
        );
    }
    out.push_str("}\n\n");
}

fn typestate_handle_name(mn: &str, state_name: &str) -> String {
    if matches!(state_name, "Step" | "Tapes" | "State" | "Trace" | "Yield") {
        format!("{mn}StateHandle_{state_name}")
    } else {
        format!("{mn}{state_name}")
    }
}

fn emit_typestate_handles(out: &mut String, m: &CoreMachine, ctx: &TypeCtx) {
    let mn = &m.name;
    if m.states.is_empty() {
        return;
    }
    for s in &m.states {
        let hname = typestate_handle_name(mn, &s.name);
        out.push_str("#[derive(Debug, Clone, PartialEq, Eq)]\n");
        let _ = writeln!(out, "pub struct {hname} {{");
        let _ = writeln!(out, "    pub tapes: {mn}Tapes,");
        match &s.kind {
            VariantKind::Unit => {}
            VariantKind::Tuple(ts) => {
                for (i, ty) in ts.iter().enumerate() {
                    let _ = writeln!(out, "    pub field_{i}: {},", rust_type(ty, ctx));
                }
            }
            VariantKind::Struct(fs) => {
                for f in fs {
                    let _ = writeln!(
                        out,
                        "    pub {}: {},",
                        rust_ident(&f.name),
                        rust_type(&f.ty, ctx)
                    );
                }
            }
        }
        out.push_str("}\n\n");
    }
    out.push_str("#[derive(Debug, Clone, PartialEq, Eq)]\n");
    let _ = writeln!(out, "pub enum {mn}Yield {{");
    for s in &m.states {
        let hname = typestate_handle_name(mn, &s.name);
        let _ = writeln!(out, "    {}({hname}),", s.name);
    }
    out.push_str("}\n\n");

    if let Some(first) = m.states.first()
        && matches!(first.kind, VariantKind::Unit)
    {
        let first_hname = typestate_handle_name(mn, &first.name);
        let _ = writeln!(out, "impl {first_hname} {{");
        let _ = writeln!(
            out,
            "    pub const fn init(tapes: {mn}Tapes) -> Self {{ Self {{ tapes }} }}"
        );
        let run = if ctx.coverage.is_some() {
            format!("let __cov_run = __cov::run(\"{mn}\");\n        ")
        } else {
            String::new()
        };
        let _ = writeln!(
            out,
            "    pub fn resume(self) -> {mn}Yield {{\n        {run}let mut cur_tapes = self.tapes;\n        let mut cur_state = {mn}State::{};\n        let hooks = __KayoHooks::default();\n        for _ in 0..hooks.__machine_steps() {{\n            match __kayo_step_{mn}(&cur_tapes, &cur_state, &hooks) {{\n                Ok(Some((nt, ns, _))) => {{ cur_tapes = nt; cur_state = ns; }}\n                _ => break,\n            }}\n        }}\n        match cur_state {{",
            first.name
        );
        for s in &m.states {
            let hname = typestate_handle_name(mn, &s.name);
            match &s.kind {
                VariantKind::Unit => {
                    let _ = writeln!(
                        out,
                        "            {mn}State::{} => {mn}Yield::{}({hname} {{ tapes: cur_tapes }}),",
                        s.name, s.name
                    );
                }
                VariantKind::Tuple(ts) => {
                    let vs: Vec<String> = (0..ts.len()).map(|i| format!("field_{i}")).collect();
                    let _ = writeln!(
                        out,
                        "            {mn}State::{}({}) => {mn}Yield::{}({hname} {{ tapes: cur_tapes, {} }}),",
                        s.name,
                        vs.join(", "),
                        s.name,
                        vs.join(", ")
                    );
                }
                VariantKind::Struct(fs) => {
                    let vs: Vec<String> = fs.iter().map(|f| rust_ident(&f.name)).collect();
                    let _ = writeln!(
                        out,
                        "            {mn}State::{} {{ {} }} => {mn}Yield::{}({hname} {{ tapes: cur_tapes, {} }}),",
                        s.name,
                        vs.join(", "),
                        s.name,
                        vs.join(", ")
                    );
                }
            }
        }
        out.push_str("        }\n    }\n}\n\n");
    }

    // State-specific input-rule host methods attached strictly to their `From` typestate handle!
    emit_typestate_input_methods(out, m, ctx);
}

fn emit_rule_where_clauses(
    body: &mut String,
    m: &CoreMachine,
    rule: &RuleDecl,
    ectx: &mut EmitCtx<'_>,
    fail_stmt: &str,
) -> String {
    let mut emitted_expr = String::from("None");
    for (wi, wc) in rule.where_clauses.iter().enumerate() {
        match wc {
            WhereClause::Requires(cond) => {
                let c = if rule.else_of.is_none()
                    && let Some(slots) = &ectx.types.coverage
                    && let Some(gid) = slots.guard_id(&format!("rule::{}::{}#{wi}", m.name, rule.name))
                {
                    super::emit_mcdc_guard_expr(ectx, cond, gid)
                } else {
                    ectx.emit_expr(cond, Some(&TypeExpr::Bool))
                };
                let _ = write!(body, "if !({c}) {{ {fail_stmt}; }} ");
            }
            WhereClause::Let(pat, expr) => {
                let vt = expr.ty().repr();
                let (bind, access) = ectx.emit_subject(expr, None, "wlet");
                if let Some(ref ty) = vt {
                    ectx.types.bind_pat_idents(pat, ty, &mut ectx.locals);
                }
                let _ = write!(body, "{bind} ");
                ectx.emit_pat_check(
                    body,
                    &access,
                    pat,
                    vt.as_ref(),
                    &mut BTreeSet::new(),
                    fail_stmt,
                );
            }
            WhereClause::Emit(ev) => {
                let ev_e = ectx.emit_expr(ev, m.emits.as_ref());
                let ev_v = ectx.fresh("wev");
                let _ = write!(body, "let {ev_v} = {ev_e}; ");
                emitted_expr = format!("Some({ev_v})");
            }
        }
    }
    emitted_expr
}

fn emit_typestate_input_methods(out: &mut String, m: &CoreMachine, ctx: &TypeCtx) {
    let mn = &m.name;
    for r in &m.rules {
        if !r.extra_inputs.is_empty() {
            continue;
        }
        if let (Some((pname, pty)), Some(st)) = (&r.input, &r.state_trans) {
            if matches!(st.to, Expr::If { .. } | Expr::Match { .. }) {
                continue;
            }
            let from_s = state_pat_name(&st.from);
            let to_s = state_expr_name(&st.to);
            let target_is_unit = m
                .states
                .iter()
                .find(|s| s.name == to_s)
                .is_some_and(|s| matches!(s.kind, VariantKind::Unit));
            if target_is_unit {
                let from_state_ctor =
                    match m.states.iter().find(|s| s.name == from_s).map(|s| &s.kind) {
                        Some(VariantKind::Unit) => format!("{mn}State::{from_s}"),
                        Some(VariantKind::Tuple(ts)) => {
                            let fs: Vec<String> =
                                (0..ts.len()).map(|i| format!("self.field_{i}")).collect();
                            format!("{mn}State::{from_s}({})", fs.join(", "))
                        }
                        Some(VariantKind::Struct(fs)) => {
                            let ps: Vec<String> = fs
                                .iter()
                                .map(|f| {
                                    format!("{}: self.{}", rust_ident(&f.name), rust_ident(&f.name))
                                })
                                .collect();
                            format!("{mn}State::{from_s} {{ {} }}", ps.join(", "))
                        }
                        None => continue,
                    };
                let rn = rust_ident(&r.name);
                let input_fn = prefixed_ident(&format!("__kayo_input_{mn}_"), &r.name);
                let rp = rust_ident(pname);
                let from_h = typestate_handle_name(mn, from_s);
                let to_h = typestate_handle_name(mn, to_s);
                let run = if ctx.coverage.is_some() {
                    format!("let __cov_run = __cov::run(\"{mn}\");\n        ")
                } else {
                    String::new()
                };
                let _ = writeln!(out, "impl {from_h} {{");
                let _ = writeln!(
                    out,
                    "    pub fn {rn}(self, {rp}: {}) -> {to_h} {{\n        {run}let hooks = __KayoHooks::default();\n        let st = {from_state_ctor};\n        let tapes = match {input_fn}(&self.tapes, &st, {rp}, &hooks) {{\n            Ok(Some((nt, _, _))) => nt,\n            _ => self.tapes,\n        }};\n        {to_h} {{ tapes }}\n    }}\n}}\n",
                    rust_type(pty, ctx)
                );
            }
        }
    }
}
