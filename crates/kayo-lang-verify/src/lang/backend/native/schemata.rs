//! Only the mutation driver supplies alternatives. All calls, including recursion,
//! dispatch in the same worker-local campaign.
use super::{CoreProgram, FnDecl, TypeCtx, emit_lib_rs_world1, export_constants};
use crate::lang::core_ir::{CoreGrammar, RuleDecl};
use std::collections::BTreeMap;
use std::fmt::Write as _;

#[derive(Clone, Debug, Default)]
pub(super) struct Alternatives {
    pub grammars: BTreeMap<String, Vec<(usize, CoreGrammar)>>,
    pub functions: BTreeMap<String, Vec<(usize, FnDecl)>>,
    pub rules: BTreeMap<(String, usize), Vec<(usize, RuleDecl)>>,
}

fn compatible(base: &CoreProgram, other: &CoreProgram) -> bool {
    base.structs == other.structs
        && base.enums == other.enums
        && base.consts == other.consts
        && base.hooks == other.hooks
        && base.grammars.len() == other.grammars.len()
        && base.grammars.iter().zip(&other.grammars).all(|(a, b)| {
            a.name == b.name && a.source_kind == b.source_kind && a.ast_ty == b.ast_ty
        })
        && base.mappings == other.mappings
        && base.fns.len() == other.fns.len()
        && base.fns.iter().zip(&other.fns).all(|(a, b)| {
            a.name == b.name
                && a.params == b.params
                && a.ret_ty == b.ret_ty
                && a.type_params == b.type_params
                && a.is_partial == b.is_partial
                && a.decreases.is_some() == b.decreases.is_some()
        })
        && base.machines.len() == other.machines.len()
        && base.machines.iter().zip(&other.machines).all(|(a, b)| {
            a.name == b.name
                && a.hooks == b.hooks
                && a.refines == b.refines
                && a.emits == b.emits
                && a.tapes == b.tapes
                && a.states == b.states
                && a.rules.len() == b.rules.len()
                && a.rules.iter().zip(&b.rules).all(|(r, s)| {
                    r.name == s.name
                        && r.input == s.input
                        && r.extra_inputs == s.extra_inputs
                        && r.has_input_parens == s.has_input_parens
                        && r.ret_ty == s.ret_ty
                        && super::super::rule_arg_prefix(a, r)
                            == super::super::rule_arg_prefix(b, s)
                })
        })
}

pub(crate) fn emit(
    base: &CoreProgram,
    mutants: &[&CoreProgram],
) -> Option<(String, Vec<Option<usize>>)> {
    let mut alts = Alternatives::default();
    let mut ids = Vec::new();
    let mut id = 0;
    for other in mutants {
        // A mutation may leave an unused helper behind. Re-sealing proves
        // that no retained declaration depends on the additional functions.
        let reduced = (other.fns.len() > base.fns.len()).then(|| {
            other.try_reseal(|draft| {
                draft
                    .fns
                    .retain(|f| base.fns.iter().any(|b| b.name == f.name));
            })
        });
        let other = match &reduced {
            Some(Ok(program)) => program,
            _ => *other,
        };
        if !compatible(base, other) {
            ids.push(None);
            continue;
        }
        id += 1;
        ids.push(Some(id));
        for (a, b) in base.grammars.iter().zip(&other.grammars) {
            if a != b {
                alts.grammars
                    .entry(a.name.clone())
                    .or_default()
                    .push((id, b.clone()));
            }
        }
        for (a, b) in base.fns.iter().zip(&other.fns) {
            if a != b {
                alts.functions
                    .entry(a.name.clone())
                    .or_default()
                    .push((id, b.clone()));
            }
        }
        for (a, b) in base.machines.iter().zip(&other.machines) {
            for (i, (r, s)) in a.rules.iter().zip(&b.rules).enumerate() {
                if r != s {
                    alts.rules
                        .entry((a.name.clone(), i))
                        .or_default()
                        .push((id, s.clone()));
                }
            }
        }
    }
    if id == 0 {
        return None;
    }
    let mut ctx = TypeCtx::from_core(base);
    ctx.alternatives = Some(Box::new(alts));
    let mut out = String::new();
    emit_lib_rs_world1(&mut out, base, &ctx, "pub ");
    export_constants(&mut out, base);
    Some((out, ids))
}

pub(super) fn emit_grammar(
    out: &mut String,
    base: &CoreGrammar,
    variants: &[(usize, CoreGrammar)],
    ctx: &TypeCtx,
) {
    let name = &base.name;
    let ast = &base.ast_ty;
    let operations: [(&str, &str, &str); 7] = [
        ("lex", "String", "Vec<String>"),
        ("parse", "Vec<String>", &format!("Option<{ast}>")),
        ("parse_str", "String", &format!("Option<{ast}>")),
        ("parse_cst", "String", &format!("Option<Cst<{ast}>>")),
        ("unparse_cst", &format!("Cst<{ast}>"), "String"),
        ("unparse", ast, "String"),
        ("highlight", "Vec<String>", "Vec<(String, String)>"),
    ];
    // Separate modules let rustc partition large LR tables across codegen units.
    for (id, grammar) in std::iter::once((0, base)).chain(variants.iter().map(|(id, g)| (*id, g))) {
        let _ = writeln!(out, "mod __mutant_{id}_{name} {{ use super::*;");
        super::emit_grammar_native(out, grammar, ctx);
        for (op, input, output) in operations {
            let _ = writeln!(
                out,
                "pub(super) fn {op}(arg: {input}) -> Result<{output}, &'static str> {{ __kayo_fn_{name}_{op}(arg) }}"
            );
        }
        out.push_str("}\n");
    }
    for (op, input, output) in operations {
        let _ = writeln!(
            out,
            "fn __kayo_fn_{name}_{op}(arg: {input}) -> Result<{output}, &'static str> {{ match MUTANT_ID.get() {{"
        );
        for (id, _) in variants {
            let _ = writeln!(out, "{id} => __mutant_{id}_{name}::{op}(arg),");
        }
        let _ = writeln!(out, "_ => __mutant_0_{name}::{op}(arg), }} }}");
    }
    super::grammar::emit_wrappers(out, base);
}
