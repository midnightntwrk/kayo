//! Only the mutation driver supplies alternatives. All calls, including recursion,
//! dispatch in the same worker-local campaign.
use super::{CoreProgram, FnDecl, TypeCtx, emit_lib_rs_world1, export_constants, native_types};
use crate::lang::core_ir::{CoreGrammar, RuleDecl};
use std::collections::BTreeMap;
use std::fmt::Write as _;

#[derive(Clone, Debug, Default)]
pub(super) struct Alternatives {
    pub grammars: BTreeMap<String, Vec<(usize, CoreGrammar)>>,
    pub functions: BTreeMap<String, Vec<(usize, FnDecl)>>,
    pub rules: BTreeMap<(String, usize), Vec<(usize, RuleDecl)>>,
}

/// Exhaustively checks whether `other` can share a single compiled `MutantSchemata` binary with
/// `base`. Destructures every field of `CoreProgramData`, `FnDecl`, `CoreMachine`, and `RuleDecl`
/// without `..` (and delegates to [`CoreGrammar::schemata_compatible`]) so adding a new IR field
/// fails to compile until explicitly classified.
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive field-by-field destructuring of CoreProgramData/FnDecl/CoreMachine/RuleDecl without wildcards"
)]
fn compatible(base: &CoreProgram, other: &CoreProgram) -> bool {
    use crate::lang::core_ir::{CoreMachine, CoreProgramData};

    let CoreProgramData {
        smt: _,
        semantic_digest: _,
        structs: b_structs,
        enums: b_enums,
        consts: b_consts,
        hooks: b_hooks,
        abis: b_abis,
        fns: b_fns,
        mappings: b_mappings,
        grammars: b_grammars,
        machines: b_machines,
        laws: b_laws,
        law_groups: b_law_groups,
        use_law_groups: b_use_law_groups,
        relations: b_relations,
        refinements: b_refinements,
        queries: b_queries,
        tests: b_tests,
        tape_groups: _,
        overlaps: _,
        modules: _,
        decl_modules: _,
        pub_decls: _,
        fn_effects: _,
        fn_recursion: _,
        cov_site_digest: _,
    } = &**base;
    let CoreProgramData {
        smt: _,
        semantic_digest: _,
        structs: o_structs,
        enums: o_enums,
        consts: o_consts,
        hooks: o_hooks,
        abis: o_abis,
        fns: o_fns,
        mappings: o_mappings,
        grammars: o_grammars,
        machines: o_machines,
        laws: o_laws,
        law_groups: o_law_groups,
        use_law_groups: o_use_law_groups,
        relations: o_relations,
        refinements: o_refinements,
        queries: o_queries,
        tests: o_tests,
        tape_groups: _,
        overlaps: _,
        modules: _,
        decl_modules: _,
        pub_decls: _,
        fn_effects: _,
        fn_recursion: _,
        cov_site_digest: _,
    } = &**other;

    b_structs == o_structs
        && b_enums == o_enums
        && b_consts == o_consts
        && b_hooks == o_hooks
        && b_queries == o_queries
        && b_tests == o_tests
        && b_laws == o_laws
        && b_abis == o_abis
        && b_law_groups == o_law_groups
        && b_use_law_groups == o_use_law_groups
        && b_relations == o_relations
        && b_refinements == o_refinements
        && b_mappings == o_mappings
        && b_grammars.len() == o_grammars.len()
        && b_grammars
            .iter()
            .zip(o_grammars)
            .all(|(a, b)| a.schemata_compatible(b))
        && b_fns.len() == o_fns.len()
        && b_fns.iter().zip(o_fns).all(|(a, b)| {
            let FnDecl {
                name: a_name,
                origin: a_origin,
                type_params: a_tp,
                is_transparent: a_transparent,
                is_partial: a_partial,
                decreases: a_dec,
                requires: _,
                params: a_params,
                ret_ty: a_ret,
                body: _,
            } = a;
            let FnDecl {
                name: b_name,
                origin: b_origin,
                type_params: b_tp,
                is_transparent: b_transparent,
                is_partial: b_partial,
                decreases: b_dec,
                requires: _,
                params: b_params,
                ret_ty: b_ret,
                body: _,
            } = b;
            a_name == b_name
                && a_origin == b_origin
                && a_params == b_params
                && a_ret == b_ret
                && a_tp == b_tp
                && a_partial == b_partial
                && a_transparent == b_transparent
                && a_dec.is_some() == b_dec.is_some()
        })
        && b_machines.len() == o_machines.len()
        && b_machines.iter().zip(o_machines).all(|(a, b)| {
            let CoreMachine {
                name: a_name,
                generic_params: a_generic_params,
                abi: a_abi,
                hooks: a_hooks,
                refines: a_refines,
                emits: a_emits,
                tapes: a_tapes,
                states: a_states,
                rules: a_rules,
            } = a;
            let CoreMachine {
                name: b_name,
                generic_params: b_generic_params,
                abi: b_abi,
                hooks: b_hooks,
                refines: b_refines,
                emits: b_emits,
                tapes: b_tapes,
                states: b_states,
                rules: b_rules,
            } = b;
            a_name == b_name
                && a_generic_params == b_generic_params
                && a_abi == b_abi
                && a_hooks == b_hooks
                && a_refines == b_refines
                && a_emits == b_emits
                && a_tapes == b_tapes
                && a_states == b_states
                && a_rules.len() == b_rules.len()
                && a_rules.iter().zip(b_rules).all(|(r, s)| {
                    let RuleDecl {
                        name: r_name,
                        inputs: _,
                        is_override: _,
                        has_input_parens: r_parens,
                        input: r_in,
                        extra_inputs: r_extra,
                        state_trans: _,
                        ret_ty: r_ret,
                        diffs: _,
                        where_clauses: _,
                        ret_expr: _,
                        else_of: _,
                    } = r;
                    let RuleDecl {
                        name: s_name,
                        inputs: _,
                        is_override: _,
                        has_input_parens: s_parens,
                        input: s_in,
                        extra_inputs: s_extra,
                        state_trans: _,
                        ret_ty: s_ret,
                        diffs: _,
                        where_clauses: _,
                        ret_expr: _,
                        else_of: _,
                    } = s;
                    r_name == s_name
                        && r_in == s_in
                        && r_extra == s_extra
                        && r_parens == s_parens
                        && r_ret == s_ret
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
    let mut ctx = native_types(base);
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
    let ast = super::grammar::grammar_ast_rust_type(&base.ast_ty);
    let operations: [(&str, &str, &str); 7] = [
        ("lex", "String", "Vec<String>"),
        ("parse", "Vec<String>", &format!("Option<{ast}>")),
        ("parse_str", "String", &format!("Option<{ast}>")),
        ("parse_cst", "String", &format!("Option<Cst<{ast}>>")),
        ("unparse_cst", &format!("Cst<{ast}>"), "String"),
        ("unparse", &ast, "String"),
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::elaborate_spec as elaborate_str;

    #[test]
    fn schemata_rejects_data_dependent_grammar_mutant_and_maps_primitive_ast_ty() {
        let base_src = r#"
tokens Lex {
    #[skip]
    Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar NumG: Lex <-> Int {
    Num(n) <-> n;
}
fn run(s: Str) -> Option<Int> { NumG_parse_str(s) }
"#;
        let ddg_mut_src = r#"
tokens Lex {
    #[skip]
    Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar NumG: Lex <-> Int {
    Num(n) <-> n where { requires n > 0; };
}
fn run(s: Str) -> Option<Int> { NumG_parse_str(s) }
"#;
        let tier_a_mut_src = r#"
tokens Lex {
    #[skip]
    Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar NumG: Lex <-> Int {
    "+" Num(n) <-> n;
}
fn run(s: Str) -> Option<Int> { NumG_parse_str(s) }
"#;
        let base = elaborate_str(base_src).expect("base");
        let ddg_mut = elaborate_str(ddg_mut_src).expect("ddg_mut");
        let tier_a_mut = elaborate_str(tier_a_mut_src).expect("tier_a_mut");

        let (code, ids) = emit(&base, &[&ddg_mut, &tier_a_mut]).expect("tier_a_mut compatible");
        assert_eq!(
            ids[0], None,
            "data-dependent mutant grammar must be rejected by schemata::compatible"
        );
        assert!(
            ids[1].is_some(),
            "Tier-A primitive-AST grammar mutant must be accepted by schemata"
        );
        assert!(
            code.contains("Option<KayoInt>") && !code.contains("Option<Int>"),
            "emit_grammar must map primitive ast_ty `Int` to `KayoInt`:\n{code}"
        );
    }
}
