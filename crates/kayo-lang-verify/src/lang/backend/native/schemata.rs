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
        other_type_refs: _,
        fn_effects: _,
        fn_recursion: _,
        cov_site_digest: _,
        origins: _,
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
        other_type_refs: _,
        fn_effects: _,
        fn_recursion: _,
        cov_site_digest: _,
        origins: _,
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
                generic_params: a_tp,
                is_transparent: a_transparent,
                is_partial: a_partial,
                decreases: a_dec,
                decreases_owner: a_owner,
                requires: _,
                params: a_params,
                ret_ty: a_ret,
                body: _,
                type_refs: _,
            } = a;
            let FnDecl {
                name: b_name,
                origin: b_origin,
                generic_params: b_tp,
                is_transparent: b_transparent,
                is_partial: b_partial,
                decreases: b_dec,
                decreases_owner: b_owner,
                requires: _,
                params: b_params,
                ret_ty: b_ret,
                body: _,
                type_refs: _,
            } = b;
            a_name == b_name
                && a_origin == b_origin
                && a_owner == b_owner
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
                template: a_template,
                generic_params: a_generic_params,
                ifaces: a_ifaces,
                hooks: a_hooks,
                emits: a_emits,
                tapes: a_tapes,
                states: a_states,
                rules: a_rules,
                type_refs: _,
            } = a;
            let CoreMachine {
                name: b_name,
                template: b_template,
                generic_params: b_generic_params,
                ifaces: b_ifaces,
                hooks: b_hooks,
                emits: b_emits,
                tapes: b_tapes,
                states: b_states,
                rules: b_rules,
                type_refs: _,
            } = b;
            a_name == b_name
                && a_template == b_template
                && a_generic_params == b_generic_params
                && a_ifaces == b_ifaces
                && a_hooks == b_hooks
                && a_emits == b_emits
                && a_tapes == b_tapes
                && a_states == b_states
                && a_rules.len() == b_rules.len()
                && a_rules.iter().zip(b_rules).all(|(r, s)| {
                    let RuleDecl {
                        name: r_name,
                        inputs: _,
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

/// Declarations in which one mergeable mutant differs from the baseline.
#[derive(Debug, Default)]
pub(crate) struct MutantDelta {
    grammars: Vec<(String, CoreGrammar)>,
    functions: Vec<(String, FnDecl)>,
    rules: Vec<((String, usize), RuleDecl)>,
}

/// Extracts the changed declarations of `other`, or `None` when it cannot share the binary.
pub(crate) fn mutant_delta(base: &CoreProgram, other: &CoreProgram) -> Option<MutantDelta> {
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
        _ => other,
    };
    if !compatible(base, other) {
        return None;
    }
    let mut delta = MutantDelta::default();
    for (a, b) in base.grammars.iter().zip(&other.grammars) {
        if a != b {
            delta.grammars.push((a.name.clone(), b.clone()));
        }
    }
    for (a, b) in base.fns.iter().zip(&other.fns) {
        if a != b {
            delta.functions.push((a.name.clone(), b.clone()));
        }
    }
    for (a, b) in base.machines.iter().zip(&other.machines) {
        for (i, (r, s)) in a.rules.iter().zip(&b.rules).enumerate() {
            if r != s {
                delta.rules.push(((a.name.clone(), i), s.clone()));
            }
        }
    }
    Some(delta)
}

/// Alternatives accumulated one mutant at a time.
#[derive(Debug, Default)]
pub(crate) struct AlternativeSet {
    alternatives: Alternatives,
    ids: Vec<Option<usize>>,
    assigned: usize,
}

impl AlternativeSet {
    /// Merges `delta` under the next dispatch ID and maps `mutant_index` to it.
    pub(crate) fn push(&mut self, mutant_index: usize, delta: Option<MutantDelta>) {
        if self.ids.len() <= mutant_index {
            self.ids.resize(mutant_index + 1, None);
        }
        let Some(delta) = delta else { return };
        self.assigned += 1;
        let id = self.assigned;
        self.ids[mutant_index] = Some(id);
        let alts = &mut self.alternatives;
        for (name, grammar) in delta.grammars {
            alts.grammars.entry(name).or_default().push((id, grammar));
        }
        for (name, function) in delta.functions {
            alts.functions.entry(name).or_default().push((id, function));
        }
        for (key, rule) in delta.rules {
            alts.rules.entry(key).or_default().push((id, rule));
        }
    }

    /// Number of dispatch IDs assigned so far.
    pub(crate) const fn assigned(&self) -> usize {
        self.assigned
    }

    /// Emits the merged library and the mutant-index-to-ID map; `None` without any alternative.
    pub(crate) fn emit(self, base: &CoreProgram) -> Option<(String, Vec<Option<usize>>)> {
        if self.assigned == 0 {
            return None;
        }
        let mut ctx = native_types(base);
        ctx.alternatives = Some(Box::new(self.alternatives));
        let mut out = String::new();
        emit_lib_rs_world1(&mut out, base, &base.semantic_digest, &ctx, "pub ");
        export_constants(&mut out, base);
        Some((out, self.ids))
    }
}

pub(super) fn emit_grammar(
    out: &mut String,
    base: &CoreGrammar,
    variants: &[(usize, CoreGrammar)],
    ctx: &TypeCtx,
) {
    let name = &base.name;
    let ast = super::grammar::grammar_ast_rust_type(&base.ast_ty, ctx);
    let operations: [(&str, &str, &str); 8] = [
        ("lex", "String", "Vec<String>"),
        ("parse", "Vec<String>", &format!("Option<{ast}>")),
        ("parse_str", "String", &format!("Option<{ast}>")),
        ("parse_cst", "String", &format!("Option<Cst<{ast}>>")),
        ("parse_arena", "String", "Result<SyntaxArena, String>"),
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
    super::grammar::emit_wrappers(out, base, ctx);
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

        let mut set = AlternativeSet::default();
        set.push(0, mutant_delta(&base, &ddg_mut));
        set.push(1, mutant_delta(&base, &tier_a_mut));
        let (code, ids) = set.emit(&base).expect("tier_a_mut compatible");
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

    #[test]
    fn const_nat_minimum_separates_mutants() {
        use crate::lang::core_ir::CoreGenericParam;

        let base = elaborate_str(
            "struct Tag<T> { x: Int }\nenum Opt<T> { One(Int) }\nfn f<T>(x: Int) -> Int { x }",
        )
        .expect("base");
        let nat = |min| {
            vec![CoreGenericParam::ConstNat {
                name: "T".into(),
                min,
            }]
        };
        for slot in 0..3 {
            let with = |params: Vec<CoreGenericParam>| {
                base.try_reseal(|data| match slot {
                    0 => data.fns[0].generic_params = params,
                    1 => data.structs[0].generic_params = params,
                    _ => data.enums[0].generic_params = params,
                })
                .expect("reseal")
            };
            let one = with(nat(1));
            assert!(compatible(&one, &with(nat(1))));
            assert!(!compatible(&one, &with(nat(2))));
            assert!(!compatible(
                &one,
                &with(vec![CoreGenericParam::unbounded("T".into())])
            ));
        }
    }
}
