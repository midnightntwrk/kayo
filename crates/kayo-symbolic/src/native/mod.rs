//! Native compact symbolic term kernel: epoch-tagged interned symbols, 48-byte `TermData`
//! with single-pass bitfield attribute synthesis, DAG-safe predicates, and unified streaming
//! `KoreSink` externalization.

pub mod arena;
pub mod collections;
pub mod confluence;
pub mod definedness;
pub mod externalize;
pub(crate) mod hooks_eval;
pub(crate) mod hooks_extra;
pub mod index;
pub mod json_builtin;
pub mod matcher;
pub mod native_engine;
pub mod patch;
pub mod predicate;
pub mod prune;
pub mod rewrite;
pub mod simplify;
pub mod smt;
#[cfg(not(target_arch = "wasm32"))]
pub mod smt_subprocess;
pub mod symbol;
pub mod term;
pub mod tls;
pub mod vm;

pub use arena::{TermArena, TermId};
pub use collections::{PersistentMap, PersistentSet};
pub use externalize::{
    AstKoreSink, ExternalizeError, KorePatternEvent, KoreSink, TextKoreSink, externalize_predicate,
    externalize_state, externalize_term, predicate_to_kore_pattern, predicate_to_kore_string,
    state_to_kore_pattern, state_to_kore_string, term_to_kore_pattern, term_to_kore_string,
};
pub use native_engine::{
    StreamingRunMeta, TextRunOutcome, overlay_kore_definition_rules,
};
pub use predicate::{PatternState, Predicate, PredicateData, PredicateKind};
pub use prune::{CachedNormalFormHit, summarize_rule_overlay_by_name};
pub use smt::{GuardDecision, QueryPolarity};
#[cfg(not(target_arch = "wasm32"))]
pub use smt_subprocess::{
    EncodedSmt2, ResolvedZ3, SmtSolverBinary, SubprocessSmtConfig, SubprocessSmtFactory,
    SubprocessSmtSession, encode_predicate_smt2, encode_predicate_smt2_with_table, encode_term_smt2,
    encode_term_smt2_with_table, resolved_z3,
};
pub use symbol::{
    CollectionSymbols, DefinitionEpoch, SortData, SortId, SortRef, Symbol, SymbolData, SymbolFlags,
    SymbolId, SymbolTable,
};
pub use term::{Term, TermData, TermFlags, TermKind};
pub use vm::{RuleProgram, VmExec};

#[cfg(test)]
mod tests {
    use std::mem::size_of;
    use std::ops::ControlFlow;
    use std::time::{Duration, Instant};

    use kayo_hooks::{SmallInt, lookup_hook};
    use kayo_kore::{parse_pattern, print_pattern};

    use crate::native::{
        AstKoreSink, CollectionSymbols, DefinitionEpoch, PatternState, Predicate, PredicateData,
        SortId, SymbolFlags, SymbolTable, Term, TermData, TermFlags, TextKoreSink,
        externalize_predicate, externalize_state, externalize_term,
    };

    fn assert_kore_sink_parity_term(term: &Term, table: &SymbolTable) -> String {
        let mut ast_sink = AstKoreSink::new();
        externalize_term(term, table, &mut ast_sink).expect("AST sink externalizes term");
        let pattern = ast_sink.finish().expect("AST sink yields pattern");

        let mut printed_from_ast = String::new();
        print_pattern(&pattern, &mut printed_from_ast).expect("KORE printer formats pattern");

        let mut text_sink = TextKoreSink::new(String::new());
        externalize_term(term, table, &mut text_sink).expect("text sink externalizes term");
        let streamed_text = text_sink.finish().expect("text sink finishes cleanly");

        assert_eq!(printed_from_ast, streamed_text);
        let reparsed = parse_pattern(&streamed_text).expect("streamed KORE text reparses");
        assert_eq!(pattern, reparsed);
        streamed_text
    }

    fn assert_kore_sink_parity_predicate(
        predicate: &Predicate,
        result_sort: SortId,
        table: &SymbolTable,
    ) -> String {
        let mut ast_sink = AstKoreSink::new();
        externalize_predicate(predicate, result_sort, table, &mut ast_sink)
            .expect("AST sink externalizes predicate");
        let pattern = ast_sink.finish().expect("AST sink yields predicate pattern");

        let mut printed_from_ast = String::new();
        print_pattern(&pattern, &mut printed_from_ast).expect("KORE printer formats predicate");

        let mut text_sink = TextKoreSink::new(String::new());
        externalize_predicate(predicate, result_sort, table, &mut text_sink)
            .expect("text sink externalizes predicate");
        let streamed_text = text_sink.finish().expect("text sink finishes cleanly");

        assert_eq!(printed_from_ast, streamed_text);
        let reparsed = parse_pattern(&streamed_text).expect("streamed predicate reparses");
        assert_eq!(pattern, reparsed);
        streamed_text
    }

    fn assert_kore_sink_parity_state(state: &PatternState, table: &SymbolTable) -> String {
        let mut ast_sink = AstKoreSink::new();
        externalize_state(state, table, &mut ast_sink).expect("AST sink externalizes state");
        let pattern = ast_sink.finish().expect("AST sink yields state pattern");

        let mut printed_from_ast = String::new();
        print_pattern(&pattern, &mut printed_from_ast).expect("KORE printer formats state");

        let mut text_sink = TextKoreSink::new(String::new());
        externalize_state(state, table, &mut text_sink).expect("text sink externalizes state");
        let streamed_text = text_sink.finish().expect("text sink finishes cleanly");

        assert_eq!(printed_from_ast, streamed_text);
        let reparsed = parse_pattern(&streamed_text).expect("streamed state reparses");
        assert_eq!(pattern, reparsed);
        streamed_text
    }

    #[test]
    fn compact_term_and_predicate_sizes_stay_within_cache_line_budget() {
        assert!(size_of::<TermData>() <= 96);
        assert!(size_of::<PredicateData>() <= 48);
        assert_eq!(size_of::<Term>(), size_of::<usize>());
        assert_eq!(size_of::<Predicate>(), size_of::<usize>());
    }

    #[test]
    fn single_pass_bitfield_synthesis_tracks_applications_and_variables() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(1));
        let sort_int = table.intern_sort("SortInt").id();
        let int_add_hook = lookup_hook("INT.add").expect("INT.add hook is registered").id;

        let ctor = table.intern_symbol(
            "pair",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let overloaded_ctor = table.intern_symbol(
            "ovPair",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::CONSTRUCTOR | SymbolFlags::OVERLOADED,
            None,
        );
        let partial_fn = table.intern_symbol(
            "divInt",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::FUNCTION,
            None,
        );
        let total_fn = table.intern_symbol(
            "addInt",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(int_add_hook),
        );
        assert!(total_fn.is_hooked());
        assert_eq!(total_fn.hook(), Some(int_add_hook));

        let one = Term::int_literal(sort_int, 1_i64);
        let two = Term::int_literal(sort_int, 2_i64);
        assert!(one.is_ground());
        assert!(one.is_constructor_like());
        assert!(one.is_evaluated());
        assert!(one.is_ceil_free());
        assert!(!one.contains_overloaded());
        assert!(!one.is_symbolic_variable());
        assert!(!one.has_builtin_collection());

        let elem_var = Term::element_variable(0, sort_int);
        assert!(!elem_var.is_ground());
        assert!(!elem_var.is_constructor_like());
        assert!(elem_var.is_evaluated());
        assert!(elem_var.is_ceil_free());
        assert!(elem_var.is_symbolic_variable());

        let set_var = Term::set_variable(1, sort_int);
        assert!(!set_var.is_ground());
        assert!(!set_var.is_ceil_free());
        assert!(set_var.is_symbolic_variable());

        let ground_ctor = Term::application(ctor.clone(), [one.clone(), two.clone()]);
        assert!(ground_ctor.is_ground());
        assert!(ground_ctor.is_constructor_like());
        assert!(ground_ctor.is_evaluated());
        assert!(ground_ctor.is_ceil_free());

        let symbolic_ctor = Term::application(ctor.clone(), [elem_var, two.clone()]);
        assert!(!symbolic_ctor.is_ground());
        assert!(!symbolic_ctor.is_constructor_like());
        assert!(symbolic_ctor.is_evaluated());
        assert!(symbolic_ctor.is_ceil_free());

        let ov_inner = Term::application(overloaded_ctor, [one.clone(), two.clone()]);
        assert!(ov_inner.contains_overloaded());
        assert!(!ov_inner.is_evaluated());
        let ov_outer = Term::application(ctor, [ov_inner, one.clone()]);
        assert!(ov_outer.contains_overloaded());
        assert!(ov_outer.is_ground());
        assert!(ov_outer.is_constructor_like());

        let partial_call = Term::application(partial_fn, [one.clone(), two.clone()]);
        assert!(partial_call.is_ground());
        assert!(!partial_call.is_constructor_like());
        assert!(!partial_call.is_evaluated());
        assert!(!partial_call.is_ceil_free());

        let marked_eval = partial_call.with_evaluated();
        assert!(marked_eval.is_evaluated());
        assert!(marked_eval.flags().contains(TermFlags::IS_GROUND));
        assert!(!marked_eval.is_ceil_free());

        let total_call = Term::application(total_fn, [one, two]);
        assert!(total_call.is_ground());
        assert!(!total_call.is_constructor_like());
        assert!(!total_call.is_evaluated());
        assert!(total_call.is_ceil_free());
    }

    #[test]
    fn single_pass_bitfield_synthesis_tracks_collections_injections_and_bottom() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(1));
        let sort_int = table.intern_sort("SortInt").id();
        let sort_kitem = table.intern_sort("SortKItem").id();
        let sort_list = table.intern_sort("SortList").id();
        let sort_set = table.intern_sort("SortSet").id();
        let sort_map = table.intern_sort("SortMap").id();

        let one = Term::int_literal(sort_int, 1_i64);
        let two = Term::int_literal(sort_int, 2_i64);
        let elem_var = Term::element_variable(0, sort_int);

        let list = Term::builtin_list(sort_list, [one.clone(), two.clone()]);
        assert!(list.is_ground());
        assert!(list.is_constructor_like());
        assert!(list.is_ceil_free());
        assert!(list.has_builtin_collection());

        let wrapped_list = Term::injection(sort_list, sort_kitem, list);
        assert!(wrapped_list.has_builtin_collection());
        assert!(wrapped_list.is_constructor_like());
        assert!(wrapped_list.is_evaluated());

        let nested_inj = Term::injection(sort_kitem, sort_kitem, wrapped_list);
        assert!(!nested_inj.is_evaluated());

        let single_set = Term::builtin_set(sort_set, [one.clone()]);
        assert!(single_set.is_ceil_free());
        assert!(single_set.has_builtin_collection());
        let pair_set = Term::builtin_set(sort_set, [one.clone(), two.clone()]);
        assert!(!pair_set.is_ceil_free());

        let single_map = Term::builtin_map(sort_map, [(one.clone(), two.clone())]);
        assert!(single_map.is_ceil_free());
        let pair_map = Term::builtin_map(sort_map, [(one, two.clone()), (two, elem_var)]);
        assert!(!pair_map.is_ground());
        assert!(!pair_map.is_ceil_free());
        assert!(pair_map.has_builtin_collection());

        let bottom = Term::bottom(sort_int);
        assert!(bottom.is_ground());
        assert!(!bottom.is_constructor_like());
        assert!(!bottom.is_ceil_free());
    }

    #[test]
    fn depth_40_diamond_dag_equality_and_traversal_stay_linear() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(1));
        let sort_int = table.intern_sort("SortInt").id();
        let node_sym = table.intern_symbol(
            "join",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::CONSTRUCTOR,
            None,
        );

        let build_term_diamond = |leaf: Term| {
            let mut current = leaf;
            for _ in 0..40 {
                current = Term::application(node_sym.clone(), [current.clone(), current]);
            }
            current
        };

        let diamond_a = build_term_diamond(Term::int_literal(sort_int, 7_i64));
        let diamond_b = build_term_diamond(Term::int_literal(sort_int, 7_i64));
        let diamond_c = build_term_diamond(Term::int_literal(sort_int, 8_i64));

        let started = Instant::now();
        assert_eq!(diamond_a, diamond_a);
        assert!(diamond_a.ptr_eq(&diamond_a));
        assert_eq!(diamond_a, diamond_b);
        assert!(!diamond_a.ptr_eq(&diamond_b));
        assert_ne!(diamond_a, diamond_c);

        let mut visited_nodes = 0_usize;
        let flow = diamond_a.visit_terms(&mut |_| {
            visited_nodes += 1;
            ControlFlow::Continue(())
        });
        assert_eq!(flow, ControlFlow::Continue(()));
        assert_eq!(visited_nodes, 41);

        let mut visited_apps = 0_usize;
        let sym_flow = diamond_a.visit_symbols(&mut |sym| {
            assert_eq!(sym, &node_sym);
            visited_apps += 1;
            ControlFlow::Continue(())
        });
        assert_eq!(sym_flow, ControlFlow::Continue(()));
        assert_eq!(visited_apps, 40);

        let build_pred_diamond = |base: Predicate| {
            let mut current = base;
            for _ in 0..40 {
                current = Predicate::and([current.clone(), current]);
            }
            current
        };

        let pred_a = build_pred_diamond(Predicate::ceil(diamond_a.clone()));
        let pred_b = build_pred_diamond(Predicate::ceil(diamond_b));
        let pred_c = build_pred_diamond(Predicate::ceil(diamond_c));

        assert_eq!(pred_a, pred_a);
        assert_eq!(pred_a, pred_b);
        assert_ne!(pred_a, pred_c);

        let mut visited_preds = 0_usize;
        let _ = pred_a.visit_predicates(&mut |_| {
            visited_preds += 1;
            ControlFlow::Continue(())
        });
        assert_eq!(visited_preds, 41);

        assert!(
            started.elapsed() < Duration::from_millis(50),
            "diamond DAG equality and traversal exceeded linear time budget"
        );
    }

    #[test]
    fn deep_50k_unshared_term_and_predicate_chains_drop_without_stack_overflow() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(1));
        let sort_int = table.intern_sort("SortInt").id();
        let succ = table.intern_symbol(
            "succ",
            &[sort_int],
            sort_int,
            SymbolFlags::CONSTRUCTOR,
            None,
        );

        let mut term = Term::int_literal(sort_int, 0_i64);
        for _ in 0..50_000 {
            term = Term::application(succ.clone(), [term]);
        }
        assert!(term.is_ground());
        drop(term);

        let mut pred = Predicate::truth();
        for _ in 0..50_000 {
            pred = Predicate::not(pred);
        }
        assert!(!pred.is_true());
        drop(pred);
    }

    fn build_parity_symbol_table() -> (SymbolTable, [SortId; 9]) {
        let mut table = SymbolTable::new(DefinitionEpoch::new(1));
        let sort_bool = table.intern_sort("SortBool").id();
        let sort_int = table.intern_sort("SortInt").id();
        let sort_string = table.intern_sort("SortString").id();
        let sort_bytes = table.intern_sort("SortBytes").id();
        let sort_kitem = table.intern_sort("SortKItem").id();
        let sort_list = table.intern_sort("SortList").id();
        let sort_set = table.intern_sort("SortSet").id();
        let sort_map = table.intern_sort("SortMap").id();
        let sort_box_int = table
            .intern_parameterized_sort("SortBox", &[sort_int])
            .expect("parameterized sort interns")
            .id();

        table.register_variable_name(0, "X");
        table.register_variable_name(1, "SetY");
        table.register_collection_symbols(sort_list, CollectionSymbols::default_list());
        table.register_collection_symbols(sort_set, CollectionSymbols::default_set());
        table.register_collection_symbols(sort_map, CollectionSymbols::default_map());

        (
            table,
            [
                sort_bool,
                sort_int,
                sort_string,
                sort_bytes,
                sort_kitem,
                sort_list,
                sort_set,
                sort_map,
                sort_box_int,
            ],
        )
    }

    #[test]
    fn kore_sink_term_ast_and_text_streams_match_byte_for_byte() {
        let (
            mut table,
            [
                sort_bool,
                sort_int,
                sort_string,
                sort_bytes,
                sort_kitem,
                sort_list,
                sort_set,
                sort_map,
                sort_box_int,
            ],
        ) = build_parity_symbol_table();

        let wrap = table.intern_polymorphic_symbol(
            "wrap",
            &[sort_int, sort_box_int],
            &[sort_kitem, sort_kitem],
            sort_kitem,
            SymbolFlags::CONSTRUCTOR,
            None,
        );

        let big_int = SmallInt::parse_radix("123456789012345678901234567890", 10)
            .expect("big integer parses");

        let sample_terms = [
            Term::element_variable(0, sort_int),
            Term::set_variable(1, sort_kitem),
            Term::element_variable(7, sort_int),
            Term::bool_literal(sort_bool, true),
            Term::int_literal(sort_int, -42_i64),
            Term::int_literal(sort_int, big_int),
            Term::string_literal(sort_string, "hello\n\"world\"\\\u{00e9}"),
            Term::bytes_literal(sort_bytes, vec![0x41_u8, 0xc4_u8, 0x80_u8, 0x00_u8]),
            Term::domain_value(sort_box_int, "custom-dv"),
            Term::bottom(sort_kitem),
            Term::injection(sort_int, sort_kitem, Term::int_literal(sort_int, 9_i64)),
            Term::builtin_list(sort_list, []),
            Term::builtin_list(sort_list, [Term::int_literal(sort_int, 1_i64)]),
            Term::builtin_list(
                sort_list,
                [
                    Term::int_literal(sort_int, 1_i64),
                    Term::int_literal(sort_int, 2_i64),
                    Term::int_literal(sort_int, 3_i64),
                ],
            ),
            Term::builtin_set(sort_set, []),
            Term::builtin_set(
                sort_set,
                [
                    Term::int_literal(sort_int, 10_i64),
                    Term::int_literal(sort_int, 20_i64),
                ],
            ),
            Term::builtin_map(sort_map, []),
            Term::builtin_map(
                sort_map,
                [
                    (
                        Term::int_literal(sort_int, 1_i64),
                        Term::string_literal(sort_string, "a"),
                    ),
                    (
                        Term::int_literal(sort_int, 2_i64),
                        Term::string_literal(sort_string, "b"),
                    ),
                ],
            ),
            Term::application(
                wrap,
                [
                    Term::injection(sort_int, sort_kitem, Term::element_variable(0, sort_int)),
                    Term::injection(
                        sort_bool,
                        sort_kitem,
                        Term::bool_literal(sort_bool, false),
                    ),
                ],
            ),
        ];

        for term in &sample_terms {
            let _ = assert_kore_sink_parity_term(term, &table);
        }
    }

    #[test]
    fn kore_sink_predicate_and_state_streams_match_byte_for_byte() {
        let (table, [_, sort_int, _, _, sort_kitem, _, _, _, _]) = build_parity_symbol_table();

        let x = Term::element_variable(0, sort_int);
        let one = Term::int_literal(sort_int, 1_i64);
        let eq = Predicate::equals(x.clone(), one.clone());
        let ceil = Predicate::ceil(x.clone());
        let mem = Predicate::membership(x.clone(), one.clone());
        let complex_pred = Predicate::exists(
            0,
            sort_int,
            Predicate::implies(
                Predicate::and([eq.clone(), ceil]),
                Predicate::or([Predicate::not(mem), Predicate::falsity(), Predicate::truth()]),
            ),
        );

        let _ = assert_kore_sink_parity_predicate(&complex_pred, sort_kitem, &table);
        let _ = assert_kore_sink_parity_predicate(&Predicate::and([]), sort_kitem, &table);
        let _ = assert_kore_sink_parity_predicate(&Predicate::or([]), sort_kitem, &table);

        let unconstrained = PatternState::from_term(one.clone());
        let unconstrained_text = assert_kore_sink_parity_state(&unconstrained, &table);
        assert_eq!(unconstrained_text, r#"\dv{SortInt{}}("1")"#);

        let constrained = PatternState::new(
            Term::injection(sort_int, sort_kitem, x),
            eq,
            vec![(0, one)],
        );
        let constrained_text = assert_kore_sink_parity_state(&constrained, &table);
        assert!(constrained_text.starts_with(r"\and{SortKItem{}}("));
    }

    #[test]
    fn definition_epoch_isolates_sorts_symbols_and_terms_across_tables() {
        let mut baseline = SymbolTable::new(DefinitionEpoch::new(10));
        let mut mutant = SymbolTable::new(DefinitionEpoch::new(11));

        let base_int = baseline.intern_sort("SortInt");
        let base_int_again = baseline.intern_sort("SortInt");
        let mut_int = mutant.intern_sort("SortInt");

        assert_eq!(base_int.id(), mut_int.id());
        assert_eq!(base_int, base_int_again);
        assert_ne!(base_int, mut_int);

        let base_f = baseline.intern_symbol(
            "f",
            &[base_int.id()],
            base_int.id(),
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let base_f_again = baseline.intern_symbol(
            "f",
            &[base_int.id()],
            base_int.id(),
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let mut_f = mutant.intern_symbol(
            "f",
            &[mut_int.id()],
            mut_int.id(),
            SymbolFlags::CONSTRUCTOR,
            None,
        );

        assert_eq!(base_f.id(), mut_f.id());
        assert_eq!(base_f, base_f_again);
        assert_ne!(base_f, mut_f);

        let base_app = Term::application(base_f, [Term::int_literal(base_int.id(), 1_i64)]);
        let mut_app = Term::application(mut_f, [Term::int_literal(mut_int.id(), 1_i64)]);
        assert_ne!(base_app, mut_app);

        let fresh_a = SymbolTable::with_fresh_epoch();
        let fresh_b = SymbolTable::with_fresh_epoch();
        assert_ne!(fresh_a.epoch(), fresh_b.epoch());
    }
}
