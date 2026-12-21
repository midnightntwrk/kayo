#![forbid(unsafe_code)]
//! Compact KORE 7.1.337 AST, streaming 2-token lexer, recursive-descent parser, iterative printer,
//! non-monomorphizing walkers, short-circuiting validator, streaming BLAKE3 digests, and
//! structural KORE-to-KAST bridge.

pub mod ast;
pub mod digest;
pub mod kast_bridge;
pub mod lexer;
pub mod parser;
pub mod printer;
pub mod string;
pub mod tools;
pub mod validate;
pub mod walk;

pub use ast::{
    Attributes, Definition, Identifier, KoreError, Module, Pattern, Sentence, Sort, Span, Variable,
    VariableKind,
};
pub use digest::{
    ContentDigest, KORE_DIGEST_SCHEMA, digest_bytes, digest_definition,
    digest_definition_from_modules, digest_module, digest_pattern, digest_pattern_alpha_invariant,
    digest_sentence, digest_sort,
};
pub use kast_bridge::{
    ALL_KORE_SYNTAX_SYMBOLS, KastBridgeError, KastTerm, definition_to_kast,
    kast_label_to_kore_symbol, kast_to_definition, kast_to_pattern, kast_to_sort,
    kore_symbol_to_kast_label, kore_token_sort, parse_definition_to_kast, parse_pattern_to_kast,
    parse_sort_to_kast, pattern_to_kast, sort_to_kast,
};
pub use parser::{
    DefinitionAttributeSpans, ModuleAttributeSpans, parse_definition,
    parse_definition_with_attribute_spans, parse_module, parse_pattern, parse_sentence, parse_sort,
};
pub use printer::{
    print_attributes, print_definition, print_module, print_pattern, print_sentence, print_sort,
};
pub use string::{
    KoreString, LiteralEncoding, quote, quote_as, quote_str, spelled, spelled_as, unquote,
    unquote_as,
};
pub use tools::{
    AttributeEdit, AttributeTarget, FreeVariables, KastDifference, KoreLabelDecodeError,
    PatternDifference, SentenceKind, SentenceSelector, decode_kore_label, drop_sentence_attributes,
    encode_kore_ident, encode_kore_label, free_variables, kast_first_difference,
    kore_sentences_equal, kore_sentences_equal_modulo, kore_sentences_equal_str,
    kore_sentences_equal_str_modulo, pattern_first_difference, renumber_generated_variables,
    replace_definition_attributes, replace_kore_attributes, replace_kore_attributes_many,
    try_decode_kore_ident, try_decode_kore_label,
};
pub use validate::{
    validate_definition, validate_pattern, validate_pattern_in_module,
    validate_sentences_in_module,
};
pub use walk::{visit_pattern, visit_pattern_post_order, visit_pattern_sorts, visit_sort};

#[cfg(test)]
mod tests {
    use std::ops::ControlFlow;

    use crate::{
        Attributes, ContentDigest, Definition, Identifier, KastBridgeError, KastTerm, KoreError,
        KoreString, LiteralEncoding, Module, Pattern, Sort, Span, definition_to_kast,
        digest_definition, digest_pattern, digest_pattern_alpha_invariant, kast_bridge,
        kast_to_definition, kast_to_pattern, parse_definition, parse_definition_to_kast,
        parse_pattern, parse_pattern_to_kast, parse_sort, pattern_to_kast, quote_as, spelled_as,
        unquote_as, validate_definition, validate_pattern, visit_pattern,
        visit_pattern_post_order,
    };

    #[test]
    fn digest_formats_as_lowercase_hex() {
        let mut bytes = [0_u8; 32];
        bytes[0] = 0xab;
        bytes[31] = 0x0f;
        let hex = ContentDigest::from_bytes(bytes).to_string();
        assert_eq!(hex.len(), 64);
        assert!(hex.starts_with("ab"));
        assert!(hex.ends_with("0f"));
    }

    #[test]
    fn span_length_and_pattern_construction() {
        let span = Span::new(4, 10);
        assert_eq!(span.len(), 6);
        assert!(!span.is_empty());

        let sort = Sort::Actual {
            name: Identifier::new("SortInt"),
            args: Box::new([]),
        };
        let pat = Pattern::DomainValue {
            sort,
            value: "42".to_owned(),
        };
        assert!(matches!(pat, Pattern::DomainValue { .. }));
    }

    #[test]
    fn definition_parse_print_validate_round_trip() {
        let source = r#"
        // Definition-level comment
        [source{}("roundtrip")]

        module BOOL
          /* Block comment */
          hooked-sort SortBool{} [hook{}("BOOL.Bool")]
          hooked-symbol notBool{}(SortBool{}) : SortBool{} [hook{}("BOOL.not")]
        endmodule []

        module MAIN
          import BOOL []
          hooked-sort SortInt{} [hook{}("INT.Int")]
          sort SortList{S} []
          symbol cons{S}(S, SortList{S}) : SortList{S} [constructor{}()]
          symbol \pair{}(SortInt{}, SortInt{}) : SortInt{} []
          alias id{S}(S) : S where id{S}(X:S) := X:S []
          axiom{S}
            \exists{S}(
              X:SortInt{},
              \and{S}(
                \equals{SortInt{}, S}(X:SortInt{}, \dv{SortInt{}}("42")),
                \rewrites{S}(id{S}(Y:S), Y:S)
              )
            )
            [label{}("ax1")]
          claim{}
            \implies{SortBool{}}(
              \top{SortBool{}}(),
              \not{SortBool{}}(\bottom{SortBool{}}())
            )
            [trusted{}()]
        endmodule [main{}()]
        "#;

        let def = parse_definition(source).expect("definition should parse");
        validate_definition(&def).expect("definition should validate");

        let printed = def.to_kore_string();
        let reparsed = parse_definition(&printed).expect("printed definition should reparse");
        assert_eq!(def, reparsed);
        assert_eq!(digest_definition(&def), digest_definition(&reparsed));
    }

    #[test]
    fn all_pattern_forms_parse_print_and_kast_round_trip() {
        let cases = [
            r"X:SortInt{}",
            r"@SetVar:SortSet{}",
            r#""hello\n\t\r\f\"\\\x00\x7f\u00e9\ud7ff\ue000\U0001f600\U0010ffff""#,
            r"f{S, SortList{SortInt{}}}(X:S, \bar{}())",
            r#"\dv{SortInt{}}("-7")"#,
            r#"\dv{SortBytes{}}("\xc4\x80")"#,
            r#"\dv{SortBytes{}}("\u0100")"#,
            r"\top{SortBool{}}()",
            r"\bottom{S}()",
            r"\not{SortBool{}}(X:SortBool{})",
            r"\and{S}()",
            r"\and{S}(a{}(), b{}(), c{}())",
            r"\or{S}(a{}(), b{}())",
            r"\implies{S}(a{}(), b{}())",
            r"\iff{S}(a{}(), b{}())",
            r#"\exists{SortBool{}}(X:SortInt{}, \equals{SortInt{}, SortBool{}}(X:SortInt{}, \dv{SortInt{}}("1")))"#,
            r"\forall{S}(X:SortInt{}, \ceil{SortInt{}, S}(X:SortInt{}))",
            r"\mu{}(@X:SortSet{}, \next{SortSet{}}(@X:SortSet{}))",
            r"\nu{}(@X:SortSet{}, \floor{SortSet{}, SortSet{}}(@X:SortSet{}))",
            r"\in{SortInt{}, SortBool{}}(X:SortInt{}, Y:SortInt{})",
            r"\rewrites{S}(a{}(), b{}())",
            r"\left-assoc{}(concat{S}(a{}(), b{}(), c{}()))",
            r"\right-assoc{}(concat{S}(a{}(), b{}(), c{}()))",
        ];

        for text in cases {
            let pat = parse_pattern(text).expect("pattern should parse");
            validate_pattern(&pat).expect("pattern should be structurally valid");

            let printed = pat.to_kore_string();
            let reparsed = parse_pattern(&printed).expect("printed pattern should reparse");
            assert_eq!(pat, reparsed, "text round-trip mismatch for {text}");

            let kast = pattern_to_kast(&pat).expect("pattern should convert to KAST");
            let from_kast = kast_to_pattern(&kast).expect("KAST should convert back to pattern");
            assert_eq!(pat, from_kast, "KAST round-trip mismatch for {text}");
        }
    }

    #[test]
    fn deep_50k_pattern_drops_clones_prints_and_hashes_without_stack_overflow() {
        let sort = Sort::concrete("SortBool");
        let mut pat = Pattern::Top { sort: sort.clone() };
        for _ in 0..50_000 {
            pat = Pattern::Not {
                sort: sort.clone(),
                arg: Box::new(pat),
            };
        }

        let mut visited = 0_usize;
        let flow = visit_pattern(&pat, &mut |_| {
            visited += 1;
            ControlFlow::Continue(())
        });
        assert_eq!(flow, ControlFlow::Continue(()));
        assert_eq!(visited, 50_001);

        let d1 = digest_pattern(&pat);
        let cloned = pat.clone();
        assert_eq!(pat, cloned);
        assert_eq!(d1, digest_pattern(&cloned));

        drop(cloned);
        drop(pat);
    }

    #[test]
    fn escaping_and_wide_char_spelled_as_round_trip() {
        let raw_bytes_lit = r#""\xc4\x80""#;
        let wide_char_lit = r#""\u0100""#;

        let raw_bytes =
            unquote_as(raw_bytes_lit, LiteralEncoding::Bytes).expect("bytes literal unquotes");
        let wide_bytes =
            unquote_as(wide_char_lit, LiteralEncoding::Bytes).expect("wide literal unquotes");

        assert!(!raw_bytes.is_wide());
        assert_eq!(raw_bytes.as_bytes(), &[0xc4, 0x80]);
        assert!(wide_bytes.is_wide());
        assert_eq!(wide_bytes.as_bytes(), "Ā".as_bytes());
        assert_ne!(raw_bytes, wide_bytes);
        assert_eq!(spelled_as(&raw_bytes, LiteralEncoding::Bytes), raw_bytes_lit);
        assert_eq!(spelled_as(&wide_bytes, LiteralEncoding::Bytes), wide_char_lit);

        let raw_non_ascii = format!("\"caf{}\t\"", '\u{00e9}');
        let parsed_raw =
            unquote_as(&raw_non_ascii, LiteralEncoding::Utf8).expect("raw spelling recorded");
        assert_eq!(parsed_raw.raw_written().len(), 2);
        assert_eq!(parsed_raw.raw_character(), Some('\u{00e9}'));
        assert_eq!(
            spelled_as(&parsed_raw, LiteralEncoding::Utf8),
            raw_non_ascii
        );
        assert_eq!(
            quote_as(&parsed_raw, LiteralEncoding::Utf8),
            r#""caf\xe9\t""#
        );

        let escaped =
            unquote_as(r#""caf\xe9\t""#, LiteralEncoding::Utf8).expect("escaped literal unquotes");
        assert_eq!(parsed_raw, escaped);

        let dv_bytes =
            parse_pattern(r#"\dv{SortBytes{}}("\xc4\x80")"#).expect("bytes dv should parse");
        let dv_wide =
            parse_pattern(r#"\dv{SortBytes{}}("\u0100")"#).expect("wide dv should parse");
        assert_ne!(dv_bytes, dv_wide);
        assert_ne!(digest_pattern(&dv_bytes), digest_pattern(&dv_wide));
        assert_eq!(
            dv_bytes.as_kore_string(),
            Some(KoreString::from_bytes(vec![0xc4, 0x80]))
        );
        assert_eq!(dv_wide.as_kore_string(), Some(KoreString::wide("\u{0100}")));
    }

    #[test]
    fn streaming_blake3_digest_determinism_and_sensitivity() {
        let p1 = parse_pattern(r"\exists{S}(X:S, f{S}(X:S, Y:S))").expect("p1 parses");
        let p2 = parse_pattern(r"\exists{S}(Z:S, f{S}(Z:S, Y:S))").expect("p2 parses");
        let p3 = parse_pattern(r"\exists{S}(X:S, f{S}(Y:S, X:S))").expect("p3 parses");
        let p4 = parse_pattern(r"\forall{S}(X:S, f{S}(X:S, Y:S))").expect("p4 parses");

        assert_eq!(digest_pattern(&p1), digest_pattern(&p1));
        assert_ne!(digest_pattern(&p1), digest_pattern(&p2));
        assert_ne!(digest_pattern(&p1), digest_pattern(&p3));
        assert_ne!(digest_pattern(&p1), digest_pattern(&p4));

        assert_eq!(
            digest_pattern_alpha_invariant(&p1),
            digest_pattern_alpha_invariant(&p2)
        );
        assert_ne!(
            digest_pattern_alpha_invariant(&p1),
            digest_pattern_alpha_invariant(&p3)
        );
        assert_ne!(
            digest_pattern_alpha_invariant(&p1),
            digest_pattern_alpha_invariant(&p4)
        );

        let a = parse_pattern(r#"f{}("ab", "c")"#).expect("a parses");
        let b = parse_pattern(r#"f{}("a", "bc")"#).expect("b parses");
        assert_ne!(digest_pattern(&a), digest_pattern(&b));
    }

    #[test]
    fn validator_catches_duplicates_undeclared_and_arity_mismatches() {
        let dup_mod = parse_definition("[] module A endmodule [] module A endmodule []")
            .expect("parses");
        assert!(matches!(
            validate_definition(&dup_mod),
            Err(KoreError::Validation(msg)) if msg.contains("duplicate module")
        ));

        let dup_sort = parse_definition("[] module A sort S{} [] sort S{} [] endmodule []")
            .expect("parses");
        assert!(matches!(
            validate_definition(&dup_sort),
            Err(KoreError::Validation(msg)) if msg.contains("duplicate sort")
        ));

        let dup_sym = parse_definition(
            "[] module A sort S{} [] symbol f{}() : S{} [] symbol f{}() : S{} [] endmodule []",
        )
        .expect("parses");
        assert!(matches!(
            validate_definition(&dup_sym),
            Err(KoreError::Validation(msg)) if msg.contains("duplicate symbol")
        ));

        let undeclared_sort =
            parse_definition("[] module A symbol f{}() : Missing{} [] endmodule []")
                .expect("parses");
        assert!(matches!(
            validate_definition(&undeclared_sort),
            Err(KoreError::Validation(msg)) if msg.contains("undeclared sort")
        ));

        let undeclared_sym =
            parse_definition("[] module A sort S{} [] axiom{} ghost{}() [] endmodule []")
                .expect("parses");
        assert!(matches!(
            validate_definition(&undeclared_sym),
            Err(KoreError::Validation(msg)) if msg.contains("undeclared symbol")
        ));

        let bad_sort_arity = parse_definition(
            "[] module A sort Box{T} [] sort Int{} [] symbol f{}(Box{Int{}, Int{}}) : Int{} [] endmodule []",
        )
        .expect("parses");
        assert!(matches!(
            validate_definition(&bad_sort_arity),
            Err(KoreError::Validation(msg)) if msg.contains("expects 1 sort arguments, got 2")
        ));

        let bad_sym_sort_arity = parse_definition(
            "[] module A sort S{} [] symbol f{T}(T) : T [] axiom{} f{}(X:S{}) [] endmodule []",
        )
        .expect("parses");
        assert!(matches!(
            validate_definition(&bad_sym_sort_arity),
            Err(KoreError::Validation(msg)) if msg.contains("expects 1 sort arguments, got 0")
        ));

        let diamond = parse_definition(
            r"[]
            module BASE sort S{} [] endmodule []
            module LEFT import BASE [] symbol l{}() : S{} [] endmodule []
            module RIGHT import BASE [] symbol r{}() : S{} [] endmodule []
            module TOP import LEFT [] import RIGHT [] axiom{} \equals{S{}, S{}}(l{}(), r{}()) [] endmodule []
            ",
        )
        .expect("diamond parses");
        validate_definition(&diamond).expect("diamond imports should validate");
    }

    #[test]
    fn validator_catches_sort_alias_binder_attr_and_fast_path_gaps() {
        let ill_sorted_app = parse_definition(
            r"[] module M
              sort A{} [] sort B{} []
              symbol f{}(A{}) : A{} []
              symbol b{}() : B{} []
              axiom{} f{}(b{}()) []
            endmodule []",
        )
        .expect("parses");
        assert!(matches!(
            validate_definition(&ill_sorted_app),
            Err(KoreError::Validation(msg)) if msg.contains("argument 0 of `f`")
        ));

        let unbound_alias = parse_definition(
            r"[] module M
              sort A{} []
              alias id{}(A{}) : A{} where id{}(X:A{}) := Y:A{} []
            endmodule []",
        )
        .expect("parses");
        assert!(matches!(
            validate_definition(&unbound_alias),
            Err(KoreError::Validation(msg)) if msg.contains("unbound variable `Y`")
        ));

        let binder_clash = parse_definition(
            r"[] module M
              sort A{} [] sort B{} []
              axiom{} \exists{A{}}(X:A{}, \equals{B{}, A{}}(X:B{}, X:B{})) []
            endmodule []",
        )
        .expect("parses");
        assert!(matches!(
            validate_definition(&binder_clash),
            Err(KoreError::Validation(msg)) if msg.contains("bound variable `X`")
        ));

        let ctor_fn_conflict = parse_definition(
            r"[] module M
              sort A{} []
              symbol bad{}() : A{} [constructor{}(), function{}()]
            endmodule []",
        )
        .expect("parses");
        assert!(matches!(
            validate_definition(&ctor_fn_conflict),
            Err(KoreError::Validation(msg)) if msg.contains("both `constructor` and `function`")
        ));

        let non_app_attr = Definition {
            attributes: Attributes(vec![Pattern::StringLiteral("bad".to_owned())]),
            modules: vec![Module {
                name: Identifier::new("M"),
                sentences: Vec::new(),
                attributes: Attributes::default(),
            }],
        };
        assert!(matches!(
            validate_definition(&non_app_attr),
            Err(KoreError::Validation(msg)) if msg.contains("symbol application")
        ));

        // Fast-path KORE parser must match kore-syntax.k: reject \left-assoc{}(\or...) and
        // non-canonical string escape spellings.
        assert!(parse_pattern(r"\left-assoc{}(\or{S}(X:S, Y:S))").is_err());
        assert!(parse_pattern(r"\right-assoc{}(\or{S}(X:S, Y:S))").is_err());
        assert!(matches!(
            parse_pattern_to_kast(r#"\dv{SortString{}}("\x41")"#),
            Err(KastBridgeError::RequiresFallbackParser(_))
        ));
    }

    #[test]
    fn deep_50k_sort_pattern_and_kast_serde_are_stack_safe() {
        let mut sort = Sort::concrete("Leaf");
        for _ in 0..50_000 {
            sort = Sort::actual("Wrap", [sort]);
        }
        let sort_bytes = postcard::to_stdvec(&sort).expect("deep sort serializes");
        let sort_round: Sort = postcard::from_bytes(&sort_bytes).expect("deep sort deserializes");
        assert_eq!(sort, sort_round);

        let base_sort = Sort::concrete("SortBool");
        let mut pat = Pattern::Top {
            sort: base_sort.clone(),
        };
        for _ in 0..50_000 {
            pat = Pattern::Not {
                sort: base_sort.clone(),
                arg: Box::new(pat),
            };
        }
        let pat_bytes = postcard::to_stdvec(&pat).expect("deep pattern serializes");
        let pat_round: Pattern =
            postcard::from_bytes(&pat_bytes).expect("deep pattern deserializes");
        assert_eq!(pat, pat_round);

        let kast = pattern_to_kast(&pat).expect("deep pattern bridges");
        let kast_bytes = postcard::to_stdvec(&kast).expect("deep kast serializes");
        let kast_round: KastTerm =
            postcard::from_bytes(&kast_bytes).expect("deep kast deserializes");
        assert_eq!(kast, kast_round);
    }

    #[test]
    fn walker_short_circuits_and_orders_post_order() {
        let pat = parse_pattern("f{}(a{}(), b{}(), c{}())").expect("pattern parses");
        let mut pre_count = 0_usize;
        let flow = visit_pattern(&pat, &mut |_| {
            pre_count += 1;
            if pre_count == 2 {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        });
        assert_eq!(flow, ControlFlow::Break(()));
        assert_eq!(pre_count, 2);

        let mut post_names = Vec::new();
        let _ = visit_pattern_post_order(&pat, &mut |node| {
            if let Pattern::Application { symbol, .. } = node {
                post_names.push(symbol.as_str().to_owned());
            }
            ControlFlow::Continue(())
        });
        assert_eq!(post_names, vec!["a", "b", "c", "f"]);
    }

    #[test]
    fn kast_bridge_definition_round_trip_and_malformed_fallback() {
        let source = r#"
        [attr{}("v")]
        module DEMO
          sort SortInt{} []
          symbol \plus{}(SortInt{}, SortInt{}) : SortInt{} [function{}()]
          axiom{} \equals{SortInt{}, SortInt{}}(\plus{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("2")), \dv{SortInt{}}("3")) []
        endmodule []
        "#;

        let def = parse_definition(source).expect("definition parses");
        let kast = parse_definition_to_kast(source).expect("definition bridges to KAST");
        assert!(matches!(
            &kast,
            KastTerm::Apply { label, args } if label == kast_bridge::LABEL_DEFINITION && args.len() == 2
        ));
        let roundtripped = kast_to_definition(&kast).expect("KAST decodes to definition");
        assert_eq!(def, roundtripped);
        assert_eq!(definition_to_kast(&roundtripped), Ok(kast));

        let dv_kast =
            parse_pattern_to_kast(r#"\dv{SortInt{}}("1")"#).expect("dv bridges to KAST");
        let expected_dv = KastTerm::apply(
            kast_bridge::LABEL_DV,
            vec![
                KastTerm::apply(
                    kast_bridge::LABEL_SORT_APP,
                    vec![
                        KastTerm::token("SortInt", kast_bridge::TOKEN_SORT_ID),
                        KastTerm::apply(kast_bridge::NIL_SORTS, Vec::new()),
                    ],
                ),
                KastTerm::token("\"1\"", kast_bridge::TOKEN_SORT_STRING),
            ],
        );
        assert_eq!(dv_kast, expected_dv);

        let malformed_syntax = parse_definition_to_kast("[] module M syntax-error endmodule []");
        assert!(matches!(
            malformed_syntax,
            Err(KastBridgeError::RequiresFallbackParser(KoreError::Syntax { .. }))
        ));

        let raw_non_ascii_pat = format!(r#"\dv{{SortString{{}}}}("caf{}")"#, '\u{00e9}');
        let malformed_string = parse_pattern_to_kast(&raw_non_ascii_pat);
        assert!(matches!(
            malformed_string,
            Err(KastBridgeError::RequiresFallbackParser(KoreError::Syntax { .. }))
        ));

        let sort = parse_sort("SortMap{SortInt{}, S}").expect("sort parses");
        assert_eq!(sort.to_kore_string(), "SortMap{SortInt{}, S}");
    }

    #[test]
    fn deep_50k_pattern_kast_bridge_is_stack_safe() {
        let sort = Sort::concrete("SortBool");
        let mut pat = Pattern::Top { sort: sort.clone() };
        for _ in 0..50_000 {
            pat = Pattern::Not {
                sort: sort.clone(),
                arg: Box::new(pat),
            };
        }

        let kast = pattern_to_kast(&pat).expect("deep pattern bridges without stack overflow");
        let cloned = kast.clone();
        assert_eq!(kast, cloned);
        let decoded = kast_to_pattern(&cloned).expect("deep KAST decodes without stack overflow");
        assert_eq!(decoded, pat);
        drop(cloned);
        drop(kast);
        drop(decoded);
    }

    #[test]
    fn kast_symbol_bijection_and_strict_hex_and_token_validation() {
        assert_eq!(kast_bridge::ALL_KORE_SYNTAX_SYMBOLS.len(), 48);
        for &(kast_lbl, kore_sym, _) in kast_bridge::ALL_KORE_SYNTAX_SYMBOLS {
            assert_eq!(kast_bridge::kast_label_to_kore_symbol(kast_lbl), Some(kore_sym));
            assert_eq!(kast_bridge::kore_symbol_to_kast_label(kore_sym), Some(kast_lbl));
        }
        assert_eq!(kast_bridge::kore_token_sort(kast_bridge::TOKEN_SORT_ID), Some("SortKoreId"));
        assert_eq!(
            kast_bridge::kore_token_sort(kast_bridge::TOKEN_SORT_SLASH_ID),
            Some("SortKoreSlashId")
        );
        assert_eq!(
            kast_bridge::kore_token_sort(kast_bridge::TOKEN_SORT_SET_VAR_ID),
            Some("SortKoreSetVarId")
        );
        assert_eq!(
            kast_bridge::kore_token_sort(kast_bridge::TOKEN_SORT_STRING),
            Some("SortKoreString")
        );

        // Signed hex escapes like `\x+1` must be rejected by both unquote and KAST decode.
        assert!(unquote_as(r#""\x+1""#, LiteralEncoding::Utf8).is_err());
        assert!(unquote_as(r#""\u+001""#, LiteralEncoding::Utf8).is_err());
        assert!(unquote_as(r#""\U+0000001""#, LiteralEncoding::Utf8).is_err());
        assert!(kast_to_pattern(&KastTerm::token(r#""\x+1""#, kast_bridge::TOKEN_SORT_STRING)).is_err());

        // Wide SortBytes mixed with byte-range escapes round-trips identically.
        let mixed = parse_pattern(r#"\dv{SortBytes{}}("\u0100\xc4")"#).expect("mixed wide dv parses");
        let mixed_kast = pattern_to_kast(&mixed).expect("mixed wide dv bridges");
        let mixed_back = kast_to_pattern(&mixed_kast).expect("mixed wide dv decodes");
        assert_eq!(mixed, mixed_back);

        // Token sort mismatches in KAST must be rejected.
        let bad_slash_app = KastTerm::apply(
            kast_bridge::LABEL_APP,
            vec![
                KastTerm::token("noSlash", kast_bridge::TOKEN_SORT_SLASH_ID),
                KastTerm::apply(kast_bridge::NIL_SORTS, Vec::new()),
                KastTerm::apply(kast_bridge::NIL_PATTERNS, Vec::new()),
            ],
        );
        assert!(matches!(kast_to_pattern(&bad_slash_app), Err(KastBridgeError::InvalidKast(_))));

        let bad_set_var = KastTerm::apply(
            kast_bridge::LABEL_SET_VAR,
            vec![
                KastTerm::token("missingAt", kast_bridge::TOKEN_SORT_SET_VAR_ID),
                KastTerm::token("S", kast_bridge::TOKEN_SORT_ID),
            ],
        );
        assert!(matches!(kast_to_pattern(&bad_set_var), Err(KastBridgeError::InvalidKast(_))));
    }
}
