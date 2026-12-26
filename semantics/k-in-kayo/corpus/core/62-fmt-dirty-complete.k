#run FMT-DIRTY #direct {
  { a }
  // kayo-fmt: on
}
requires   "domains.k"

module EMPTY-MOD
endmodule

module FMT-DIRTY
  imports INT
  imports BOOL
  syntax {A, B} Pair { A , B }
  syntax VeryLongSortNameForLineWidth ::= "v"
  syntax Tok ::= "a" | "b"
               | "{" Tok "}" [bracket]
               | f ( )
               | g ( VeryLongSortNameForLineWidth , VeryLongSortNameForLineWidth , VeryLongSortNameForLineWidth , VeryLongSortNameForLineWidth , VeryLongSortNameForLineWidth ) [symbol(long_symbol_name_for_smashed_line_check_1), group(long_group_name_for_smashed_line_check_2), format(long_format_attr_for_smashed_line_check_3), prefer, avoid]
  syntax MultiSteer ::=
    "m1"
    // kayo-fmt: off
    |   "m2"
    // kayo-fmt: on
    | "m3"
  syntax PUse ::= "use" p : Pair { Int , Bool }
  syntax PairTest ::= left: ( Int ) ( Int )
                    | h ( Int ) [symbol((x))]
  // kayo-fmt: off
  syntax   KeepMessy   ::=   "km"
  // kayo-fmt: on
  configuration <k> $PGM:Tok </k>
  rule a => b
endmodule
