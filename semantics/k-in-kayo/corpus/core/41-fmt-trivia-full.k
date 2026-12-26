#run FMT-TRIV #direct { /* inline */ a /* end-inline */ }

// kayo-fmt: off
module FMT-A
syntax A ::= "a"
endmodule // trailing after module

// kayo-fmt: on
module FMT-B
syntax B ::= "b"
endmodule

// kayo-fmt: on
// comment before module
module FMT-TRIV
imports FMT-A // trailing after import

// own line comment before syntax
syntax C ::= "c"
/* multi
   line block */
syntax D ::= "d"
/* single line block */
syntax Op ::= "/" "*"
// kayo-fmt: off
syntax   E ::= "e"
// kayo-fmt: on
syntax F ::= "f"
// kayo-fmt: on
// comment after fmt on
syntax G ::= "g" // kayo-fmt: off
configuration <k> $PGM:K </k>
rule / * => a
endmodule
