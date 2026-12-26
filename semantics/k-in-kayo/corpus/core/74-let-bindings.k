#run LET-SYN #direct { calc(5) }
module LET-SYN
  imports INT
  syntax Exp ::= calc(Int) | res(Int)
  configuration <k> $PGM:Exp </k>
  rule calc(A:Int) => res(#let X = A +Int 1 #in #let Y = X *Int 2 #in #let X = Y +Int 3 #in X +Int Y)
endmodule
