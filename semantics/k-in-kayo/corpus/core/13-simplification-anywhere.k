#run SIMP-ANY #direct { f(zero + 5) }
module SIMP-ANY
  imports INT
  syntax Exp ::= Int | "zero" | Exp "+" Exp [left] | "f" "(" Exp ")"
  syntax Int ::= add0(Int) [function]
  configuration <k> $PGM:Exp </k>
  rule add0(X:Int) => X [simplification]
  rule add0(X:Int) => X +Int 0
  rule zero => 0 [anywhere]
  rule f(A:Int + B:Int) => add0(A +Int B)
endmodule
