#run ARITH-EQ #direct { twoPlus(3 * 4) }
module ARITH-EQ
  imports INT
  syntax Exp ::= Int
               | Exp "*" Exp [left, strict]
               | Exp "+" Exp [left, strict]
               | "twoPlus" "(" Exp ")" [macro]
  syntax KResult ::= Int
  configuration <k> $PGM:Exp </k>
  rule twoPlus(X:Exp) => 2 + X [macro]
  rule A:Int + B:Int => A +Int B
  rule A:Int * B:Int => A *Int B
endmodule
