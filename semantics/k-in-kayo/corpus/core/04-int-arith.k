#run ARITH #direct { 2 + 3 * 4 }
module ARITH
  imports INT
  syntax Exp ::= Int
               | Exp "*" Exp [left, strict]
               > Exp "+" Exp [left, strict]
  syntax KResult ::= Int
  configuration <k> $PGM:Exp </k>
  rule A:Int + B:Int => A +Int B
  rule A:Int * B:Int => A *Int B
endmodule
