#run PRIO-TEST #direct { 2 + 3 * 4 }
module PRIO-TEST
  imports INT
  syntax Exp ::= Int
               > left: Exp "*" Exp [strict]
               > left: Exp "+" Exp [strict]
  syntax KResult ::= Int
  configuration <k> $PGM:Exp </k>
  rule A:Int + B:Int => A +Int B
  rule A:Int * B:Int => A *Int B
endmodule
