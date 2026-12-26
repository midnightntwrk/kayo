#run ASSOC-L #direct { 10 - 3 + 2 }
module ASSOC-L
  imports INT
  syntax Exp ::= Int
               > left: Exp "+" Exp [strict]
                     | Exp "-" Exp [strict]
  syntax KResult ::= Int
  configuration <k> $PGM:Exp </k>
  rule A:Int + B:Int => A +Int B
  rule A:Int - B:Int => A -Int B
endmodule
