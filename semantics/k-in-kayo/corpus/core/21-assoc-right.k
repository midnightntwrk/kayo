#run ASSOC-R #direct { 10 - 3 + 2 }
module ASSOC-R
  imports INT
  syntax Exp ::= Int
               > right: Exp "+" Exp [strict]
                      | Exp "-" Exp [strict]
  syntax KResult ::= Int
  configuration <k> $PGM:Exp </k>
  rule A:Int + B:Int => A +Int B
  rule A:Int - B:Int => A -Int B
endmodule
