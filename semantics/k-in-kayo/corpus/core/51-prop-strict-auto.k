#run STRICT-EQ #direct { inc(inc(3)) }
module STRICT-EQ
  imports INT
  syntax Exp ::= Int | inc(Exp) [strict]
  syntax KResult ::= Int
  configuration <k> $PGM:Exp </k>
  rule inc(N:Int) => N +Int 1
endmodule
