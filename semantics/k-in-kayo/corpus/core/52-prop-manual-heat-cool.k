#run STRICT-EQ #direct { inc(inc(3)) }
module STRICT-EQ
  imports INT
  syntax Exp ::= Int | inc(Exp) | "incHole"
  syntax KResult ::= Int
  configuration <k> $PGM:Exp </k>
  rule <k> inc(E:Exp) => E ~> incHole ... </k> requires notBool isKResult(E)
  rule <k> V:Int ~> incHole => inc(V) ... </k>
  rule inc(N:Int) => N +Int 1
endmodule
