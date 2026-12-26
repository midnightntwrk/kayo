#run CTX-ALIAS #direct { wrap(4 + 5) }
module CTX-ALIAS
  imports INT
  syntax Exp ::= Int
               | Exp "+" Exp [left]
               | "wrap" "(" Exp ")"
  syntax KResult ::= Int
  configuration <k> $PGM:Exp </k>
  context alias [here]: wrap(HOLE:Exp)
  rule A:Int + B:Int => A +Int B
  rule wrap(N:Int) => N +Int 1
endmodule
