#run CTX-REQ #direct { guard(1, 2 + 3) }
module CTX-REQ
  imports INT
  syntax Exp ::= Int
               | Exp "+" Exp [left]
               | "guard" "(" Int "," Exp ")"
  syntax KResult ::= Int
  configuration <k> $PGM:Exp </k>
  context guard(N:Int, HOLE:Exp) requires N >Int 0
  rule A:Int + B:Int => A +Int B
  rule guard(N:Int, M:Int) => N +Int M
endmodule
