#run CTX-HOLE #direct { box(2 + 3) }
module CTX-HOLE
  imports INT
  syntax Exp ::= Int
               | Exp "+" Exp [left]
               | "box" "(" Exp ")"
  syntax KResult ::= Int
  configuration <k> $PGM:Exp </k>
  context box(HOLE:Exp)
  rule A:Int + B:Int => A +Int B
  rule box(N:Int) => N *Int 2
endmodule
