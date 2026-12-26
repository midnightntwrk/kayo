#run CFG-ENV #direct (ENV = "x |-> 10") { x := x + 5 ; x }
module CFG-ENV
  imports INT
  imports MAP
  imports ID
  syntax Exp ::= Int | Id | Exp "+" Exp [left, strict]
  syntax Stmt ::= Id ":=" Exp [strict(2)]
                | Stmt ";" Stmt [right]
                | Exp
  syntax KResult ::= Int
  configuration <T> <k> $PGM:Stmt </k> <env> $ENV:Map </env> </T>
  rule S1:Stmt ; S2:Stmt => S1 ~> S2
  rule <k> X:Id => V:Int ... </k> <env> ... X |-> V ... </env>
  rule <k> A:Int + B:Int => A +Int B ... </k>
  rule <k> X:Id := V:Int => .K ... </k> <env> E:Map => Map:update(E, X, V) </env>
endmodule
