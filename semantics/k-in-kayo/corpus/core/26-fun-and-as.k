#run FUN-AS #direct { pair(3) }
module FUN-AS
  imports INT
  syntax Exp ::= pair(Int) | box(Int, Exp) | res(Int, Int) [symbol(res)]
  syntax Int ::= unpack(Exp) [function]
  configuration <k> $PGM:K </k>
  rule unpack(pair(Z:Int) #as P:Exp) => #fun(pair(0) => 1 | pair(W:Int) => W +Int 10 | _ => 99)(P) +Int Z
  rule pair(N:Int) => box(#fun(0 => 10 | 1 => 20 | X:Int => X +Int N)(N), pair(0)) requires N >Int 0
  rule box(V:Int, pair(0) #as P:Exp) => res(V, unpack(P))
endmodule
