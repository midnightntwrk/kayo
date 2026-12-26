#run FUN-NAMED #direct { pair(3) }
module FUN-NAMED
  imports INT
  syntax Exp ::= pair(Int) | box(Int, Exp) | res(Int, Int) [symbol(res)]
  syntax Int ::= f1(Int, Int) [function]
               | f2(Exp) [function]
               | unpack(Exp) [function]
  configuration <k> $PGM:K </k>
  rule f1(0, _) => 10
  rule f1(1, _) => 20
  rule f1(X:Int, N:Int) => X +Int N [owise]
  rule f2(pair(0)) => 1
  rule f2(pair(W:Int)) => W +Int 10 [priority(51)]
  rule f2(_) => 99 [owise]
  rule unpack(pair(Z:Int) #as P:Exp) => f2(P) +Int Z
  rule pair(N:Int) => box(f1(N, N), pair(0)) requires N >Int 0
  rule box(V:Int, pair(0) #as P:Exp) => res(V, unpack(P))
endmodule
