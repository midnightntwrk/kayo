#run TERM-OV #direct #concrete { run(1, 2) }
module TERM-OV
  imports INT
  syntax Sub ::= "s1"
  syntax Sup ::= Sub
  syntax Sub ::= f(Sub) [overload(f), symbol(fSub)]
  syntax Sup ::= f(Sup) [overload(f), symbol(fSup)]
  syntax Ints ::= List{Int, ","} [terminator-symbol(".Ints")]
  syntax Int ::= sum(Ints) [function, total, injective, smtlib(sum_ints), no-evaluators, preserves-definedness]
  syntax Int ::= pick(Int) [function]
  syntax Exp ::= run(Int, Int) | eval(Sup, Int, Int) | ans(Int, Int)
  configuration <k> $PGM:Exp </k>
  rule sum(.Ints) => 0
  rule sum(X:Int, Xs:Ints) => X +Int sum(Xs)
  rule pick(X:Int) => X +Int 200 [symbolic]
  rule pick(X:Int) => X +Int 100 [concrete]
  rule eval(f(s1), A:Int, B:Int) => ans(sum(A, B, .Ints), pick(A +Int B))
  rule run(A:Int, B:Int) => eval(f(s1), A, B)
endmodule
