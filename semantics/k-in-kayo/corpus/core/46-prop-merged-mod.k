#run MOD-MAIN #direct { inc(5) }
module MOD-MAIN
  imports INT
  syntax Exp ::= Int | inc(Int) [symbol(inc)]
  configuration <k> $PGM:Exp </k>
  rule inc(X:Int) => X +Int 1
endmodule
