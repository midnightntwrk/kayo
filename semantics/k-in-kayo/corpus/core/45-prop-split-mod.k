#run MOD-MAIN #direct { inc(5) }
module MOD-SYN
  imports INT-SYNTAX
  syntax Exp ::= Int | inc(Int) [symbol(inc)]
endmodule

module MOD-MAIN
  imports MOD-SYN
  imports INT
  configuration <k> $PGM:Exp </k>
  rule inc(X:Int) => X +Int 1
endmodule
