module VAR-MISMATCH
  imports INT
  imports BOOL
  syntax Exp ::= Int | Bool | pair(Int, Bool)
  rule pair(X:Int, X:Bool) => X
endmodule
