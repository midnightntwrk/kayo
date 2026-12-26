#run LET-SYN #direct { calc(5) }
module LET-SYN
  imports INT
  syntax Exp ::= calc(Int) | res(Int)
  configuration <k> $PGM:Exp </k>
  rule calc(A:Int) => res(#fun(X:Int => #fun(Y:Int => #fun(Z:Int => Z +Int Y)(Y +Int 3))(X *Int 2))(A +Int 1))
endmodule
