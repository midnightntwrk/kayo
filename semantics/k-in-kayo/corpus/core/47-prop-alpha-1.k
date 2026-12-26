#run ALPHA #direct { add(3, 4) }
module ALPHA
  imports INT
  syntax Exp ::= Int | add(Int, Int)
  configuration <k> $PGM:Exp </k>
  rule add(X:Int, Y:Int) => X +Int Y
endmodule
