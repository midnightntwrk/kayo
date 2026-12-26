#run ALPHA #direct { add(3, 4) }
module ALPHA
  imports INT
  syntax Exp ::= Int | add(Int, Int)
  configuration <k> $PGM:Exp </k>
  rule add(P:Int, Q:Int) => P +Int Q
endmodule
