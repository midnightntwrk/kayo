#run OWISE-FUNCTIONS #direct { pair(0, 5) }
module OWISE-FUNCTIONS
  imports INT
  syntax Res ::= pair(Int, Int) | out(Int, Int)
  syntax Int ::= "classify" "(" Int ")" [function]
  configuration <k> $PGM:Res </k>
  rule classify(0) => 1
  rule classify(_) => 2 [owise]
  rule pair(A:Int, B:Int) => out(classify(A), classify(B))
endmodule
