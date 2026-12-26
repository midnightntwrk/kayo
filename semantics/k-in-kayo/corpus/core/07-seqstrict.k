#run SEQSTRICT #direct { pair(tick(1), tick(2)) }
module SEQSTRICT
  imports INT
  imports LIST
  syntax Exp ::= Int
               | "tick" "(" Int ")"
               | "pair" "(" Exp "," Exp ")" [seqstrict]
  syntax KResult ::= Int
  configuration <T> <k> $PGM:Exp </k> <log> .List </log> </T>
  rule <k> tick(N:Int) => N ... </k> <log> L:List => L ListItem(N) </log>
  rule pair(A:Int, B:Int) => A *Int 10 +Int B
endmodule
