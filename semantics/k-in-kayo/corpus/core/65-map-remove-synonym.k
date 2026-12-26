#run MAP-REM-SYN #direct { run }
module MAP-REM-SYN
  imports INT
  imports MAP
  syntax Num = Int
  syntax Exp ::= "run" | pair(Int, Num)
  syntax Num ::= bump(Num) [function]
  configuration <k> $PGM:Exp </k>
  rule bump(X:Int) => X +Int 1
  rule run => pair(size(Map:remove(1 |-> 10, 1)), bump(5))
endmodule
