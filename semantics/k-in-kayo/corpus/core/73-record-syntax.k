#run REC-SYN #direct { go }
module REC-SYN
  imports INT
  syntax Rec ::= mk(a: Int, b: Int, c: Int)
  syntax Cmd ::= "go" | "proj" | "done" | ans(Int, Int)
  configuration <T> <k> $PGM:Cmd </k> <rec> mk(1, 20, 300) </rec> </T>
  rule <k> go => proj </k> <rec> mk(... a: X:Int => X +Int 10) </rec>
  rule <k> proj => ans(A, B) </k> <rec> mk(... a: A:Int, b: B:Int) </rec>
  rule <k> ans(A:Int, B:Int) => done </k> <rec> mk(...) </rec> requires A ==Int 0
endmodule
