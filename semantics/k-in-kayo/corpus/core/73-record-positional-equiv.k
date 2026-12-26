#run REC-SYN #direct { go }
module REC-SYN
  imports INT
  syntax Rec ::= mk(a: Int, b: Int, c: Int)
  syntax Cmd ::= "go" | "proj" | "done" | ans(Int, Int)
  configuration <T> <k> $PGM:Cmd </k> <rec> mk(1, 20, 300) </rec> </T>
  rule <k> go => proj </k> <rec> mk(X:Int, B:Int, C:Int) => mk(X +Int 10, B, C) </rec>
  rule <k> proj => ans(A, B) </k> <rec> mk(A:Int, B:Int, C:Int) </rec>
  rule <k> ans(A:Int, B:Int) => done </k> <rec> mk(X:Int, Y:Int, Z:Int) </rec> requires A ==Int 0
endmodule
