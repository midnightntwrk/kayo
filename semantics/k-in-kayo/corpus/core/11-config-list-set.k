#run CFG-COLL #direct { push(1) ; push(2) ; add(9) }
module CFG-COLL
  imports INT
  imports LIST
  imports SET
  syntax Cmd ::= "push" "(" Int ")" | "add" "(" Int ")" | Cmd ";" Cmd [right]
  configuration <T> <k> $PGM:Cmd </k> <items> .List </items> <seen> .Set </seen> </T>
  rule C1:Cmd ; C2:Cmd => C1 ~> C2
  rule <k> push(N:Int) => .K ... </k> <items> ... .List => ListItem(N) </items>
  rule <k> add(N:Int) => .K ... </k> <seen> S:Set => S SetItem(N) </seen>
endmodule
