#run UL-EQ #direct { sum(1, 2, 3, .Ints) }
module UL-EQ
  imports INT
  syntax Ints ::= ".Ints" | Int "," Ints [right]
  syntax Int ::= sum(Ints) [function]
  configuration <k> $PGM:Int </k>
  rule sum(.Ints) => 0
  rule sum(H:Int, T:Ints) => H +Int sum(T:Ints)
endmodule
