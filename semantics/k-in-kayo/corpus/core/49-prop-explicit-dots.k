#run DOTS-EQ #direct { a }
module DOTS-EQ
  syntax S ::= "a" | "b"
  configuration <k> $PGM:S </k>
  rule <k> a => b ... </k>
endmodule
