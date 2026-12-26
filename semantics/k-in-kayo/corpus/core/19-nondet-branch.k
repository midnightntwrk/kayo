#run ND #direct { a }
module ND
  syntax Step ::= "a" | "b" | "c"
  configuration <k> $PGM:Step </k>
  rule a => b
  rule a => c
endmodule
