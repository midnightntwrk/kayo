#run MODE-EMIT #emit { a }
module MODE-EMIT
  syntax S ::= "a" | "b"
  configuration <k> $PGM:S </k>
  rule a => b
endmodule
