#run MODE-PARSE #parse { a }
module MODE-PARSE
  syntax S ::= "a" | "b"
  configuration <k> $PGM:S </k>
  rule a => b
endmodule
