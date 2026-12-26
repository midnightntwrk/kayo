#run MODE-KORE #kore #concrete () { a }
module MODE-KORE
  syntax S ::= "a" | "b"
  configuration <k> $PGM:S </k>
  rule a => b
endmodule
