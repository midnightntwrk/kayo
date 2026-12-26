#run VIS-TOP #direct { a }
module VIS-BASE
  syntax Tok ::= "a" | "b"
  rule a => b
endmodule

module VIS-MID
  imports private VIS-BASE
  syntax Tok ::= "a" | "b"
endmodule

module VIS-TOP
  imports VIS-MID
  configuration <k> $PGM:Tok </k>
endmodule
