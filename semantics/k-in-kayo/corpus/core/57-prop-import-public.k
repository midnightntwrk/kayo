#run VIS-TOP #direct { a }
module VIS-BASE
  syntax Tok ::= "a" | "b"
  rule a => b
endmodule

module VIS-MID
  imports public VIS-BASE
endmodule

module VIS-TOP
  imports VIS-MID
  configuration <k> $PGM:Tok </k>
endmodule
