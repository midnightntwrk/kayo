#run CTRL-STR #direct { run }
module CTRL-STR
  imports STRING
  syntax Exp ::= "run" | out(String)
  configuration <k> $PGM:Exp </k>
  rule run => out("\t\n\r" +String "a")
endmodule
