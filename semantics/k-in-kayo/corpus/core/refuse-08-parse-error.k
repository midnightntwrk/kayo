#run BAD-PGM #direct { 1 + }
module BAD-PGM
  imports INT
  syntax Exp ::= Int | Exp "+" Exp [left]
  configuration <k> $PGM:Exp </k>
endmodule
