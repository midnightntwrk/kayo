#run AMBIG #direct { 1 + 2 + 3 }
module AMBIG
  imports INT
  syntax Exp ::= Int | Exp "+" Exp
  configuration <k> $PGM:Exp </k>
endmodule
