module DEMO
  imports INT
  syntax Exp ::= Int | Exp "+" Exp [left]
endmodule
