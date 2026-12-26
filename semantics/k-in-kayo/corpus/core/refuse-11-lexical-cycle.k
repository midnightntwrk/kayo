module LEX-CYCLE
  syntax lexical A = r"{B}"
  syntax lexical B = r"{A}"
  syntax Tok ::= r"{A}" [token]
endmodule
