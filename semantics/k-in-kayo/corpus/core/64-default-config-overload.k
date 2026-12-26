#run DEF-CFG-OV #direct { wrap(a) }
module OV-A
  imports BASIC-K
  imports INT
  syntax Sub ::= "a" [symbol(tok_a)]
               | "b"
               | wrap(Sub)
  syntax Sup ::= Sub
endmodule
module OV-B
  imports OV-A
  syntax {T} Box{T} ::= mkBox(T)
  syntax Sup ::= Box{Sub}
  syntax Sub ::= "a" [symbol(tok_a), group(g_a)]
  rule wrap(a) => b
endmodule
module DEF-CFG-OV
  imports OV-B
endmodule
