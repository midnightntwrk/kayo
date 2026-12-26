#run MACROS #direct { double(inc(4)) }
module MACROS
  imports INT
  syntax Exp ::= Int
               | Exp "+" Exp [left, strict]
               | "inc" "(" Exp ")" [macro]
               | "double" "(" Exp ")" [alias]
  syntax KResult ::= Int
  configuration <k> $PGM:Exp </k>
  rule inc(X:Exp) => X + 1 [macro]
  rule double(X:Exp) => X + X [alias]
  rule A:Int + B:Int => A +Int B
endmodule
