#run STRICT-POS #direct { snd(1 + 2, 3 + 4) }
module STRICT-POS
  imports INT
  syntax Exp ::= Int
               | Exp "+" Exp [left, strict]
               | "snd" "(" Exp "," Exp ")" [strict(2)]
  syntax KResult ::= Int
  configuration <k> $PGM:Exp </k>
  rule A:Int + B:Int => A +Int B
  rule snd(_:Exp, B:Int) => B
endmodule
