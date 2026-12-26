#run MACRO-REC #direct { sum(s(s(s(z)))) }
module MACRO-REC
  imports INT
  syntax Nat ::= "z" | "s" "(" Nat ")"
  syntax Exp ::= Int
               | Exp "+" Exp [left, strict]
               | "sum" "(" Nat ")" [macro-rec]
  syntax KResult ::= Int
  configuration <k> $PGM:Exp </k>
  rule sum(z) => 0 [macro-rec]
  rule sum(s(N:Nat)) => 1 + sum(N) [macro-rec]
  rule A:Int + B:Int => A +Int B
endmodule
