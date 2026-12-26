#run BOOL-ITE #direct { choose(3 < 5, 10, 20) }
module BOOL-ITE
  imports INT
  imports BOOL
  imports K-EQUAL
  syntax Exp ::= Int
               | Bool
               | Exp "<" Exp [strict]
               | "choose" "(" Exp "," Exp "," Exp ")" [strict(1)]
  syntax KResult ::= Int | Bool
  configuration <k> $PGM:Exp </k>
  rule A:Int < B:Int => A <Int B
  rule choose(C:Bool, T:Exp, E:Exp) => #if C andBool notBool false #then T #else E #fi
endmodule
