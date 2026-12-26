#run   FMT-DEMO   #direct   {  2  +  3  }
// messy layout and comments
module FMT-DEMO
imports INT
syntax   Exp ::= Int | Exp "+" Exp   [ left , strict ]
syntax   KResult ::= Int
configuration   <k> $PGM:Exp </k>
rule   A:Int + B:Int => A +Int B
endmodule
