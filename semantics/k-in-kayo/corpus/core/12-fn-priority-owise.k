#run FN-PRIO #direct { res(fact(4), classify(0), classify(5)) }
module FN-PRIO
  imports INT
  syntax Int ::= fact(Int) [function]
               | classify(Int) [function]
  syntax Res ::= res(Int, Int, Int)
  configuration <k> $PGM:Res </k>
  rule fact(0) => 1 [priority(40)]
  rule fact(N:Int) => N *Int fact(N -Int 1) requires N >Int 0 ensures true [owise]
  rule classify(N:Int) => N [owise]
  rule classify(0) => 99
  rule classify(N:Int) => 999 requires N <Int 0
endmodule
