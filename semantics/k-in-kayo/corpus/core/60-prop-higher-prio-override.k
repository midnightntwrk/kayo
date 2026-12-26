#run OWISE-PROP #direct { f(0) }
module OWISE-PROP
  imports INT
  syntax Int ::= f(Int) [function]
  configuration <k> $PGM:Int </k>
  rule f(0) => 1 [priority(60)]
  rule f(_) => 99 [priority(40)]
endmodule
