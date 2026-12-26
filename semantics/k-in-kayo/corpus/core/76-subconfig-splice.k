#run SUBCFG-MAIN #direct { put(7) }
module SUBCFG-MEM
  imports INT
  imports MAP
  configuration <mem> .Map </mem>
endmodule

module SUBCFG-MAIN
  imports SUBCFG-MEM
  syntax Cmd ::= put(Int) | done(Int)
  configuration <T> <k> $PGM:Cmd </k> <mem/> </T>
  rule <k> put(V:Int) => done(V) </k> <mem> M:Map => M [ 0 <- V ] </mem>
endmodule
