#run MULTI-THREADS #direct { inc }
module MULTI-THREADS
  imports INT
  syntax Act ::= "inc" | "done"
  configuration <threads> <thread multiplicity="*" type="Map"> <tid> 0 </tid> <k> $PGM:Act </k> </thread> </threads>
  rule <thread> <tid> N:Int => N +Int 1 </tid> <k> inc => done ... </k> </thread>
endmodule
