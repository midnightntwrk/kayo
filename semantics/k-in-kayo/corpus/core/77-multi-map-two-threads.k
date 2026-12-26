#run TWO-THREADS #direct { spawn }
module TWO-THREADS
  imports INT
  syntax Act ::= "spawn" | send(Int) | "recv" | "done"
  configuration
    <threads>
      <thread multiplicity="*" type="Map">
        <tid> 1 </tid>
        <k> $PGM:Act </k>
        <val> 42 </val>
      </thread>
    </threads>
  rule <threads>
         ...
         <thread> <tid> 1 </tid> <k> spawn => send(7) </k> </thread>
         (.Bag => <thread> <tid> 2 </tid> <k> recv </k> <val> 100 </val> </thread>)
         ...
       </threads>
  rule <thread> <tid> 1 </tid> <k> send(V:Int) => done </k> </thread>
       <thread> <tid> 2 </tid> <k> recv => done </k> <val> X:Int => X +Int V </val> </thread>
endmodule
