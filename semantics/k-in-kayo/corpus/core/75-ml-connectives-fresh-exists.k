#run ML-FRESH #direct { go(5, 9) }
module ML-FRESH
  imports INT
  imports BOOL
  syntax Exp ::= go(Int, Int) | res(Int, Int)
  configuration <k> $PGM:Exp </k>
  rule <k> go(X:Int, ?_:Int) => res(!A:Int, ?Y:Int) </k>
    requires #Ceil(X) #And { X #Equals 5 } #And #Not({ X #Equals 0 })
    ensures { ?Y #Equals !A +Int 10 } #And { !_:Int #Equals 1 }
  claim <k> go(X:Int, 0) => res(?Z:Int, ?W:Int) </k>
    requires #Ceil(@S:Int) #Or { X #Equals 5 }
    ensures { ?W #Equals ?Z +Int 10 }
endmodule
