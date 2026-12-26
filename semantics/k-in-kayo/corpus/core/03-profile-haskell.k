#run PROF #direct #haskell { ping }
module PROF-CONCRETE [concrete]
  syntax Msg ::= "ping" | "fromConcrete" | "fromHaskell"
  rule ping => fromConcrete
endmodule

module PROF-HASKELL [haskell]
  syntax Msg ::= "ping" | "fromConcrete" | "fromHaskell"
  rule ping => fromHaskell
endmodule

module PROF
  imports PROF-CONCRETE
  imports PROF-HASKELL
  configuration <k> $PGM:Msg </k>
endmodule
