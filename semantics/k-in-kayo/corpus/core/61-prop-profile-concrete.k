#run PROF-MAIN #direct #concrete { go }
module PROF-CONCRETE [concrete]
  syntax Msg ::= "go" | "fromConcrete" | "fromHaskell"
  rule go => fromConcrete
endmodule

module PROF-HASKELL [haskell]
  syntax Msg ::= "go" | "fromConcrete" | "fromHaskell"
  rule go => fromHaskell
endmodule

module PROF-MAIN
  imports PROF-CONCRETE
  imports PROF-HASKELL
  configuration <k> $PGM:Msg </k>
endmodule
