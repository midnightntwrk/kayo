#run ADD-LAY #direct { add ( 10 , (; wasm comment ;) 20 ) }
module ADD-LAY
  imports INT
  syntax #Layout ::= r"\\(;[^;]*;\\)"
  syntax Exp ::= "add" "(" Int "," Int ")"
  configuration <k> $PGM:Exp </k>
  rule add ( X:Int , /* block comment */ Y:Int ) => X +Int Y
endmodule
