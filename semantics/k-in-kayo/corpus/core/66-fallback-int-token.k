#run FB-INT #direct { id(42, true, "ok", foo) }
module FB-INT
  syntax Int [hook(INT.Int)]
  syntax Bool [hook(BOOL.Bool)]
  syntax String [hook(STRING.String)]
  syntax Id [hook(STRING.String)]
  syntax Exp ::= id(Int, Bool, String, Id) | done(Int, Bool, String, Id)
  configuration <k> $PGM:Exp </k>
  rule id(N:Int, B:Bool, S:String, X:Id) => done(N, B, S, X)
endmodule
