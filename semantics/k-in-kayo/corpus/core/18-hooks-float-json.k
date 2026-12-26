#run HOOK-FJ #direct { run }
module HOOK-FJ
  imports FLOAT
  imports JSON
  syntax Res ::= "run" | res(Float, String)
  configuration <k> $PGM:Res </k>
  rule run => res(1.5 +Float 2.25, JSON2String(String2JSON("42")))
endmodule
