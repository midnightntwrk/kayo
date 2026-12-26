#run HOOK-STR #direct { run }
module HOOK-STR
  imports STRING
  syntax Res ::= "run" | res(String, Int, String)
  configuration <k> $PGM:Res </k>
  rule run => res("he" +String "llo", lengthString("hello"), substrString("hello", 1, 4) +String Int2String(42))
endmodule
