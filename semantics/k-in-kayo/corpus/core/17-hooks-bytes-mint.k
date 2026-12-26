#run HOOK-BM #direct { run }
module HOOK-BM
  imports INT
  imports BYTES
  imports MINT
  syntax Word8 ::= MInt{8}
  syntax Res ::= "run" | res(Int, String, Int)
  configuration <k> $PGM:Res </k>
  rule run => res(lengthBytes(String2Bytes("abc")), Bytes2String(String2Bytes("xy")), MInt2Unsigned(addMInt(Int2MInt(250):MInt{8}, Int2MInt(10):MInt{8})))
endmodule
