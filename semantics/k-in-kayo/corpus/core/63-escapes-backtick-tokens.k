#run ESC-BT #direct { run }
module ESC-BT
  imports INT
  imports STRING
  imports BOOL
  imports MAP
  imports LIST
  imports SET
  imports BYTES
  syntax #Layout ::= r"[ \\t\\n\\r]+" | r"//[^\\n]*" | r"/\\*[^*]*\\*/" | r";[^\\n]*"
  syntax Endianness ::= "BE" [symbol(bigEndianBytes)]
  syntax Signedness ::= "Unsigned" [symbol(unsignedBytes)]
  syntax Exp ::= "run" | res(String, Int, KItem, KItem, Int, Bool)
  syntax Int ::= "add2" "(" Int "," Int ")" [klabel(add2), function]
  syntax Opt ::= "none" [custom<tag>]
  configuration <k> $PGM:K </k> <seen> SetItem(1) SetItem(2) </seen> <buf> .List </buf> <opt/>
  rule /* block inside rule */ add2(A:Int, B:Int) => A +Int B ; custom layout comment
  rule <k> run => res("a\x41\u00e9\U0001F600", `add2`(#token("3", "Int"), 4), Map:lookup(1 |-> 10, 1), makeList(3, 5)[-1], Bytes2Int(Int2Bytes(2, 65, BE), BE, Unsigned), isInt(3)) </k>
       <seen> SetItem(1) Rest:Set => Rest </seen>
       <buf> .List => makeList(2, 0)[1 <- 9] </buf>
endmodule
