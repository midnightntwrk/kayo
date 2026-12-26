#run MOD-PRELUDE #direct { run }
module MOD-PRELUDE
  imports INT
  imports BOOL
  imports STRING
  imports FLOAT
  imports BYTES-KORE
  imports INT-SYMBOLIC
  imports MAP-SYMBOLIC
  imports COLLECTIONS
  syntax Exp ::= "run"
               | out(Int, Int, Int, Int, Int, String, Int, Int, Int, Bool, Bool, Float, Float, Float, Float, Float, Float, Bool)
  configuration <k> $PGM:Exp </k>
  rule run => out(
    size(range(ListItem(1) ListItem(2) ListItem(3) ListItem(4), 1, 1)),
    Bytes2Int(Int2Bytes(258, BE, Unsigned), BE, Unsigned),
    Bytes2Int(replaceAtBytes(Int2Bytes(2, 0, BE), 1, Int2Bytes(1, 7, BE)), BE, Unsigned),
    findChar("abca", "bc", 0),
    rfindChar("abca", "bc", 3),
    replace("a-b-c", "-", "_", 1),
    bitRangeInt(13, 1, 2),
    signExtendBitRangeInt(13, 0, 3),
    2 ^%Int 10 1000,
    isNaN(#token("NaN", "Float")),
    isInfinite(1.0 /Float 0.0),
    roundFloat(1.5, 2, 8),
    floorFloat(1.6),
    ceilFloat(1.2),
    sqrtFloat(9.0),
    minFloat(2.0, 5.0),
    maxFloat(2.0, 5.0),
    1.0 =/=Float 2.0
  )
endmodule
