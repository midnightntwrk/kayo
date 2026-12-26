requires "./value.md"

module REL-MAIN
  imports REL-VAL
  configuration <k> $PGM:Val </k>
  rule val(i32) => val(i64)
endmodule
