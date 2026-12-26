#run HOOK-COLL #direct { run }
module HOOK-COLL
  imports INT
  imports LIST
  imports MAP
  imports SET
  syntax Res ::= "run" | res(Int, Int, Bool, Bool)
  configuration <k> $PGM:Res </k>
  rule run => res(sizeList(ListItem(1) ListItem(2)), sizeMap(Map:update(.Map, 1, 10)), 1 in_keys(Map:update(.Map, 1, 10)), Set:in(2, SetItem(1) SetItem(2)))
endmodule
