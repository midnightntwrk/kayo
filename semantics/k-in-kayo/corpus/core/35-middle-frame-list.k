#run MID-LIST #direct { go }
module MID-LIST
  imports INT
  imports LIST
  syntax Act ::= "go" | "done"
  configuration <T> <k> $PGM:Act </k> <items> ListItem(1) ListItem(2) ListItem(3) </items> </T>
  rule <k> go => done ... </k> <items> ... ListItem(2) => ListItem(20) ... </items>
endmodule
