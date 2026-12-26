# Literate K Spec

This markdown document embeds K code inside a fenced block.

```k
#run LIT-EQ #direct { a }
module LIT-EQ
  syntax S ::= "a" | "b"
  configuration <k> $PGM:S </k>
  rule a => b
endmodule
```
