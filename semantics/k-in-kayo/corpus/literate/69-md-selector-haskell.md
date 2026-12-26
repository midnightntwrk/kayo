# Markdown Selector (Haskell)

```k
#run MD-SEL #direct #haskell { go }
module MD-SEL-SYNTAX
  syntax Cmd ::= "go" | "concreteVal" | "symbolicVal"
endmodule

module MD-SEL
  imports MD-SEL-SYNTAX
  imports MD-SEL-RULES
  configuration <k> $PGM:Cmd </k>
endmodule
```

```{.k .concrete}
module MD-SEL-RULES
  imports MD-SEL-SYNTAX
  rule go => concreteVal
endmodule
```

```{.k .symbolic}
module MD-SEL-RULES
  imports MD-SEL-SYNTAX
  rule go => symbolicVal
endmodule
```
