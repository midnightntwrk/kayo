#run USER-LIST-HOOK #direct { step1 }
module USER-LIST-HOOK
  imports INT
  imports BOOL
  imports LIST
  syntax ListInt [hook(LIST.List)]
  syntax ListInt ::= ".ListInt" [function, total, symbol(.ListInt), hook(LIST.unit)]
                   | ListIntItem(Int) [function, total, symbol(ListIntItem), hook(LIST.element)]
                   | ListInt ListInt [function, total, left, assoc, symbol(_ListInt_), hook(LIST.concat), unit(.ListInt)]
                   | ListInt "[" Int "<-" Int "]" [function, symbol(ListInt:set), hook(LIST.update)]
                   | "(" ListInt ")" [bracket]
  syntax Int ::= size(ListInt) [function, total, symbol(sizeListInt), hook(LIST.size)]
               | ListInt "[" Int "]" [function, symbol(ListInt:get), hook(LIST.get)]
  syntax Bool ::= Int "in" ListInt [function, total, symbol(_inListInt_), hook(LIST.in)]
  syntax Exp ::= "step1" | "step2" | done(Int, Int, Bool)
  configuration <T> <k> $PGM:Exp </k> <ints> ListIntItem(10) ListIntItem(20) </ints> </T>
  rule <k> step1 => step2 </k> <ints> ... .ListInt => ListIntItem(30) </ints>
  rule <k> step2 => done(size(L), L [ 1 ], 99 in (L [ 0 <- 99 ])) </k> <ints> L:ListInt </ints>
endmodule
