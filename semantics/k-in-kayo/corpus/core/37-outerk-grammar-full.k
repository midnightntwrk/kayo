#run OUTER-SYN #direct ("$ENV"=".Map") { "hi" +String "!" }
module BASE-PUB
  imports public INT
  imports MAP
  syntax EmptySort
  syntax {A, B} Pair{A, B}
  syntax UsePair ::= Pair{Int, Bool}
                   | p:Pair{Int, Bool}
                   | "use" Pair{Int, Bool}
  syntax Dir ::= left(Int) [label("dir-left")]
  syntax Dir2 ::= right(Int) | "stay"
  syntax Misc ::= (Int, Bool)
                | "tup" (Int, Bool)
                | "tag" x:Int
                | "rx" r"[a-z]+"
                | Int r"[0-9]+"
                | fn(x:Int) [symbol(my_fn(a))]
                | "a" [group(p1)]
                | "b" [group(p2)]
                | "c" [group(p3)]
  syntax priority p1 > p2
  syntax priorities p2 > p3
  syntax left p1
  syntax right p2
  syntax non-assoc p3
endmodule

module OUTER-SYN
  imports BASE-PUB
  imports STRING
  syntax RxTok ::= "r\"x\"" | "ok"
  configuration <k> $PGM:K </k> <env> $ENV:Map </env>
  rule <k> r"x" => "hi" </k>
  claim <k> "hi!" => "WRONG" </k>
endmodule
