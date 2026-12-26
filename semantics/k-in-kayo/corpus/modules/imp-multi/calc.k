requires "expr.k"

module CALC-SYNTAX
  imports EXPR-SYNTAX
  imports ID-SYNTAX
  syntax Expr ::= Id
  syntax Stmt ::= Id "=" Expr ";" [group(stmt), strict(2)]
  syntax Stmt ::= right: Stmt Stmt [group(seq-stmt)]
  syntax priority stmt > seq-stmt
endmodule

module CALC
  imports CALC-SYNTAX
  imports EXPR-RULES
  imports MAP
  configuration <k> $PGM:Stmt </k> <env> $ENV:Map </env>
  rule <k> S1:Stmt S2:Stmt => S1 ~> S2 ... </k>
  rule <k> X:Id => V ... </k> <env> X |-> V ... </env>
  rule <k> X = V:Value ; => .K ... </k> <env> E => E [ X <- V ] </env>
endmodule
