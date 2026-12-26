requires "calc.k"

module IMP-SYNTAX
  imports CALC-SYNTAX
  syntax Stmt ::= "if" "(" Expr ")" Stmt "else" Stmt [group(stmt), strict(1), avoid]
                | "if" "(" Expr ")" Stmt [group(stmt)]
                | "{" Stmt "}" [group(stmt)]
                | "{" "}" [group(stmt)]
endmodule

module IMP
  imports IMP-SYNTAX
  imports CALC
  rule <k> if ( true ) S1 else _ => S1 ... </k>
  rule <k> if ( false ) _ else S2 => S2 ... </k>
  rule <k> if ( C ) S => if ( C ) S else {} ... </k>
  rule <k> { S } => S ~> { } ... </k>
  rule <k> { } => .K ... </k>
endmodule
