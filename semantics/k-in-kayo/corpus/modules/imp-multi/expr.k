module EXPR-SYNTAX
  imports UNSIGNED-INT-SYNTAX
  imports BOOL-SYNTAX
  syntax Value ::= Int | Bool
  syntax KResult ::= Value
  syntax Expr ::= Value | "(" Expr ")" [bracket]
  syntax Expr ::= "-" Expr [strict] > left: Expr "+" Expr [seqstrict]
endmodule

module EXPR-RULES
  imports EXPR-SYNTAX
  imports INT
  imports BOOL
  rule - X => 0 -Int X
  rule X + Y => X +Int Y
endmodule
