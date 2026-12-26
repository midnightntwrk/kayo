module SYNTAX-PRIVATE [private]
  syntax PrivTag ::= "secret"
endmodule

module SYNTAX-RICH
  imports INT
  imports MINT
  imports private SYNTAX-PRIVATE
  syntax lexical Digit = r"[0-9]"
  syntax #Layout ::= r"[\\ \\t\\r\\n]"
  syntax Atom ::= Int | MInt{8} | "(" Exp ")" [bracket]
  syntax Atoms ::= List{Atom, ","}
  syntax NeAtoms ::= NeList{Atom, ";"}
  syntax Exp ::= Atom
               | left: Exp "*" Exp
               > right: Exp "^" Exp
               > non-assoc: Exp "==" Exp
endmodule
