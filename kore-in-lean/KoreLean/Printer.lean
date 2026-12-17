import KoreLean.End

namespace KoreLean.Printer

def hex (width n : Nat) : String :=
  let digits := Nat.toDigits 16 n
  String.ofList (List.replicate (width - digits.length) '0' ++ digits)

def escape (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\t' => "\\t"
  | '\r' => "\\r"
  | _ =>
    let n := c.toNat
    if n == 12 then "\\f"
    else if 32 ≤ n && n ≤ 126 then String.singleton c
    else if n < 256 then "\\x" ++ hex 2 n
    else if n < 65536 then "\\u" ++ hex 4 n
    else "\\U" ++ hex 8 n

def quoted (s : String) : String := "\"" ++ String.join (s.toList.map escape) ++ "\""

def group (l : String) (items : List String) (r : String) : String :=
  l ++ String.intercalate "," items ++ r

def braces (xs : List String) := group "{" xs "}"
def parens (xs : List String) := group "(" xs ")"
def brackets (xs : List String) := group "[" xs "]"

def sortText : KSort → String :=
  KSort.fold id (fun n args => n ++ braces args)

def varText (x : Var) := (if x.isSet then "@" else "") ++ x.name ++ ":" ++ sortText x.ty

def appText (name : String) (ss : List KSort) (ps : List String) : String :=
  name ++ braces (ss.map sortText) ++ parens ps

def binaryName : Binary → String
  | .conj => "\\and"
  | .disj => "\\or"
  | .imp => "\\implies"
  | .iff => "\\iff"
  | .rewrites => "\\rewrites"

def binderName : Binder → String
  | .ex => "\\exists"
  | .all => "\\forall"
  | .mu => "\\mu"
  | .nu => "\\nu"

def pattern : Pat → String := Pat.fold fun p ps =>
  match p with
  | .var x => varText x
  | .lit s => quoted s
  | .app h _ => appText h.name h.sorts ps
  | .top s => appText "\\top" [s] []
  | .bot s => appText "\\bottom" [s] []
  | .un o s _ => appText (if o == .neg then "\\not" else "\\next") [s] ps
  | .bin o s _ _ => appText (binaryName o) [s] ps
  | .bind b s x _ => appText (binderName b) (if b.fixed then [] else [s]) (varText x :: ps)
  | .test o a s _ => appText (if o == .ceil then "\\ceil" else "\\floor") [a,s] ps
  | .cmp o a s _ _ => appText (if o == .eq then "\\equals" else "\\in") [a,s] ps
  | .dv s t => appText "\\dv" [s] [quoted t]

def attrs (a : Attrs) := " " ++ brackets (a.map pattern)

def declText (d : SymbolDecl) (tag : String) :=
  tag ++ " " ++ d.name ++ braces d.params ++ parens (d.args.map sortText) ++ ":" ++ sortText d.result

def formulaText (f : Formula) (tag : String) :=
  tag ++ braces f.params ++ " " ++ pattern f.body ++ attrs f.attrs

def sentence : Sentence → String
  | .imports n a => "import " ++ n ++ attrs a
  | .sortDecl d =>
    (if d.hooked then "hooked-sort " else "sort ") ++ d.name ++ braces d.params ++ attrs d.attrs
  | .symbol d => declText d (if d.hooked then "hooked-symbol" else "symbol") ++ attrs d.attrs
  | .aliasDecl d l r => declText d "alias" ++ " where " ++ pattern l ++ " := " ++ pattern r ++ attrs d.attrs
  | .ax f => formulaText f "axiom"
  | .claim f => formulaText f "claim"

def moduleText (m : KModule) : String :=
  String.intercalate "\n" (["module " ++ m.name] ++ m.sentences.map sentence ++ ["endmodule" ++ attrs m.attrs])

def definition (d : Definition) : String :=
  String.intercalate "\n" (brackets (d.attrs.map pattern) :: d.modules.map moduleText) ++ "\n"

/-- Schema §2.3. The outer string quotes a complete, already escaped KORE pattern. -/
def answer : End → String
  | .finals ps => "finals = " ++ brackets (ps.map fun p => quoted (pattern p))
  | .noModel ids => "nomodel = " ++ brackets (ids.entries.eraseDups.map quoted)
  | .openPoints ids => "open = " ++ brackets (ids.entries.eraseDups.map quoted)
  | .refused id => "refused = " ++ quoted id
  | .unsupported t => "unsupported = " ++ quoted t
  | .undetermined id => "undetermined = { entry = " ++ quoted id ++ " }"
  | .unwritable s id =>
    "unwritable = { sort = " ++ quoted (sortText s) ++ ", entry = " ++ quoted id ++ " }"

end KoreLean.Printer
