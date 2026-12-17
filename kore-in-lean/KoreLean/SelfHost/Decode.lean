import KoreLean.SelfHost.Encode
import KoreLean.Parser

namespace KoreLean.SelfHost

/-- Result of decoding a subtree in the *object grammar*. A sort, a list
    of sorts, an application and a pattern are different grammar classes. -/
inductive Part where
  | bad
  | id (name : String)
  | slash (name : String)
  | setId (name : String)
  | sym (name : String)
  | str (text : String)
  | sort (s : KSort)
  | sorts (ss : List KSort)
  | var (x : Var)
  | app (h : Head) (args : List Pat)
  | pat (p : Pat)
  | pats (ps : List Pat)
  deriving Inhabited

namespace Part

def literal (s : String) : Part :=
  match Parser.lex s with
  | .ok [.literal t] => .str t
  | _ => .bad

def atom (s : KSort) (v : String) : Part :=
  if s == ty "KoreId" then .id v
  else if s == ty "KoreSlashId" then .slash v
  else if s == ty "KoreSetVarId" then
    match v.toList with
    | '@' :: cs => .setId (String.ofList cs)
    | _ => .bad
  else if s == ty "KoreString" then literal v
  else .bad

def inject (a b : KSort) : Part → Part
  | .id n =>
    if a != ty "KoreId" then .bad
    else if b == ty "KoreSort" then .sort (.var n)
    else if b == ty "KoreSymbolId" then .sym n
    else .bad
  | .slash n =>
    if a == ty "KoreSlashId" && b == ty "KoreSymbolId" then .sym n else .bad
  | .var x =>
    let kind := if x.isSet then "KoreSetVar" else "KoreElemVar"
    if a == ty kind && b == ty "KorePattern" then .pat (.var x) else .bad
  | .app f ps =>
    if a == ty "KoreApp" && b == ty "KorePattern" then .pat (.app f ps) else .bad
  | .str v =>
    if a == ty "KoreString" && b == ty "KorePattern" then .pat (.lit v) else .bad
  | _ => .bad

/-- Use the parser's expansion so literal and native answers use exactly
    the same singleton convention under structural set comparison. -/
abbrev chain := Parser.junction

def assoc (left : Bool) (h : Head) : List Pat → Part
  | [] => .bad
  | p :: ps =>
    let op := fun a b => Pat.app h [a,b]
    if left then .pat (ps.foldl op p)
    else .pat (Parser.chain op p (p :: ps))

def label (name : String) : List Part → Part
  | [] =>
    if name == "Lbl'Stop'List'LBraQuot'kore'Apos'Sorts'QuotRBra'" then .sorts []
    else if name == "Lbl'Stop'List'LBraQuot'kore'Apos'Patterns'QuotRBra'" then .pats []
    else .bad
  | [.sort s, .sorts ss] =>
    if name == "Lblkore'Apos'Sorts" then .sorts (s :: ss) else .bad
  | [.pat p, .pats ps] =>
    if name == "Lblkore'Apos'Patterns" then .pats (p :: ps) else .bad
  | [.id n, .sorts ss] =>
    if name == "Lblkore'Apos'Sort'Apos'App" then .sort (.app n ss) else .bad
  | [.id n, .sort s] =>
    if name == "Lblkore'Apos'ElemVar" then .var ⟨n, s, false⟩ else .bad
  | [.setId n, .sort s] =>
    if name == "Lblkore'Apos'SetVar" then .var ⟨n, s, true⟩ else .bad
  | [.sym n, .sorts ss, .pats ps] =>
    if name == "Lblkore'Apos'App" then .app ⟨n, ss⟩ ps else .bad
  | [.app h ps] =>
    if name == "Lblkore'Apos'LeftAssoc" then assoc true h ps
    else if name == "Lblkore'Apos'RightAssoc" then assoc false h ps
    else .bad
  | [.sort s] =>
    if name == "Lblkore'Apos'Top" then .pat (.top s)
    else if name == "Lblkore'Apos'Bottom" then .pat (.bot s)
    else .bad
  | [.sort s, .pat p] =>
    if name == "Lblkore'Apos'Not" then .pat (.un .neg s p)
    else if name == "Lblkore'Apos'Next" then .pat (.un .next s p)
    else .bad
  | [.sort s, .pats ps] =>
    if name == "Lblkore'Apos'And" then .pat (chain .conj s (.top s) ps)
    else if name == "Lblkore'Apos'Or" then .pat (chain .disj s (.bot s) ps)
    else .bad
  | [.sort s, .pat p, .pat q] =>
    if name == "Lblkore'Apos'Implies" then .pat (.bin .imp s p q)
    else if name == "Lblkore'Apos'Iff" then .pat (.bin .iff s p q)
    else if name == "Lblkore'Apos'Rewrites" then .pat (.bin .rewrites s p q)
    else .bad
  | [.sort s, .var x, .pat p] =>
    if x.isSet then .bad
    else if name == "Lblkore'Apos'Exists" then .pat (.bind .ex s x p)
    else if name == "Lblkore'Apos'Forall" then .pat (.bind .all s x p)
    else .bad
  | [.var x, .pat p] =>
    if !x.isSet then .bad
    else if name == "Lblkore'Apos'Mu" then .pat (.bind .mu x.ty x p)
    else if name == "Lblkore'Apos'Nu" then .pat (.bind .nu x.ty x p)
    else .bad
  | [.sort a, .sort s, .pat p] =>
    if name == "Lblkore'Apos'Ceil" then .pat (.test .ceil a s p)
    else if name == "Lblkore'Apos'Floor" then .pat (.test .floor a s p)
    else .bad
  | [.sort a, .sort s, .pat p, .pat q] =>
    if name == "Lblkore'Apos'Equals" then .pat (.cmp .eq a s p q)
    else if name == "Lblkore'Apos'In" then .pat (.cmp .mem a s p q)
    else .bad
  | [.sort s, .str v] =>
    if name == "Lblkore'Apos'Dv" then .pat (.dv s v) else .bad
  | _ => .bad

def readNode : Pat → List Part → Part
  | .dv s v, [] => atom s v
  | .app ⟨n, []⟩ _, args => label n args
  | .app ⟨"inj", [a,b]⟩ _, [x] => inject a b x
  | _, _ => .bad

def read : Pat → Part := Pat.fold readNode

end Part

def decodePattern (p : Pat) : Option Pat :=
  match Part.read p with
  | .pat result => some result
  | _ => none

end KoreLean.SelfHost
