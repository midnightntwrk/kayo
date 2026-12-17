import KoreLean.SelfHost.Readings
import KoreLean.Printer

/-! KORE syntax as data of KORE-NATIVE. The grammar sorts are the actual
    compiled sorts. Keep the injection to KorePattern distinct from the
    injection to KItem, and keep a KoreString's token quotes. -/

namespace KoreLean.SelfHost

def ty (name : String) : KSort := .app ("Sort" ++ name) []

def call (label : String) (args : List Pat) : Pat := .app ⟨label, []⟩ args

def inj (source target : String) (a : Pat) : Pat :=
  .app ⟨"inj", [ty source, ty target]⟩ [a]

def node (tag : String) : List Pat → Pat := call ("Lblkore'Apos'" ++ tag)

def empty (tag : String) : Pat :=
  call ("Lbl'Stop'List'LBraQuot'kore'Apos'" ++ tag ++ "'QuotRBra'") []

def seqOf (tag : String) : List Pat → Pat
  | [] => empty tag
  | a :: rest => node tag [a, seqOf tag rest]

def ident (n : String) : Pat := .dv (ty "KoreId") n

def symbol (n : String) : Pat :=
  if n.startsWith "\\" then inj "KoreSlashId" "KoreSymbolId" (.dv (ty "KoreSlashId") n)
  else inj "KoreId" "KoreSymbolId" (ident n)

def token (s : String) : Pat := .dv (ty "KoreString") (Printer.quoted s)

def sort : KSort → Pat := KSort.fold
  (fun n => inj "KoreId" "KoreSort" (ident n))
  (fun n ss => node "Sort'Apos'App" [ident n, seqOf "Sorts" ss])

def variableTerm (x : Var) : Pat :=
  if x.isSet then node "SetVar" [.dv (ty "KoreSetVarId") ("@" ++ x.name), sort x.ty]
  else node "ElemVar" [ident x.name, sort x.ty]

def appTerm (h : Head) (args : List Pat) : Pat :=
  node "App" [symbol h.name, seqOf "Sorts" (h.sorts.map sort), seqOf "Patterns" args]

def binary (op : Binary) (s : KSort) (args : List Pat) : Pat :=
  match op with
  | .conj => node "And" [sort s, seqOf "Patterns" args]
  | .disj => node "Or" [sort s, seqOf "Patterns" args]
  | .imp => node "Implies" (sort s :: args)
  | .iff => node "Iff" (sort s :: args)
  | .rewrites => node "Rewrites" (sort s :: args)

def binder (op : Binder) (s : KSort) (x : Var) (args : List Pat) : Pat :=
  match op with
  | .mu => node "Mu" (variableTerm x :: args)
  | .nu => node "Nu" (variableTerm x :: args)
  | .ex => node "Exists" (sort s :: variableTerm x :: args)
  | .all => node "Forall" (sort s :: variableTerm x :: args)

def encodeNode (p : Pat) (args : List Pat) : Pat :=
  match p with
  | .var x =>
    inj (if x.isSet then "KoreSetVar" else "KoreElemVar") "KorePattern" (variableTerm x)
  | .lit v => inj "KoreString" "KorePattern" (token v)
  | .app h _ => inj "KoreApp" "KorePattern" (appTerm h args)
  | .top s => node "Top" [sort s]
  | .bot s => node "Bottom" [sort s]
  | .un op s _ => node (if op == .neg then "Not" else "Next") (sort s :: args)
  | .bin op s .. => binary op s args
  | .bind op s x _ => binder op s x args
  | .test op a s _ => node (if op == .ceil then "Ceil" else "Floor") (sort a :: sort s :: args)
  | .cmp op a s .. => node (if op == .eq then "Equals" else "In") (sort a :: sort s :: args)
  | .dv s v => node "Dv" [sort s, token v]

def pattern : Pat → Pat := Pat.fold encodeNode

/-- Attributes and alias left sides have the narrower grammar sort KoreApp.
    Ill-shaped hand-built syntax stays ill-sorted instead of being dropped. -/
def applicationWith (emit : Pat → Pat) : Pat → Pat
  | .app h ps => appTerm h (ps.map emit)
  | p => emit p

def application := applicationWith pattern

def attrsWith (emit : Pat → Pat) (as' : Attrs) : Pat :=
  node "Attrs" [seqOf "AppList" (as'.map (applicationWith emit))]

def attrs := attrsWith pattern

def params (ns : List String) : Pat := seqOf "SortVars" (ns.map ident)

def profile (d : SymbolDecl) : List Pat :=
  [node "Head" [symbol d.name, params d.params], seqOf "Sorts" (d.args.map sort), sort d.result]

def sentenceWith (emit : Pat → Pat) : Sentence → Pat
  | .imports n a => node "Import" [ident n, attrsWith emit a]
  | .sortDecl d => node (if d.hooked then "HookedSortDecl" else "SortDecl")
      [ident d.name, params d.params, attrsWith emit d.attrs]
  | .symbol d => node (if d.hooked then "HookedSymbolDecl" else "SymbolDecl")
      (profile d ++ [attrsWith emit d.attrs])
  | .aliasDecl d lhs rhs => node "AliasDecl"
      (profile d ++ [applicationWith emit lhs, emit rhs, attrsWith emit d.attrs])
  | .ax f => node "Axiom" [params f.params, emit f.body, attrsWith emit f.attrs]
  | .claim f => node "Claim" [params f.params, emit f.body, attrsWith emit f.attrs]

def moduleWith (emit : Pat → Pat) (m : KModule) : Pat :=
  node "Module" [ident m.name, seqOf "Sentences" (m.sentences.map (sentenceWith emit)),
    attrsWith emit m.attrs]

def definitionWith (emit : Pat → Pat) (d : Definition) : Pat :=
  node "Definition" [attrsWith emit d.attrs, seqOf "Modules" (d.modules.map (moduleWith emit))]

def sentence := sentenceWith pattern
def moduleTerm := moduleWith pattern
def definition := definitionWith pattern

def binding (key source : String) (value : Pat) : Pat :=
  call "Lbl'UndsPipe'-'-GT-Unds'"
    [inj "KConfigVar" "KItem" (.dv (ty "KConfigVar") key), inj source "KItem" value]

def configMap (defn pgm modName readings : Pat) : Pat :=
  let entries := [binding "$DEF" "KoreDefinition" defn,
    binding "$PGM" "KorePattern" pgm,
    binding "$MODULE" "KoreId" modName,
    binding "$READINGS" "KorePattern" readings]
  entries.foldr (fun a b => call "Lbl'Unds'Map'Unds'" [a,b]) (call "Lbl'Stop'Map" [])

end KoreLean.SelfHost
