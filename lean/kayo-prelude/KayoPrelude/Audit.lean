module

public import KayoPrelude.Sha256
public import Lean.AutoDecl
public import Lean.Util.CollectAxioms
public import Lean.Meta.Eqns

open Lean
public section
namespace KayoPrelude.Audit

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

def checkAxioms (names : Array Name) : CoreM (Array Name) := do
  let env ← getEnv
  let mut used := #[]
  for n in names do
    let some c := env.find? n | throwError "unknown declaration {n}"
    if !n.isInternal && (c.isPartial || c.isUnsafe) then throwError "non-total declaration {n}"
    for dep in ← collectAxioms n do
      unless allowed.contains dep do throwError "{n} depends on forbidden constant {dep}"
      unless used.contains dep do used := used.push dep
  return used.qsort Name.lt

private def banned : List (String × String) :=
  [("sor", "ry"), ("ad", "mit"), ("native_", "decide"), ("un", "safe"),
   ("implemented_", "by"), ("ax", "iom")]

def forbiddenToken? (source : String) : Option String := Id.run do
  let mut prev := ""
  for word in source.splitToList (fun c => !isIdRest c) do
    if word.isEmpty then continue
    if banned.any (fun (a, b) => word == a ++ b) then return some word
    if prev == "partial" && word == "def" then return some (prev ++ " " ++ word)
    prev := word
  return none

private def levelKey (params : List Name) : Level → String
  | .zero => "z"
  | .succ l => "s" ++ levelKey params l
  | .max l r => "m" ++ levelKey params l ++ levelKey params r
  | .imax l r => "i" ++ levelKey params l ++ levelKey params r
  | .param n => s!"p{params.idxOf n};"
  | .mvar id => s!"?{id.name};"

private def nameKey : Name → String
  | .anonymous => "/"
  | .str p s => nameKey p ++ reprStr s
  | .num p n => nameKey p ++ s!"#{n};"

private def exprKey (params : List Name) : Expr → String
  | .bvar i => s!"b{i};"
  | .fvar id => "f" ++ nameKey id.name
  | .mvar id => "?" ++ nameKey id.name
  | .sort l => "s" ++ levelKey params l
  | .const n ls => "c" ++ nameKey n ++ "[" ++ String.join (ls.map (levelKey params)) ++ "]"
  | .app f x => "a" ++ exprKey params f ++ exprKey params x
  | .lam _ t b bi => s!"l{repr bi} " ++ exprKey params t ++ exprKey params b
  | .forallE _ t b bi => s!"u{repr bi} " ++ exprKey params t ++ exprKey params b
  | .letE _ t v b nd => s!"d{nd}" ++ exprKey params t ++ exprKey params v ++ exprKey params b
  | .lit (.natVal n) => s!"n{n};"
  | .lit (.strVal s) => "t" ++ reprStr s
  | .mdata _ e => exprKey params e
  | .proj n i e => "j" ++ nameKey n ++ s!"[{i}]" ++ exprKey params e

private def declarationKey (c : ConstantInfo) : String :=
  let key := exprKey c.levelParams
  let body := match c with
    | .thmInfo _ => "thm"
    | .defnInfo d => "def " ++ key d.value
    | .opaqueInfo d => "opaque " ++ key d.value
    | .inductInfo d => s!"ind {d.numParams} {d.numIndices} " ++ String.join (d.ctors.map nameKey)
    | .ctorInfo d => s!"ctor {d.cidx} {d.numParams} {d.numFields}"
    | .recInfo d => s!"rec {d.k} " ++ String.join (d.rules.map fun (r : RecursorRule) =>
        nameKey r.ctor ++ s!" {r.nfields} " ++ key r.rhs)
    | .quotInfo _ => "quot"
    | .axiomInfo _ => "assumption"
  s!"{nameKey c.name} {c.levelParams.length} {key c.type} {body}"

private def dependencies (c : ConstantInfo) : NameSet :=
  match c with
  | .thmInfo t => t.type.getUsedConstantsAsSet
  | .inductInfo d => c.getUsedConstantsAsSet ++ NameSet.ofList d.all
  | .recInfo d => d.rules.foldl (fun deps r => deps ++ r.rhs.getUsedConstantsAsSet)
      c.getUsedConstantsAsSet
  | _ => c.getUsedConstantsAsSet

def fingerprint (roots : Array Name) : CoreM String := do
  let env ← getEnv
  let mut pending := roots.qsort Name.lt
  let mut seen := NameSet.ofList pending.toList
  let header := s!"roots {String.join (pending.toList.map nameKey)}"
  let mut keys := #[header]
  let mut lines := #[]
  let bound := env.header.moduleData.foldl (fun n d => n + d.constNames.size) 0
  for i in [:bound] do
    if h : i < pending.size then
      let n := pending[i]
      let some c := env.find? n | throwError "missing dependency {n}"
      let key := declarationKey c
      keys := keys.push key
      if i < roots.size then
        lines := lines.push s!"{n} {sha256 key.toUTF8}"
      for dep in dependencies c do
        unless seen.contains dep do
          seen := seen.insert dep
          pending := pending.push dep
    else break
  unless pending.size + 1 == keys.size do throwError "incomplete dependency closure"
  let closure := String.intercalate "\n" keys.toList ++ "\n"
  return s!"kayo-freeze/v2\n{header}\nsha256 {sha256 closure.toUTF8}\n" ++
    String.intercalate "\n" lines.toList ++ "\n"

def exportedTheorems (names : Array Name) : CoreM (Array Name) := do
  let env ← getEnv
  names.filterM fun n => do
    unless (env.find? n).any (·.isTheorem) do return false
    if ← Meta.isEqnThm n then return false
    if let .str parent s := n then
      if s.startsWith "match_" && !(s.drop 6).toString.toNat?.isSome then
        return !n.hasMacroScopes && !n.isInternal && !isReservedName env n &&
          !(← isAutoDeclOrPrivate_Internal parent)
    return !(← isAutoDeclOrPrivate_Internal n)

end KayoPrelude.Audit
