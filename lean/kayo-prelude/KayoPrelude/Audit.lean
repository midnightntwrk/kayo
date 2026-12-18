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

private def sortedDeps (c : ConstantInfo) : Array Name :=
  (dependencies c).toArray.qsort Name.lt

private def computeClosureHashes (roots : Array Name) : CoreM (Std.HashMap Name String) := do
  let env ← getEnv
  let sortedRoots := roots.qsort Name.lt
  let bound := env.header.moduleData.foldl (fun n d => n + d.constNames.size) 0
  let mut nodes : Array Name := #[]
  let mut idxOf : Std.HashMap Name Nat := {}
  for r in sortedRoots do
    unless idxOf.contains r do
      idxOf := idxOf.insert r nodes.size
      nodes := nodes.push r
  let mut declKeys : Array String := #[]
  let mut adj : Array (Array Nat) := #[]
  for i in [:bound] do
    if h : i < nodes.size then
      let n := nodes[i]
      let some c := env.find? n | throwError "missing dependency {n}"
      declKeys := declKeys.push (declarationKey c)
      let mut outs : Array Nat := #[]
      for dep in sortedDeps c do
        let depIdx ← match idxOf[dep]? with
          | some j => pure j
          | none =>
            let j := nodes.size
            idxOf := idxOf.insert dep j
            nodes := nodes.push dep
            pure j
        outs := outs.push depIdx
      adj := adj.push outs
    else break
  let nCount := nodes.size
  unless declKeys.size == nCount do throwError "incomplete dependency closure"
  let mut revAdj : Array (Array Nat) := Array.replicate nCount #[]
  let mut edgeCount : Nat := 0
  for u in [:nCount] do
    let outs := adj[u]!
    edgeCount := edgeCount + outs.size
    for v in outs do
      revAdj := revAdj.modify v (·.push u)
  -- Kosaraju pass 1: iterative DFS finish order on `adj`.
  let mut visited : Array Bool := Array.replicate nCount false
  let mut order : Array Nat := #[]
  let dfsLimit := edgeCount + 2 * nCount + 2
  for s in [:nCount] do
    if !visited[s]! then
      let mut stack : Array (Nat × Bool) := #[(s, false)]
      for _ in [:dfsLimit] do
        if let some (u, expanded) := stack.back? then
          stack := stack.pop
          if expanded then
            order := order.push u
          else if !visited[u]! then
            visited := visited.set! u true
            stack := stack.push (u, true)
            for v in adj[u]! do
              if !visited[v]! then
                stack := stack.push (v, false)
        else break
  -- Kosaraju pass 2: iterative BFS on `revAdj` in reverse finish order.
  -- Components are emitted in topological order (`u -> v` implies `compOf[u] <= compOf[v]`).
  let mut compOf : Array Nat := Array.replicate nCount nCount
  let mut comps : Array (Array Nat) := #[]
  let mut compRep : Array Name := #[]
  for k in [:order.size] do
    let s := order[order.size - 1 - k]!
    if compOf[s]! == nCount then
      let cid := comps.size
      compOf := compOf.set! s cid
      let mut members : Array Nat := #[s]
      for i in [:nCount] do
        if h : i < members.size then
          let u := members[i]
          for v in revAdj[u]! do
            if compOf[v]! == nCount then
              compOf := compOf.set! v cid
              members := members.push v
        else break
      let sortedMembers := members.qsort (fun a b => Name.lt nodes[a]! nodes[b]!)
      comps := comps.push sortedMembers
      compRep := compRep.push nodes[sortedMembers[0]!]!
  -- Compute Merkle-DAG closure hash per SCC in reverse topological order (children before parents).
  let numComps := comps.size
  let mut sccHash : Array String := Array.replicate numComps ""
  for k in [:numComps] do
    let cid := numComps - 1 - k
    let members := comps[cid]!
    let mut parts : Array String := #[]
    let mut childSet : Std.HashSet Nat := {}
    for u in members do
      parts := parts.push declKeys[u]!
      for v in adj[u]! do
        let c2 := compOf[v]!
        if c2 != cid then
          childSet := childSet.insert c2
    let sortedChildren := childSet.toArray.qsort (fun a b => Name.lt compRep[a]! compRep[b]!)
    for c2 in sortedChildren do
      parts := parts.push s!"dep {nameKey compRep[c2]!} {sccHash[c2]!}"
    let payload := String.intercalate "\n" parts.toList ++ "\n"
    sccHash := sccHash.set! cid (sha256 payload.toUTF8)
  let mut out : Std.HashMap Name String := {}
  for r in sortedRoots do
    let some u := idxOf[r]? | throwError "missing root {r}"
    out := out.insert r sccHash[compOf[u]!]!
  return out

def rootFingerprint (root : Name) : CoreM String := do
  let hashes ← computeClosureHashes #[root]
  let some h := hashes[root]? | throwError "missing root {root}"
  return h

def fingerprint (roots : Array Name) : CoreM String := do
  let sorted := roots.qsort Name.lt
  let header := s!"roots {String.join (sorted.toList.map nameKey)}"
  let hashes ← computeClosureHashes sorted
  let mut lines := #[]
  for r in sorted do
    let some closureSha := hashes[r]? | throwError "missing root {r}"
    lines := lines.push s!"{r} {closureSha}"
  let body := String.intercalate "\n" lines.toList ++ "\n"
  let summary := s!"{header}\n{body}"
  return s!"kayo-freeze/v3\n{header}\nsha256 {sha256 summary.toUTF8}\n{body}"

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
