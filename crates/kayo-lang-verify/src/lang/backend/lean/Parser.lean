def cell (row col : Nat) : Nat :=
  let i := (row * cols + col) * digits
  (List.range digits).foldl (fun a d =>
    10*a + ((table[i+d]?.getD 48).toNat - 48)) 0

def choose (s : Nat) (t : String) : Option (Nat × Value) := do
  if let some (_, i) := literals.find? (fun p => p.1 == t) then
    let a := cell s i
    if a != 0 then return (a, .literal t)
  for (i, read) in tokens do
    let a := cell s i
    if a != 0 then
      if let some v := read t then return (a, v)
  none

-- A maximal punctuation token can close several nested types. Prefer the
-- whole token (including shifts), then the longest prefix the LR state accepts.
def lookahead (s : Nat) (ts : List String) : Option (Nat × Value × List String) := do
  match ts with
  | [] => return (cell s 0, .literal "", [])
  | t :: rest =>
    if let some (a, v) := choose s t then return (a, v, ts)
    let cs := t.toList
    for n in (List.range cs.length).reverse do
      if n > 0 then
        let pre := String.ofList (cs.take n)
        if let some (a, v) := choose s pre then
          return (a, v, pre :: String.ofList (cs.drop n) :: rest)
    none

def parseLoop : Nat → List Nat → List Value → List String → Option Value
  | 0, _, _, _ => none
  | n+1, states, vs, ts => do
    let s ← states.head?
    let (a, v, ts) ← lookahead s ts
    if a == 0 || a == 2 then none
    else if a == 1 then vs.head?
    else if a % 2 == 0 then parseLoop n ((a / 2 - 2) :: states) (v :: vs) ts.tail
    else
      let (lhs, count, reduceFn) ← reductions[a / 2 - 1]?
      let stack := states.drop count
      let top ← stack.head?
      let dest := cell top (termCount + lhs)
      if dest == 0 then none
      else
        let next ← reduceFn (vs.take count).reverse
        parseLoop n ((dest-1) :: stack) (next :: vs.drop count) ts
