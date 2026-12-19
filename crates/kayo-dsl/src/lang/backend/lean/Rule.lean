inductive KayoRule (α : Type) where
  | ok : α → KayoRule α
  | propNone : KayoRule α
  | refused : String → KayoRule α
  | timeout : KayoRule α

instance : Monad KayoRule where
  pure := .ok
  bind r k := match r with
    | .ok v => k v
    | .propNone => .propNone
    | .refused c => .refused c
    | .timeout => .timeout

instance : KayoLift KayoRule where
  kLift
    | .ok v => .ok v
    | .refused c => .refused c
  kRefuse := .refused

def KayoRule.lift {α : Type} : Outcome α → KayoRule α
  | .ok v => .ok v
  | .timeout => .timeout
  | .refused c => .refused c

def KayoRule.unwrap {α : Type} : Option α → KayoRule α
  | some v => .ok v
  | none => .propNone

def kayoDispatch {α : Type} (r : KayoRule α) (rest : Unit → KayoRule α) : KayoRule α :=
  match r with
  | .propNone => rest ()
  | other => other

theorem kayoDispatch_ok {α : Type} {r : KayoRule α} {rest : Unit → KayoRule α} {v : α} :
    kayoDispatch r rest = .ok v ↔ r = .ok v ∨ r = .propNone ∧ rest () = .ok v := by
  cases r <;> simp [kayoDispatch]

theorem kayoDispatch_refused {α : Type} {r : KayoRule α} {rest : Unit → KayoRule α} {c : String} :
    kayoDispatch r rest = .refused c ↔ r = .refused c ∨ r = .propNone ∧ rest () = .refused c := by
  cases r <;> simp [kayoDispatch]

theorem kayoDispatch_timeout {α : Type} {r : KayoRule α} {rest : Unit → KayoRule α} :
    kayoDispatch r rest = .timeout ↔ r = .timeout ∨ r = .propNone ∧ rest () = .timeout := by
  cases r <;> simp [kayoDispatch]
