module

@[expose] public section
namespace KayoPrelude

universe u v

inductive Out (α : Type u) where
  | ok : α → Out α
  | fail : UInt16 → Out α
  | stuck : Out α
  | undef : UInt16 → Out α
  deriving DecidableEq, Repr, BEq

namespace Out

variable {α : Type u} {β : Type v}

def tag : Out α → Nat
  | .ok _ => 0
  | .fail _ => 1
  | .stuck => 2
  | .undef _ => 3

def map (f : α → β) : Out α → Out β
  | .ok a => .ok (f a)
  | .fail c => .fail c
  | .stuck => .stuck
  | .undef l => .undef l

def bind (o : Out α) (f : α → Out β) : Out β :=
  match o with
  | .ok a => f a
  | .fail c => .fail c
  | .stuck => .stuck
  | .undef l => .undef l

def isOk : Out α → Bool
  | .ok _ => true
  | _ => false

theorem tag_lt (o : Out α) : o.tag < 4 := by
  cases o <;> simp [tag]

@[simp] theorem bind_ok (a : α) (f : α → Out β) : (Out.ok a).bind f = f a := rfl
@[simp] theorem bind_fail (c : UInt16) (f : α → Out β) : (Out.fail c).bind f = .fail c := rfl
@[simp] theorem bind_stuck (f : α → Out β) : (Out.stuck : Out α).bind f = .stuck := rfl
@[simp] theorem bind_undef (l : UInt16) (f : α → Out β) : (Out.undef l).bind f = .undef l := rfl

@[simp] theorem bind_ok_right (o : Out α) : o.bind Out.ok = o := by
  cases o <;> rfl

theorem bind_assoc {γ : Type u} (o : Out α) (f : α → Out β) (g : β → Out γ) :
    (o.bind f).bind g = o.bind (fun a => (f a).bind g) := by
  cases o <;> rfl

end Out

inductive ExhaustReason where
  | fuel
  | timeout
  | oom
  deriving DecidableEq, Repr, BEq

inductive Run (α : Type u) where
  | done : Out α → Run α
  | exhausted : ExhaustReason → Run α
  deriving DecidableEq, Repr, BEq

def KayoM (σ α : Type) : Type := σ → Out (α × σ)

namespace KayoM

variable {σ α β γ : Type}

def run (m : KayoM σ α) (s : σ) : Out (α × σ) := m s

protected def pure (a : α) : KayoM σ α := fun s => .ok (a, s)

protected def bind (m : KayoM σ α) (f : α → KayoM σ β) : KayoM σ β := fun s =>
  match m s with
  | .ok (a, s') => f a s'
  | .fail c => .fail c
  | .stuck => .stuck
  | .undef l => .undef l

protected def get : KayoM σ σ := fun s => .ok (s, s)

protected def set (s : σ) : KayoM σ Unit := fun _ => .ok ((), s)

protected def modify (f : σ → σ) : KayoM σ Unit := fun s => .ok ((), f s)

def fail (c : UInt16) : KayoM σ α := fun _ => .fail c

def stuck : KayoM σ α := fun _ => .stuck

def undef (l : UInt16) : KayoM σ α := fun _ => .undef l

def guard (b : Bool) (c : UInt16) : KayoM σ Unit :=
  if b then KayoM.pure () else fail c

def lift (o : Out α) : KayoM σ α := fun s =>
  match o with
  | .ok a => .ok (a, s)
  | .fail c => .fail c
  | .stuck => .stuck
  | .undef l => .undef l

instance : Monad (KayoM σ) where
  pure := KayoM.pure
  bind := KayoM.bind

@[ext] theorem ext {m n : KayoM σ α} (h : ∀ s, m s = n s) : m = n := funext h

@[simp] theorem pure_bind (a : α) (f : α → KayoM σ β) : (KayoM.pure a).bind f = f a := rfl

@[simp] theorem bind_pure (m : KayoM σ α) : m.bind KayoM.pure = m := by
  funext s
  simp only [KayoM.bind]
  cases m s with
  | ok p => cases p; rfl
  | fail c => rfl
  | stuck => rfl
  | undef l => rfl

theorem bind_assoc (m : KayoM σ α) (f : α → KayoM σ β) (g : β → KayoM σ γ) :
    (m.bind f).bind g = m.bind (fun a => (f a).bind g) := by
  funext s
  simp only [KayoM.bind]
  cases m s with
  | ok p => cases p; rfl
  | fail c => rfl
  | stuck => rfl
  | undef l => rfl

@[simp] theorem fail_bind (c : UInt16) (f : α → KayoM σ β) : (fail c : KayoM σ α).bind f = fail c := rfl
@[simp] theorem stuck_bind (f : α → KayoM σ β) : (stuck : KayoM σ α).bind f = stuck := rfl
@[simp] theorem undef_bind (l : UInt16) (f : α → KayoM σ β) : (undef l : KayoM σ α).bind f = undef l := rfl

@[simp] theorem get_bind_run (f : σ → KayoM σ β) (s : σ) : (KayoM.get.bind f) s = f s s := rfl
@[simp] theorem set_bind_run (s' : σ) (f : Unit → KayoM σ β) (s : σ) :
    ((KayoM.set s').bind f) s = f () s' := rfl
@[simp] theorem modify_bind_run (g : σ → σ) (f : Unit → KayoM σ β) (s : σ) :
    ((KayoM.modify g).bind f) s = f () (g s) := rfl

theorem set_get (s : σ) : (KayoM.set s).bind (fun _ => KayoM.get) = (KayoM.set s).bind (fun _ => KayoM.pure s) := rfl
theorem get_set : (KayoM.get : KayoM σ σ).bind KayoM.set = KayoM.pure () := rfl
theorem set_set (s t : σ) : (KayoM.set s).bind (fun _ => KayoM.set t) = KayoM.set t := rfl
theorem modify_eq (g : σ → σ) : KayoM.modify g = KayoM.get.bind (fun s => KayoM.set (g s)) := rfl

@[simp] theorem guard_true (c : UInt16) : (guard true c : KayoM σ Unit) = KayoM.pure () := rfl
@[simp] theorem guard_false (c : UInt16) : (guard false c : KayoM σ Unit) = fail c := rfl

theorem bind_undef_left_to_right (l l' : UInt16) (f : α → KayoM σ β) :
    ((undef l : KayoM σ α).bind f).bind (fun _ => (undef l' : KayoM σ γ)) = undef l := rfl

theorem bind_eq_ok {m : KayoM σ α} {f : α → KayoM σ β} {s s' : σ} {b : β}
    (h : (m.bind f) s = .ok (b, s')) : ∃ a t, m s = .ok (a, t) ∧ f a t = .ok (b, s') := by
  simp only [KayoM.bind] at h
  cases hm : m s with
  | ok p => cases p with | mk a t => rw [hm] at h; exact ⟨a, t, rfl, h⟩
  | fail c => rw [hm] at h; cases h
  | stuck => rw [hm] at h; cases h
  | undef l => rw [hm] at h; cases h

instance : LawfulMonad (KayoM σ) := LawfulMonad.mk'
  (id_map := fun x => bind_pure x)
  (pure_bind := fun a f => pure_bind a f)
  (bind_assoc := fun m f g => bind_assoc m f g)

end KayoM

end KayoPrelude
