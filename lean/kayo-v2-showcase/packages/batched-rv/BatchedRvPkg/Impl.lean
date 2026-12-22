module

public import OptIrPkg.Spec

@[expose] public section
namespace BatchedRvPkg

open KayoPrelude CryptoSpec OptIrPkg

structure Emu where
  code : Prog
  reg : Option Nat
  mem : List Nat
  env : Req
  deriving DecidableEq, Repr

inductive RRes where
  | next (reg : Option Nat) (mem : List Nat) (evs : List Ev)
  | done (o : Out UInt16)
  deriving DecidableEq, Repr

inductive Cycle where
  | next (emu : Emu) (evs : List Ev)
  | done (o : Out UInt16) (evs : List Ev)
  deriving DecidableEq, Repr

def regInstr (H : Hash) (q : Req) : Instr → Option Nat → List Nat → RRes
  | .push n, some r, mem => .next (some n) (r :: mem) []
  | .push n, none, mem => .next (some n) mem []
  | .pop, some _, mem => .next none mem []
  | .pop, none, _ :: mem => .next none mem []
  | .add, some b, a :: mem => .next (some (a + b)) mem []
  | .add, none, b :: a :: mem => .next (some (a + b)) mem []
  | .mul, some b, a :: mem => .next (some (a * b)) mem []
  | .mul, none, b :: a :: mem => .next (some (a * b)) mem []
  | .div, some b, a :: mem => .next (some (a / b)) mem []
  | .div, none, b :: a :: mem => .next (some (a / b)) mem []
  | .load src, some r, mem => .next (some (src.read q)) (r :: mem) []
  | .load src, none, mem => .next (some (src.read q)) mem []
  | .hash, some v, mem => .next (some (commitDigest H v)) mem []
  | .hash, none, v :: mem => .next (some (commitDigest H v)) mem []
  | .out, some v, mem => .next none mem [.out v]
  | .out, none, v :: mem => .next none mem [.out v]
  | .tick, reg, mem => .next reg mem [.cycle]
  | .guard c, some v, mem => if v = 0 then .done (.fail c) else .next none mem []
  | .guard c, none, v :: mem => if v = 0 then .done (.fail c) else .next none mem []
  | .fail c, _, _ => .done (.fail c)
  | _, _, _ => .done (.fail underflowCode)

def top : Option Nat → List Nat → Out UInt16
  | some v, _ => .ok (UInt16.ofNat v)
  | none, v :: _ => .ok (UInt16.ofNat v)
  | none, [] => .stuck

def cycle1 (H : Hash) : Emu → Cycle
  | ⟨[], reg, mem, _⟩ => .done (top reg mem) []
  | ⟨i :: rest, reg, mem, q⟩ =>
    match regInstr H q i reg mem with
    | .next reg' mem' es => .next ⟨rest, reg', mem', q⟩ es
    | .done o => .done o []

def cycle2 (H : Hash) (e : Emu) : Cycle :=
  match cycle1 H e with
  | .next e1 es1 =>
    match cycle1 H e1 with
    | .next e2 es2 => .next e2 (es1 ++ es2)
    | .done o _ => .done o es1
  | .done o _ => .done o []

def emu (H : Hash) (code : Prog) : Sem Iface.empty abi Ev where
  St := Emu
  init q s := s = ⟨code, none, [], q⟩
  step s es s' := cycle2 H s = .next s' es
  ret q s es o := q = s.env ∧ cycle2 H s = .done o es
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

theorem cycle1_env {H : Hash} {e e' : Emu} {es : List Ev} (h : cycle1 H e = .next e' es) :
    e'.env = e.env := by
  obtain ⟨code, reg, mem, q⟩ := e
  cases code with
  | nil => cases h
  | cons i rest =>
    simp only [cycle1] at h
    split at h
    · cases h
      rfl
    · cases h

theorem cycle2_env {H : Hash} {e e' : Emu} {es : List Ev} (h : cycle2 H e = .next e' es) :
    e'.env = e.env := by
  simp only [cycle2] at h
  split at h
  · rename_i e1 es1 h1
    split at h
    · rename_i e2 es2 h2
      cases h
      exact (cycle1_env h2).trans (cycle1_env h1)
    · cases h
  · cases h

def boot (q : Req) : Emu := ⟨opt macProg, none, [], q⟩

def batched (H : Hash) : Sem Iface.empty abi Ev := emu H (opt macProg)

def disclosed (H : Hash) (e : Emu) : Disclosed := (e.env.pubIo, commitDigest H e.env.key)

def trapReq : Req := ⟨⟨0, 1⟩, 5⟩

end BatchedRvPkg
