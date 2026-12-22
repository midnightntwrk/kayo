module

public import CryptoSpec.Abi

@[expose] public section
namespace CryptoSpec

open KayoPrelude

inductive Src where
  | msg
  | modulus
  | key
  deriving DecidableEq, Repr

def Src.read (q : Req) : Src → Nat
  | .msg => q.pubIo.msg
  | .modulus => q.pubIo.modulus
  | .key => q.key

inductive Instr where
  | push (n : Nat)
  | pop
  | add
  | mul
  | div
  | load (src : Src)
  | hash
  | out
  | tick
  | guard (code : UInt16)
  | fail (code : UInt16)
  deriving DecidableEq, Repr

abbrev Prog := List Instr

inductive IRes where
  | next (stk : List Nat) (evs : List Ev)
  | done (o : Out UInt16)
  deriving DecidableEq, Repr

def stepInstr (H : Hash) (onDivZero : List Nat → IRes) (q : Req) : Instr → List Nat → IRes
  | .push n, stk => .next (n :: stk) []
  | .pop, _ :: stk => .next stk []
  | .add, b :: a :: stk => .next ((a + b) :: stk) []
  | .mul, b :: a :: stk => .next ((a * b) :: stk) []
  | .div, b :: a :: stk => if b = 0 then onDivZero stk else .next ((a / b) :: stk) []
  | .load src, stk => .next (src.read q :: stk) []
  | .hash, v :: stk => .next (commitDigest H v :: stk) []
  | .out, v :: stk => .next stk [.out v]
  | .tick, stk => .next stk [.cycle]
  | .guard c, v :: stk => if v = 0 then .done (.fail c) else .next stk []
  | .fail c, _ => .done (.fail c)
  | _, _ => .done (.fail underflowCode)

def finish : List Nat → Out UInt16
  | v :: _ => .ok (UInt16.ofNat v)
  | [] => .stuck

structure Cfg where
  code : Prog
  stk : List Nat
  env : Req
  deriving DecidableEq, Repr

inductive Res where
  | next (cfg : Cfg) (evs : List Ev)
  | done (o : Out UInt16)
  deriving DecidableEq, Repr

def exec (H : Hash) (onDivZero : List Nat → IRes) : Cfg → Res
  | ⟨[], stk, _⟩ => .done (finish stk)
  | ⟨i :: rest, stk, q⟩ =>
    match stepInstr H onDivZero q i stk with
    | .next stk' es => .next ⟨rest, stk', q⟩ es
    | .done o => .done o

def machine (H : Hash) (onDivZero : List Nat → IRes) (code : Prog) : Sem Iface.empty abi Ev where
  St := Cfg
  init q s := s = ⟨code, [], q⟩
  step s es s' := exec H onDivZero s = .next s' es
  ret q s es o := q = s.env ∧ es = [] ∧ exec H onDivZero s = .done o
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

theorem machine_total (H : Hash) (onDivZero : List Nat → IRes) (code : Prog) :
    (machine H onDivZero code).Total where
  init_total q _ := ⟨⟨code, [], q⟩, rfl⟩
  progress s _ := by
    cases h : exec H onDivZero s with
    | next s' es => exact .inl ⟨es, s', h⟩
    | done o => exact .inr ⟨[], .ret s.env o, s, .ret ⟨rfl, rfl, h⟩⟩
  receptive _ _ q := q.elim

theorem machine_det (H : Hash) (onDivZero : List Nat → IRes) (code : Prog) :
    (machine H onDivZero code).Det where
  init_det _ _ _ h1 h2 := h1.trans h2.symm
  step_det s es1 s1 es2 s2 h1 h2 := by
    have e1 : exec H onDivZero s = .next s1 es1 := h1
    have e2 : exec H onDivZero s = .next s2 es2 := h2
    cases e1.symm.trans e2
    exact ⟨rfl, rfl⟩
  term_det s es1 k1 s1 es2 k2 s2 h1 h2 := by
    cases h1 with
    | abort h => exact h.elim
    | call h => exact h.elim
    | ret h1 =>
      cases h2 with
      | abort h => exact h.elim
      | call h => exact h.elim
      | ret h2 =>
        obtain ⟨rfl, rfl, d1⟩ := h1
        obtain ⟨rfl, rfl, d2⟩ := h2
        cases d1.symm.trans d2
        exact ⟨rfl, rfl, rfl⟩
  step_term s es s' et k s'' h1 h2 := by
    have e1 : exec H onDivZero s = .next s' es := h1
    cases h2 with
    | abort h => exact h.elim
    | call h => exact h.elim
    | ret h => cases e1.symm.trans h.2.2
  after_det q := q.elim

def run (H : Hash) (onDivZero : List Nat → IRes) : Prog → List Nat → Req → Obs
  | [], stk, _ => ⟨[], finish stk⟩
  | i :: rest, stk, q =>
    match stepInstr H onDivZero q i stk with
    | .next stk' es => let o := run H onDivZero rest stk' q; ⟨es ++ o.events, o.out⟩
    | .done o => ⟨[], o⟩

def Cfg.run (H : Hash) (onDivZero : List Nat → IRes) (c : Cfg) : Obs :=
  CryptoSpec.run H onDivZero c.code c.stk c.env

section Run

variable {H : Hash} {dz : List Nat → IRes} {code : Prog}

theorem run_next {c c' : Cfg} {es : List Ev} (h : exec H dz c = .next c' es) :
    c.run H dz = ⟨es ++ (c'.run H dz).events, (c'.run H dz).out⟩ := by
  obtain ⟨code, stk, q⟩ := c
  cases code with
  | nil => cases h
  | cons i rest =>
    simp only [exec] at h
    split at h
    · rename_i hi
      cases h
      simp [Cfg.run, CryptoSpec.run, hi]
    · cases h

theorem run_done {c : Cfg} {o : Out UInt16} (h : exec H dz c = .done o) :
    c.run H dz = ⟨[], o⟩ := by
  obtain ⟨code, stk, q⟩ := c
  cases code with
  | nil =>
    cases h
    rfl
  | cons i rest =>
    simp only [exec] at h
    split at h
    · cases h
    · rename_i hi
      cases h
      simp [Cfg.run, CryptoSpec.run, hi]

theorem exec_env {c c' : Cfg} {es : List Ev} (h : exec H dz c = .next c' es) : c'.env = c.env := by
  obtain ⟨code, stk, q⟩ := c
  cases code with
  | nil => cases h
  | cons i rest =>
    simp only [exec] at h
    split at h
    · cases h
      rfl
    · cases h

theorem reachFrom_env {q : Req} {s : (machine H dz code).St}
    (h : (machine H dz code).ReachFrom q s) : Cfg.env s = q := by
  induction h with
  | init _ hi =>
    have hi : _ = Cfg.mk code [] q := hi
    rw [hi]
  | step _ hs ih => exact (exec_env hs).trans ih
  | afterCall _ hc _ _ => exact hc.elim

theorem machine_layerCompat {F : Iface} (hi : Sem abi F Ev) :
    Sem.LayerCompat hi (machine H dz code) :=
  .ofPinned (fun _ _ _ _ _ _ => True.intro)
    (fun _ _ _ _ _ hl hret => hret.1.trans (reachFrom_env hl))

theorem steps_run {s s' : (machine H dz code).St} {es : List Ev}
    (h : (machine H dz code).Steps s es s') :
    Cfg.run H dz s = ⟨es ++ (Cfg.run H dz s').events, (Cfg.run H dz s').out⟩ := by
  induction h with
  | refl s => rfl
  | cons hs _ he ih =>
    subst he
    rw [run_next hs, ih, List.append_assoc]

theorem endsWith_events {s s' : (machine H dz code).St} {es : List Ev} {k : End Iface.empty abi}
    (h : (machine H dz code).EndsWith s es k s') : es = (Cfg.run H dz s).events := by
  cases h with
  | intro hs ht he =>
    cases ht with
    | ret hr =>
      obtain ⟨_, rfl, hd⟩ := hr
      subst he
      rw [steps_run hs, run_done hd]
    | abort ha => exact ha.elim
    | call hc => exact hc.elim

theorem endsWith_kind {L : Type} {s s' : (machine H dz code).St} {es : List Ev}
    {k : End Iface.empty abi} (h : (machine H dz code).EndsWith s es k s') :
    (k.obs : RunObs Iface.empty L) = .ret := by
  cases h with
  | intro _ ht _ =>
    cases ht with
    | ret _ => rfl
    | abort ha => exact ha.elim
    | call hc => exact hc.elim

theorem endsWith_run {s s' : (machine H dz code).St} {es : List Ev} {q : Req} {o : Out UInt16}
    (h : (machine H dz code).EndsWith s es (.ret q o) s') : Cfg.run H dz s = ⟨es, o⟩ := by
  cases h with
  | intro hs ht he =>
    cases ht with
    | ret hr =>
      obtain ⟨_, rfl, hd⟩ := hr
      subst he
      rw [steps_run hs, run_done hd]

theorem run_endsWith (c : Cfg) :
    ∃ c', (machine H dz code).EndsWith c (c.run H dz).events (.ret c.env (c.run H dz).out) c' := by
  obtain ⟨prog, stk, env⟩ := c
  induction prog generalizing stk with
  | nil => exact ⟨_, .ofTerm (.ret (S := machine H dz code) ⟨rfl, rfl, rfl⟩)⟩
  | cons i rest ih =>
    cases hx : exec H dz ⟨i :: rest, stk, env⟩ with
    | done o =>
      rw [run_done hx]
      exact ⟨_, .ofTerm (.ret (S := machine H dz code) ⟨rfl, rfl, hx⟩)⟩
    | next c' es =>
      rw [run_next hx]
      have hc : ∃ stk', c' = ⟨rest, stk', env⟩ := by
        simp only [exec] at hx
        split at hx
        · cases hx
          exact ⟨_, rfl⟩
        · cases hx
      obtain ⟨stk', rfl⟩ := hc
      obtain ⟨c'', he⟩ := ih stk'
      exact ⟨c'', .prepend (.single (S := machine H dz code) hx) he⟩

end Run

end CryptoSpec
