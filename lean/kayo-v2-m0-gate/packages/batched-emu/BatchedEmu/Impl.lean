module

public import OptIR.Spec

public section
namespace BatchedEmu

open KayoPrelude CommonAbi

structure Emu where
  code : Prog
  reg : Option Nat
  mem : List Nat
  env : Prog
  deriving DecidableEq, Repr

inductive RRes where
  | next (reg : Option Nat) (mem : List Nat) (evs : List Ev)
  | done (o : Out Nat)
  deriving DecidableEq, Repr

inductive Cycle where
  | next (emu : Emu) (evs : List Ev)
  | done (o : Out Nat) (evs : List Ev)
  deriving DecidableEq, Repr

def regInstr : Instr → Option Nat → List Nat → RRes
  | .push n, some r, mem => .next (some n) (r :: mem) []
  | .push n, none, mem => .next (some n) mem []
  | .pop, some _, mem => .next none mem []
  | .pop, none, _ :: mem => .next none mem []
  | .add, some b, a :: mem => .next (some (a + b)) mem []
  | .add, none, b :: a :: mem => .next (some (a + b)) mem []
  | .div, some b, a :: mem => .next (some (a / b)) mem []
  | .div, none, b :: a :: mem => .next (some (a / b)) mem []
  | .out, some v, mem => .next (some v) mem [v]
  | .out, none, v :: mem => .next (some v) mem [v]
  | .fail c, _, _ => .done (.fail c)
  | _, _, _ => .done (.fail underflowCode)

def top : Option Nat → List Nat → Out Nat
  | some v, _ => .ok v
  | none, v :: _ => .ok v
  | none, [] => .stuck

def cycle1 : Emu → Cycle
  | ⟨[], reg, mem, _⟩ => .done (top reg mem) []
  | ⟨i :: rest, reg, mem, q⟩ =>
    match regInstr i reg mem with
    | .next reg' mem' es => .next ⟨rest, reg', mem', q⟩ es
    | .done o => .done o []

def cycle2 (e : Emu) : Cycle :=
  match cycle1 e with
  | .next e1 es1 =>
    match cycle1 e1 with
    | .next e2 es2 => .next e2 (es1 ++ es2)
    | .done o _ => .done o es1
  | .done o _ => .done o []

def emu : Sem Iface.empty abi Ev where
  St := Emu
  init q s := s = ⟨OptIR.opt q, none, [], q⟩
  step s es s' := cycle2 s = .next s' es
  ret q s es o := q = s.env ∧ cycle2 s = .done o es
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def run : Nat → Emu → Obs
  | 0, _ => ⟨[], .exhausted .fuel⟩
  | n + 1, e =>
    match cycle2 e with
    | .next e' es => let o := run n e'; ⟨es ++ o.events, o.result⟩
    | .done o es => ⟨es, .done o⟩

def boot (prog : Prog) : Obs := run (prog.length + 1) ⟨OptIR.opt prog, none, [], prog⟩

end BatchedEmu
