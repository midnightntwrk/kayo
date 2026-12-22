module

public import KayoPrelude.V2

@[expose] public section
namespace CommonAbi

open KayoPrelude

inductive Instr where
  | push (n : Nat)
  | pop
  | add
  | div
  | out
  | fail (code : UInt16)
  deriving DecidableEq, Repr

abbrev Prog := List Instr

abbrev Ev := Nat

def abi : Iface := ⟨Prog, fun _ => Nat⟩

def divZeroCode : UInt16 := 0xD0

def underflowCode : UInt16 := 0xF1

inductive IRes where
  | next (stk : List Nat) (evs : List Ev)
  | done (o : Out Nat)
  deriving DecidableEq, Repr

def stepInstr (onDivZero : List Nat → IRes) : Instr → List Nat → IRes
  | .push n, stk => .next (n :: stk) []
  | .pop, _ :: stk => .next stk []
  | .add, b :: a :: stk => .next ((a + b) :: stk) []
  | .div, b :: a :: stk => if b = 0 then onDivZero stk else .next ((a / b) :: stk) []
  | .out, v :: stk => .next (v :: stk) [v]
  | .fail c, _ => .done (.fail c)
  | _, _ => .done (.fail underflowCode)

def finish : List Nat → Out Nat
  | v :: _ => .ok v
  | [] => .stuck

structure Cfg where
  code : Prog
  stk : List Nat
  env : Prog
  deriving DecidableEq, Repr

inductive Res where
  | next (cfg : Cfg) (evs : List Ev)
  | done (o : Out Nat)
  deriving DecidableEq, Repr

def exec (onDivZero : List Nat → IRes) : Cfg → Res
  | ⟨[], stk, _⟩ => .done (finish stk)
  | ⟨i :: rest, stk, q⟩ =>
    match stepInstr onDivZero i stk with
    | .next stk' es => .next ⟨rest, stk', q⟩ es
    | .done o => .done o

def machine (onDivZero : List Nat → IRes) (compile : Prog → Prog) : Sem Iface.empty abi Ev where
  St := Cfg
  init q s := s = ⟨compile q, [], q⟩
  step s es s' := exec onDivZero s = .next s' es
  ret q s es o := q = s.env ∧ es = [] ∧ exec onDivZero s = .done o
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

theorem machine_total (onDivZero : List Nat → IRes) (compile : Prog → Prog) :
    (machine onDivZero compile).Total where
  init_total q _ := ⟨⟨compile q, [], q⟩, rfl⟩
  progress s _ := by
    cases h : exec onDivZero s with
    | next s' es => exact .inl ⟨es, s', h⟩
    | done o => exact .inr ⟨[], .ret s.env o, s, .ret ⟨rfl, rfl, h⟩⟩
  receptive _ _ q := q.elim

structure Obs where
  events : List Ev
  result : Run Nat
  deriving DecidableEq, Repr

def runCfg (onDivZero : List Nat → IRes) : Nat → Cfg → Obs
  | 0, _ => ⟨[], .exhausted .fuel⟩
  | n + 1, cfg =>
    match exec onDivZero cfg with
    | .next cfg' es => let o := runCfg onDivZero n cfg'; ⟨es ++ o.events, o.result⟩
    | .done o => ⟨[], .done o⟩

def Obs.refines (impl spec : Obs) : Bool :=
  match spec.result with
  | .done (.undef l) => l == divZeroCode && spec.events.isPrefixOf impl.events
  | .done _ => impl == spec
  | .exhausted _ => true

end CommonAbi
