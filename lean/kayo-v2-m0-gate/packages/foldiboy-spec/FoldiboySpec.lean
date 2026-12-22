module

public import KayoPrelude.V2

@[expose] public section
namespace Foldiboy.Spec

open KayoPrelude

abbrev Rom := List UInt8

structure Cpu where
  a : UInt8
  b : UInt8
  z : Bool
  pc : UInt16
  deriving DecidableEq, Repr

structure IoWrite where
  port : UInt8
  value : UInt8
  deriving DecidableEq, Repr

def gbAbi : Iface := ⟨Rom, fun _ => Cpu⟩

def illegalOpcode : UInt16 := 1

def Cpu.reset : Cpu := ⟨0x01, 0x00, true, 0⟩

def fetch (rom : Rom) (pc : UInt16) : UInt8 := rom.getD pc.toNat 0xFF

inductive Res where
  | next (cpu : Cpu) (evs : List IoWrite)
  | halt
  | trap (code : UInt16)
  deriving DecidableEq, Repr

def alu (cpu : Cpu) (v : UInt8) (len : UInt16) : Res :=
  .next { cpu with a := v, z := v == 0, pc := cpu.pc + len } []

def signExtend (e : UInt8) : UInt16 :=
  if e < 0x80 then e.toUInt16 else e.toUInt16 + 0xFF00

def exec (rom : Rom) (cpu : Cpu) : Res :=
  let imm := fetch rom (cpu.pc + 1)
  match fetch rom cpu.pc with
  | 0x00 => .next { cpu with pc := cpu.pc + 1 } []
  | 0x06 => .next { cpu with b := imm, pc := cpu.pc + 2 } []
  | 0x20 => .next { cpu with pc := if cpu.z then cpu.pc + 2 else cpu.pc + 2 + signExtend imm } []
  | 0x76 => .halt
  | 0x80 => alu cpu (cpu.a + cpu.b) 1
  | 0xC6 => alu cpu (cpu.a + imm) 2
  | 0xD6 => alu cpu (cpu.a - imm) 2
  | 0xE0 => .next { cpu with pc := cpu.pc + 2 } [⟨imm, cpu.a⟩]
  | 0xEE => alu cpu (cpu.a ^^^ imm) 2
  | _ => .trap illegalOpcode

def hardware : Sem Iface.empty gbAbi IoWrite where
  St := Rom × Cpu
  init q s := s = (q, Cpu.reset)
  step s es s' := s'.1 = s.1 ∧ exec s.1 s.2 = .next s'.2 es
  ret q s es o := q = s.1 ∧ es = [] ∧ exec s.1 s.2 = .halt ∧ o = .ok s.2
  abort s es c := es = [] ∧ exec s.1 s.2 = .trap c
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

structure Obs where
  events : List IoWrite
  result : Run Cpu
  deriving DecidableEq, Repr

def run : Nat → Rom → Cpu → Obs
  | 0, _, _ => ⟨[], .exhausted .fuel⟩
  | n + 1, rom, cpu =>
    match exec rom cpu with
    | .next cpu' es => let o := run n rom cpu'; ⟨es ++ o.events, o.result⟩
    | .halt => ⟨[], .done (.ok cpu)⟩
    | .trap c => ⟨[], .done (.fail c)⟩

def boot (instructions : Nat) (rom : Rom) : Obs := run instructions rom Cpu.reset

def Obs.agrees (x y : Obs) : Bool :=
  match x.result, y.result with
  | .done _, .done _ => x == y
  | _, _ => true

def Obs.eventBeforeTrap (x : Obs) : Bool :=
  !x.events.isEmpty && x.result == .done (.fail illegalOpcode)

def opcodes : List UInt8 := [0x00, 0x06, 0x20, 0x76, 0x80, 0xC6, 0xD6, 0xE0, 0xEE, 0xD3]

def trapRom : Rom := [0xE0, 0x01, 0xD3]

def trapEvent : IoWrite := ⟨0x01, 0x01⟩

structure LooseAbortSim {E F : Iface} {Ev : Type} (impl spec : Sem E F Ev) where
  R : impl.St → spec.St → Prop
  init_sim : ∀ q s1, impl.init q s1 → ∃ s2, spec.init q s2 ∧ R s1 s2
  abort_sim : ∀ s1 s2 es c, R s1 s2 → impl.abort s1 es c → spec.abort s2 es c

end Foldiboy.Spec
