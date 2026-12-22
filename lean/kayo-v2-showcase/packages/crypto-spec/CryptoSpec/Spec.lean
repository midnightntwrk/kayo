module

public import CryptoSpec.Machine
public import CryptoSpec.Domain

@[expose] public section
namespace CryptoSpec

open KayoPrelude

def undefDiv : List Nat → IRes := fun _ => .done (.undef divZeroCode)

def macProg : Prog := [
  .tick, .load .msg, .load .key, .hash, .out, .guard msgZeroCode,
  .tick, .load .key, .load .msg, .add, .push 3, .push 4, .add, .mul,
  .push 9, .pop, .load .modulus, .div,
  .tick, .push 6, .push 3, .div, .add]

def stage0 (H : Hash) : Sem Iface.empty abi Ev := machine H undefDiv macProg

theorem stage0_total (H : Hash) : (stage0 H).Total := machine_total H undefDiv macProg

def disclosed (H : Hash) (s : Cfg) : Disclosed := (s.env.pubIo, commitDigest H s.env.key)

def macTag (q : Req) : UInt16 := UInt16.ofNat ((q.key + q.pubIo.msg) * 7 / q.pubIo.modulus + 2)

def macSpec (q : Req) : Out UInt16 :=
  if q.pubIo.msg = 0 then .fail msgZeroCode
  else if q.pubIo.modulus = 0 then .undef divZeroCode
  else .ok (macTag q)

def publicTrace (d : Disclosed) : List Ev :=
  if d.1.msg = 0 then [.cycle, .out d.2]
  else if d.1.modulus = 0 then [.cycle, .out d.2, .cycle]
  else [.cycle, .out d.2, .cycle, .cycle]

def UBFree (q : Req) : Prop := q.pubIo.modulus ≠ 0

abbrev allowUndef : UInt16 → Prop := (· = divZeroCode)

end CryptoSpec
