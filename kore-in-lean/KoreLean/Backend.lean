import KoreLean.Source
import KoreLean.Builtins.Equality
import KoreLean.Builtins.Arithmetic

namespace KoreLean

/-- Compile the host once for the selected request. The logical hooks
    are independent of any indexes the implementation builds. -/
structure Backend where
  hooks : Signature → Choice → Theory
  compile : Request → Builtin.Plugin

/-- The specification is that of the plugin. Only answers are removed. -/
def Builtin.Plugin.withhold (p : Builtin.Plugin) (skip : Builtin.Call → Bool) : Builtin.Plugin :=
  ⟨p.spec, fun sig rs c => if skip c then .unknown else p.host sig rs c⟩

namespace Backend

open Builtin

/-- Construct a standard without silently choosing any policy. -/
def standard (b : Backend) (admissible : Choice → Prop)
    (conventions : Signature → Choice → Theory)
    (priority : Choice → Formula → Option Nat) : Standard :=
  ⟨admissible, b.hooks, conventions, priority⟩

def basic : Backend := ⟨defaultPlugin.spec, fun _ => defaultPlugin⟩

def indexed : Backend where
  hooks := fun sig choice M => defaultPlugin.spec sig choice M ∧ Equality.Operations sig M
  compile := fun x =>
    let ctx := Exec.Context.make x defaultHost
    defaultPlugin.combine (Equality.extension (Equality.Cache.ofContext ctx))

/-- Extra hooks are consulted on unknown calls only. -/
def extend (b : Backend) (plugin : Plugin) : Backend where
  hooks := fun sig c M => b.hooks sig c M ∧ plugin.spec sig c M
  compile := fun x => (b.compile x).combine plugin

/-- A request may withhold calls of its compiled host. The hook theory
    does not see the request, and an unknown answer is always correct.
    What the request writes is read once, as data, before any call. -/
def scope {α : Type} (b : Backend) (read : Request → α) (skip : α → Call → Bool) : Backend where
  hooks := b.hooks
  compile := fun x =>
    let written := read x
    (b.compile x).withhold (skip written)

/-- The arithmetic extension used in the command-line backend. -/
def cli := indexed.extend arithmeticPlugin

def host (b : Backend) (x : Request) : Host := (b.compile x).host

def evaluate (b : Backend) : Evaluator := fun x => Exec.evaluator (b.host x) x

/-- The CLI and Lean clients share the same run and replay operations.
    Surface syntax is checked before any host indexes are constructed. -/
def runSource (b : Backend) := Exec.runSourceWith b.host

def verifySource (b : Backend) := Exec.verifySourceWith b.host

end Backend
end KoreLean
