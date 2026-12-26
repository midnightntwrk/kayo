import KoreLean.Theory.Lower
import KoreLean.Interpreter.Facts
import KoreLean.Proofs.WrittenProfiles

namespace KoreLean

namespace Overloads

variable (edge : String → String → Prop) (heads : List String) (m : String)

def Common : Prop := ∀ h ∈ heads, Path edge m h

def Greatest : Prop :=
  Common edge heads m ∧ ∀ n, Common edge heads n → Path edge n m

/-- A greatest lower bound must be unique as a name, even when the
    overload graph has cycles. The evaluator also needs its own reduction
    among the applicable candidates. -/
def Eligible : Prop :=
  m ∈ heads ∧ Greatest edge heads m ∧ ∀ n, Greatest edge heads n → n = m

end Overloads

namespace Exec.Context

open Overloads

variable {ctx : Context} {heads : List String} {m : String}

theorem overloadEdges {x : Request} {host : Builtin.Host} {a b : String} :
    (a, b) ∈ (make x host).info.overloads ↔ OverloadEdge x.signature a b := by
  change (a, b) ∈ (x.signature.axioms.flatMap overloadPairs).eraseDups ↔ _
  simp only [OverloadEdge, List.mem_eraseDups, List.mem_flatMap]

private def common (ctx : Context) (h : String) (hs : List String) :=
  (lower ctx.info.overloads h).filter fun n =>
    hs.all fun k => (lower ctx.info.overloads k).contains n

private def maxima (ctx : Context) (h : String) (hs : List String) :=
  (common ctx h hs).filter fun n => (common ctx h hs).all (lower ctx.info.overloads n).contains

private def pick (heads ns : List String) : Option String := do
  let [meet] := ns | none
  guard (heads.contains meet)
  return meet

private theorem pick_iff {ns : List String} :
    pick heads ns = some m ↔ m ∈ heads ∧ ns = [m] := by
  constructor
  · intro ok
    cases ns with
    | nil => contradiction
    | cons n ns =>
      cases ns with
      | nil =>
        unfold pick at ok
        obtain ⟨applicable, chosen⟩ := Written.after_guard ok
        have eq : n = m := Option.some.inj chosen
        subst n
        exact ⟨List.contains_iff_mem.mp applicable, rfl⟩
      | cons _ _ => contradiction
  · rintro ⟨applicable, rfl⟩
    simp [pick, guard, applicable]

private theorem singleton_iff {ns : List String} (nd : ns.Nodup) :
    ns = [m] ↔ m ∈ ns ∧ ∀ n ∈ ns, n = m := by
  constructor
  · rintro rfl
    exact ⟨.head _, fun _ h => List.mem_singleton.mp h⟩
  · rintro ⟨present, only⟩
    cases ns with
    | nil => contradiction
    | cons n ns =>
      have eq := only n (.head _)
      subst n
      cases ns with
      | nil => rfl
      | cons v vs =>
        have same := only v (.tail _ (.head _))
        subst v
        exact False.elim ((List.nodup_cons.mp nd).1 (.head _))

private theorem mem_common {h : String} {hs : List String} :
    m ∈ common ctx h hs ↔ Common (fun a b => (a, b) ∈ ctx.info.overloads) (h :: hs) m := by
  simp only [common, Common, List.mem_filter, List.all_eq_true, List.contains_iff_mem,
    mem_lower_iff, List.forall_mem_cons]

private theorem mem_maxima {h : String} {hs : List String} :
    m ∈ maxima ctx h hs ↔ Greatest (fun a b => (a, b) ∈ ctx.info.overloads) (h :: hs) m := by
  rw [maxima, List.mem_filter, List.all_eq_true]
  simp only [Greatest, mem_common, List.contains_iff_mem, mem_lower_iff]

theorem overloadMeet_iff :
    ctx.overloadMeet? heads = some m ↔
      Eligible (fun a b => (a,b) ∈ ctx.info.overloads) heads m := by
  cases heads with
  | nil =>
    constructor
    · intro impossible; contradiction
    · intro impossible; exact False.elim (List.not_mem_nil impossible.1)
  | cons h hs =>
    have nd : (maxima ctx h hs).Nodup := by
      unfold maxima common
      exact List.filter_sublist.nodup
        (List.filter_sublist.nodup (lower_nodup ctx.info.overloads h))
    change pick (h :: hs) (maxima ctx h hs) = some m ↔ _
    rw [pick_iff, singleton_iff nd]
    simp only [mem_maxima, Eligible]

theorem overloadMeet_source {x : Request} {host : Builtin.Host} :
    (make x host).overloadMeet? heads = some m ↔ Eligible (OverloadEdge x.signature) heads m := by
  have edge : (fun a b => (a, b) ∈ (make x host).info.overloads) = OverloadEdge x.signature :=
    funext fun _ => funext fun _ => propext overloadEdges
  rw [overloadMeet_iff, edge]

end Exec.Context
end KoreLean
