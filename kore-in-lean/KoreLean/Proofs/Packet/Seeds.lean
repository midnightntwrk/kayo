import KoreLean.Proofs.Packet.Carrier

/-! Compute the inhabited sorts by closing the scalar leaves under
    constructor profiles. A failed bound gives no negative P3 verdict. -/
namespace KoreLean.PacketModel
open Builtin

def scalarSort (sig : Signature) (s : KSort) : Bool :=
  domainName? sig s == some integers.hook || domainName? sig s == some booleans.hook ||
    domainName? sig s == some strings.hook

def initial (sig : Signature) : List KSort :=
  (sig.sentences.filterMap fun
    | .sortDecl d => some (KSort.app d.name [])
    | _ => none).filter (scalarSort sig)

def derive (sig : Signature) : Nat → List KSort
  | 0 => initial sig
  | n + 1 => GeneratedModel.round sig (derive sig n)

def deriveFast (sig : Signature) (n : Nat) : List KSort :=
  GeneratedModel.untilStable (GeneratedModel.round sig) n (initial sig)

@[csimp] theorem derive_eq_fast : derive = deriveFast := by
  funext sig n
  rw [deriveFast, GeneratedModel.untilStable_eq]
  induction n with
  | zero => rfl
  | succ n ih => rw [derive, Nat.repeat, ih]

def seeds (sig : Signature) : Bool :=
  let known := derive sig sig.declarations.length
  sig.sentences.all fun
    | .sortDecl d => d.params.isEmpty && known.contains (.app d.name [])
    | _ => true

variable {sig : Signature} {s : KSort}

theorem scalar_seed (ok : scalarSort sig s = true) : ∃ z, Built sig s z := by
  simp only [scalarSort, Bool.or_eq_true, beq_iff_eq] at ok
  rcases ok with (num | bool) | str
  · exact ⟨.number 0, .token ((number (word := toString (0 : Int)) num).mpr
      ⟨0, intToken?_repr 0, rfl⟩)⟩
  · exact ⟨.bit false, .token ((bit (word := "false") bool).mpr ⟨false, rfl, rfl⟩)⟩
  · exact ⟨.text "", .token ((text (word := "") str).mpr ⟨"", rfl, rfl⟩)⟩

private theorem collect (ts : List KSort) (ok : ∀ t ∈ ts, ∃ z, Built sig t z) :
    ∃ xs : List Value, ts.length = xs.length ∧
      ∀ p ∈ ts.zip xs, Built sig p.1 p.2 := by
  induction ts with
  | nil => exact ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons t ts ih =>
    obtain ⟨z, hz⟩ := ok t (.head _)
    obtain ⟨zs, arity, children⟩ := ih (fun u hu => ok u (.tail _ hu))
    refine ⟨z :: zs, congrArg Nat.succ arity, ?_⟩
    rw [List.zip_cons_cons, List.forall_mem_cons]
    exact ⟨hz, children⟩

theorem derive_sound (n : Nat) : ∀ t ∈ derive sig n, ∃ z, Built sig t z := by
  induction n with
  | zero => exact fun _ ht => scalar_seed (List.mem_filter.mp ht).2
  | succ n ih =>
    intro t ht
    rw [derive, GeneratedModel.round_iff] at ht
    rcases ht with earlier | ⟨d, mem, valid, rfl⟩
    · exact ih t earlier
    · simp only [GeneratedModel.produces, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true,
        List.contains_iff_mem] at valid
      obtain ⟨⟨params, ctor⟩, args⟩ := valid
      have decl : Declared sig d (d.operation []) := by
        refine ⟨mem, ?_, rfl, rfl⟩
        change ([] : List KSort).length = d.params.length
        simp [params]
      obtain ⟨xs, length, children⟩ := collect (d.operation []).args
        (fun u hu => ih u (args u hu))
      exact ⟨_, Built.node (f := d.operation []) ⟨d, decl, ctor⟩ length children⟩

theorem seeds_sound {V : P1.Spec.Context} (pr : sig.Presents V) (ok : seeds sig = true) :
    Seeded sig := by
  intro t valid
  have typed := (P1.Spec.sortOK_iff pr [] t).mp valid
  unfold P1.Spec.WellSorted at typed
  cases typed with
  | var bad => exact False.elim (List.not_mem_nil bad)
  | @app n ts found _ =>
    obtain ⟨d, hd, name, arity⟩ := found
    unfold seeds at ok
    have entry := List.all_eq_true.mp ok _ ((pr.text _).mpr hd)
    change (d.params.isEmpty &&
      (derive sig sig.declarations.length).contains (.app d.name [])) = true at entry
    obtain ⟨empty, seen⟩ := Bool.and_eq_true_iff.mp entry
    have noArgs : ts = [] := List.length_eq_zero_iff.mp
      (arity.symm.trans (List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp empty)))
    rw [← name, noArgs]
    exact derive_sound (sig := sig) sig.declarations.length _ (List.contains_iff_mem.mp seen)

end KoreLean.PacketModel
