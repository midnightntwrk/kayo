import KoreLean.Proofs.ListFrame
import KoreLean.Proofs.Descent
import KoreLean.Proofs.HookImages
import KoreLean.Proofs.Family
import KoreLean.Proofs.CyclicCast
import KoreLean.Proofs.DefinedArgs
import KoreLean.Proofs.Factor
import KoreLean.Proofs.Observed
import KoreLean.Proofs.AliasGuard
import KoreLean.Proofs.SetCut
import KoreLean.Proofs.Pointwise
import KoreLean.Proofs.CutExclusion
import KoreLean.Proofs.Peers
import KoreLean.Rulings.Finals
import KoreLean.Proofs.Cut
import KoreLean.Proofs.Structural.Existence
import KoreLean.Proofs.Structural.Residual

namespace KoreLean.Rulings.Finals
open Exec Builtin

variable {std : Standard} {x : Request}

private theorem either {a b : Option Pat} {p : Pat} (h : (a <|> b) = some p) :
    a = some p ∨ b = some p := by
  cases a with
  | none => exact .inr h
  | some _ => exact .inl h

theorem reduce_sound (support : Backend.runtime.Supports std) (valid : P1.Answerable x)
    {w : Frame} {ρ : Valuation w.M} (hw : w.Realizes std x) (sorted : ρ.Sorted w.sig KSort.var)
    (family : Family.Laws x.signature w.choice w.M)
    (extra : Collapse.Extra x.signature x.readings w.M)
    {fs : List Pat} {out : Pat} (found : reduce (Context.make x (Backend.runtime.host x)) fs = some out)
    (z : w.M.Val) : w.M.unionOf ρ [out] z ↔ w.M.unionOf ρ fs z := by
  unfold reduce at found
  rcases either found with base|new
  case inr => exact Family.sound valid hw.2.2.1 family (Collapse.facts support valid hw sorted) new z
  rcases either base with hit|set
  case inr =>
    simp only [Model.unionOf,List.mem_singleton,exists_eq_left]
    exact SetCut.sound support valid hw sorted set z
  clear found
  unfold basic at hit
  split at hit
  next p =>
    have eq : w.M.denotes ρ p = w.M.denotes ρ out := by
      rcases either hit with inside|drop
      · exact Collapse.inside_sound extra (Collapse.facts support valid hw sorted) inside
      rcases either drop with drop|whole
      · rw [hw.2.1] at sorted
        exact Existence.drop_sound support valid hw sorted drop
      rcases either whole with whole|peers
      · exact Cut.range_sound (Collapse.facts support valid hw sorted) whole
      rcases either peers with peers|point
      rotate_left
      · rcases either point with point|guarded
        · exact Pointwise.reduce_sound support valid hw sorted point
        · rcases either guarded with aliasLaw|cancel
          · exact AliasGuard.reduce_sound (Collapse.facts support valid hw sorted) aliasLaw
          · rcases either cancel with cancel|args
            · exact Observed.cancel_sound (Collapse.facts support valid hw sorted) cancel
            · rcases either args with args|print
              · exact DefinedArgs.reduce_sound (Collapse.facts support valid hw sorted) args
              · exact HookImages.drop_sound extra (Collapse.facts support valid hw sorted) print
      · have f := Collapse.facts support valid hw sorted
        exact Peers.reduce_sound f (Normalize.separates valid hw f.b.tokens) peers
    simp [Model.unionOf,eq]
  next p q =>
    simp [Model.unionOf]
    rcases either hit with first|rest
    · exact Residual.pair_sound support valid hw sorted first
    rcases either rest with second|pos
    · rw [or_comm]
      exact Residual.pair_sound support valid hw sorted second
    rcases either pos with left|right
    · exact Residual.positive_sound support valid hw sorted left
    rcases either right with right|transfer
    · rw [or_comm]
      exact Residual.positive_sound support valid hw sorted right
    rcases either transfer with transfer|exclusion
    · exact Cut.transfer_sound (Collapse.facts support valid hw sorted) transfer
    · have f := Collapse.facts support valid hw sorted
      rcases either exclusion with exclusion|factor
      · exact Exclusion.reduce_sound f (Normalize.separates valid hw f.b.tokens) exclusion
      · rcases either factor with scale|descent
        · exact Factor.reduce_sound f extra scale z
        · exact Descent.sound f descent z
  next =>
    simp only [Model.unionOf,List.mem_singleton,exists_eq_left]
    exact Cut.cover_sound (Collapse.facts support valid hw sorted) hit

theorem sound (support : Backend.runtime.Supports std) (valid : P1.Answerable x)
    (family : ∀ w : Frame, w.Realizes std x → Family.Laws x.signature w.choice w.M)
    (extra : ∀ w : Frame, w.Realizes std x → Collapse.Extra x.signature x.readings w.M)
    {fs : List Pat} (graph : P2 std x fs)
    {e : End} (found : detect (Backend.runtime.host x) x fs = some e) :
    ∃ fs, e = .finals fs ∧ Writable x fs ∧ P2 std x fs := by
  unfold detect at found
  split at found
  next erase =>
    refine ⟨[],(Option.some.inj found).symm,(writable_iff _ _).mp rfl,?_⟩
    intro w hw s hs ρ hρ z
    have f := Collapse.facts support valid hw hρ
    apply Iff.trans _ (graph w hw s hs ρ hρ z)
    rcases Bool.or_eq_true_iff.mp erase with prior|unit
    case inr => exact HookImages.erase_sound (extra w hw) unit z
    rcases Bool.or_eq_true_iff.mp prior with erased|cycle
    · exact Observed.erase_sound f erased z
    · exact CyclicCast.erase_sound f (extra w hw).cycle cycle z
  obtain ⟨_,found⟩ := CheckedCall.guard_some found
  split at found
  next out hit =>
    obtain ⟨write,eq⟩ := CheckedCall.guard_some found
    refine ⟨out,(Option.some.inj eq).symm,(writable_iff _ _).mp write,?_⟩
    intro w hw s hs ρ hρ z
    exact (ListFrame.sound support valid hw hρ hit z).trans (graph w hw s hs ρ hρ z)
  obtain ⟨out,hit,found⟩ := CheckedCall.bind_some found
  obtain ⟨write,eq⟩ := CheckedCall.guard_some found
  refine ⟨[out],(Option.some.inj eq).symm,(writable_iff _ _).mp write,?_⟩
  intro w hw s hs ρ hρ z
  exact (reduce_sound support valid hw hρ (family w hw) (extra w hw) hit z).trans (graph w hw s hs ρ hρ z)

end KoreLean.Rulings.Finals
