import KoreLean.Proofs.CellSourceText
import KoreLean.Proofs.WrittenFacts

namespace KoreLean.CellErratum.Source

open Parser.Disjunction (formula)
open P1.Spec

namespace Views

def usable (raw : Plan) (f : Formula) : Bool :=
  retainedBy raw f && asserted (formula f) && (EquationOrder.lhs? (formula f).body).isNone

/-- Kept outside Exec.Context. A consumer of these extra facts needs
    a realizing frame for the paired standard. -/
def covers (v : Views) : List (KSort × List Head) :=
  let keep := usable v.rawPlan
  (v.written.axioms.filter keep).filterMap fun f => Exec.writtenCover? (formula f).body

theorem covers_iff (v : Views) (entry : KSort × List Head) :
    entry ∈ v.covers ↔ ∃ f ∈ v.written.axioms,
      usable v.rawPlan f = true ∧ Exec.writtenCover? (formula f).body = some entry := by
  simp only [covers, List.mem_filterMap, List.mem_filter, and_assoc]

theorem usable_of_decision {p : Plan} {f : Formula}
    (decision : usable p f = true) : p.inspect f = .ok none := by
  have kept : retainedBy p f = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp decision).1).1
  unfold retainedBy at kept
  cases status : p.inspect f with
  | error _ => rw [status] at kept; contradiction
  | ok item =>
    rw [status] at kept
    cases item <;> first | rfl | contradiction

theorem Aligned.fact {v : Views} {base : Standard} {c : Choice} {u : Formula → Nat}
    {M : Model} {f : Formula} (aligned : v.Aligned)
    (text : ModelsText (v.standard base) v.normal c u M)
    (mem : f ∈ v.written.axioms) (active : usable v.rawPlan f = true) :
    M.Satisfies v.normal (formula f) := by
  simp only [usable, Bool.and_eq_true, Option.isNone_iff_eq_none] at active
  exact (aligned.assertions text f mem active.1.2 (kept_of_retainedBy active.1.1)).other active.2

end Views

/-- Source-aware counterpart of Indexed.noJunk. The original occurrence
    determines eligibility, while the ordinary P1 derivation supplies
    typing for the corresponding normalized formula. -/
theorem FromText.noJunk {text root start : String} {rs : Readings} {x : Input}
    {base : Standard} {w : Frame} {s : KSort} {hs : List Head}
    (h : FromText text root start rs x) (model : w.Realizes (x.standard base) x.request)
    (hit : (s,hs) ∈ x.views.covers) :
    w.M.NoJunk s (Written.Listed x.request.signature hs) (fun _ => False) ∧
      ∀ head ∈ hs, head.sorts.all (x.request.signature.sortOK []) = true := by
  obtain ⟨f, member, active, found⟩ := (Views.covers_iff _ _).mp hit
  have sentences := model.2.2.2.text
  rw [model.1, model.2.1] at sentences
  have sat := h.aligned.fact (base := base) sentences member active
  have normal : formula f ∈ x.request.signature.axioms := h.aligned.normal member
  have accepted := h.source.2.1
  obtain ⟨t, _, good⟩ := accepted.start_sort
  have valid := ((answerable_iff x.request).mp accepted).text
  have present := valid.requestPresents x.request
  have visible := (present.text _).mp (Signature.mem_axioms.mp normal)
  have ground : GroundEnv x.request.signature (formula f).params (fun _ => t) :=
    fun _ _ => good
  have inst : Written.Instance x.request.signature
      (x.request.definition.Visible x.request.root) (formula f).params (fun _ => t) :=
    ⟨present, valid.profileBounds x.request.root, ground⟩
  have nodes := valid.axiom_nodes visible
  obtain ⟨_, _, form, fixed⟩ := Written.writtenCover_sound x.request.signature found
  exact ⟨inst.noJunk sentences.sorted nodes (fun _ out => Written.holds_at sat out ground) found,
    form.heads_sorted inst fixed nodes⟩

end KoreLean.CellErratum.Source
