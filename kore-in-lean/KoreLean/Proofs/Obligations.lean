import KoreLean.Proofs.Independence
import KoreLean.Proofs.Answers

namespace KoreLean.Exec

/-- The only places an execution can obtain a diagnostic. -/
def Issued (host : Builtin.Host) (x : Request) (e : End) : Prop :=
  prepare x host = .error e ∨
  ∃ step, prepare x host = .ok step ∧
    (Execution step {todo := [x.start]} (.error e) ∨
      (e = outputGap ∧ ∃ rows, Execution step {todo := [x.start]} (.ok rows) ∧
        writable x (outputs rows) = false))

/-- Separate the semantic lemma on a single row, verified graph search,
    and attribution against the external catalogue. No field assumes P2. -/
structure Soundness (k : Catalogue) (host : Exec.HostCompiler) : Prop where
  valid : ∀ x, k.valid x → P1.Answerable x
  expansion : ∀ x, k.valid x → ∀ step, prepare x (host x) = .ok step → StepSound k.standard x step
  citation : ∀ x, k.valid x → ∀ f, inconsistent? x.signature = some f →
    k.cites x Rulings.emptyId
  refutation : ∀ x, k.valid x → ∀ r, refute? host x = some r → k.Holds x (.noModel r.ids)
  diagnostics : ∀ x, k.valid x → inconsistent? x.signature = none →
    ∀ e, Issued (host x) x e → k.Holds x (diagnostic e).answer

theorem holds_at {k : Catalogue} {host : Exec.HostCompiler} {x : Request}
    (valid : P1.Answerable x)
    (expansion : ∀ step, prepare x (host x) = .ok step → StepSound k.standard x step)
    (citation : ∀ f, inconsistent? x.signature = some f → k.cites x Rulings.emptyId)
    (refutation : ∀ r, refute? host x = some r → k.Holds x (.noModel r.ids))
    (diagnostics : inconsistent? x.signature = none →
      ∀ e, Issued (host x) x e → k.Holds x (diagnostic e).answer)
    (a : End) (seen : Answers (evaluator host) x a) : k.Holds x a := by
  obtain ⟨n, hn⟩ := seen
  have hv := (P1.refusal_none x).mpr valid
  unfold evaluator run at hn
  rw [hv] at hn
  obtain ⟨report, hash, rfl⟩ := Option.map_eq_some_iff.mp hn
  unfold runValid at hash
  cases hc : inconsistent? x.signature with
  | some f =>
    simp only [hc, Option.some.injEq] at hash
    subst report
    constructor
    · intro id hid
      have he : id = Rulings.emptyId := List.mem_singleton.mp hid
      exact he.symm ▸ citation f hc
    · exact inconsistent_sound hc
  | none =>
    cases hr : refute? host x with
    | some found =>
      simp only [hc, hr, Option.some.injEq] at hash
      subst report
      exact refutation found hr
    | none =>
    cases hp : prepare x (host x) with
    | error e =>
      simp only [hc, hr, hp, Option.some.injEq] at hash
      subst report
      exact diagnostics hc e (.inl hp)
    | ok step =>
      simp only [hc, hr, hp] at hash
      obtain ⟨answer, ran, rfl⟩ := Option.map_eq_some_iff.mp hash
      have path : Execution step {todo := [x.start]} answer := search_iff.mp ⟨n, ran⟩
      cases answer with
      | error e => exact diagnostics hc e (.inr ⟨step, hp, .inl path⟩)
      | ok rows =>
        cases writes : writable x (outputs rows) with
        | false =>
          simp only [summarize, writes, Bool.false_eq_true, ite_false]
          exact diagnostics hc outputGap
            (.inr ⟨step, hp, .inr ⟨rfl, rows, path, writes⟩⟩)
        | true =>
          simp only [summarize, writes, ite_true]
          have ok := search_replays step x.start rows path
          refine ⟨(writable_iff _ _).mp writes, ?_⟩
          exact check_sound (std := k.standard) (req := x) ok fun w hw s hs ρ hρ r hr =>
            expansion step hp w hw s hs ρ hρ r.source r.result (replayRow_ok hr)

theorem t3 {k : Catalogue} {host : Exec.HostCompiler} (h : Soundness k host) :
    Obligations.T3 k (evaluator host) :=
  fun x hx => holds_at (h.valid x hx) (h.expansion x hx) (h.citation x hx) (h.refutation x hx)
    (h.diagnostics x hx)

/-- A constant outer symbol loses the payload even if every symbol
    underneath it is injective. Totality of the wrapper cannot certify retention. -/
theorem constant_erases {w : Frame} {v : Var} {p : Pat} {h : Head} {y : w.M.Val}
    {ρ η : Valuation w.M} (left : ρ.Sorted w.sig KSort.var) (right : η.Sorted w.sig KSort.var)
    (different : ρ.elem v ≠ η.elem v)
    (a : Inhabits (w.M.denotes ρ p)) (b : Inhabits (w.M.denotes η p))
    (constant : ∀ x, w.M.rel h [x] y) : ¬ Catalogue.Retains w (.app h [p]) v := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨z,hz⟩ := b
  intro kept
  apply different
  apply kept ρ η left right y
  · rw [Model.denotes,Model.app_unary,Head.subst_id]
    exact ⟨x,hx,constant x⟩
  · rw [Model.denotes,Model.app_unary,Head.subst_id]
    exact ⟨z,hz,constant z⟩

theorem unwritable_model {k : Catalogue} {x : Request} {s : KSort} {entry : String}
    (held : k.Holds x (.unwritable s entry)) : P3 k.standard x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨w,hw,_⟩,_⟩ := held
  exact Frame.hasModel hw

theorem retained_final {k : Catalogue} {x : Request} {s : KSort} {entry : String}
    (held : k.Holds x (.unwritable s entry)) {w : Frame} (hw : w.Realizes k.standard x)
    {t : KSort} (ht : x.signature.result? x.start = some t)
    {ρ : Valuation w.M} (sorted : ρ.Sorted w.sig KSort.var) :
    ∃ value v p z y call, Var.ty v = s ∧ k.stated entry s value w z ∧
      w.Fin t (w.M.denotes ρ x.start) y ∧ w.M.denotes (ρ.put v z) p y ∧
      k.FreeFinal x entry value v p call := by
  obtain ⟨_,_,value,v,fs,ty,_,p,mem,_,call,free,holds⟩ := held
  obtain ⟨z,_,stated,_,exactFinals,y,hit⟩ := holds w hw t ht ρ sorted
  exact ⟨value,v,p,z,y,call,ty,stated,(exactFinals y).mp ⟨p,mem,hit⟩,hit,free⟩

/-- A detector reads another end only from finals that already hold. -/
def Detector.Sound (k : Catalogue) (detect : Detector) : Prop :=
  ∀ x, k.valid x → ∀ fs e, k.Holds x (.finals fs) → detect x fs = some e → k.Holds x e

theorem judged {k : Catalogue} {detect : Detector} {host : Exec.HostCompiler} {x : Request}
    (sound : ∀ fs e, k.Holds x (.finals fs) → detect x fs = some e → k.Holds x e)
    (base : ∀ a, Answers (evaluator host) x a → k.Holds x a)
    (a : End) (seen : Answers (judge detect host) x a) : k.Holds x a := by
  obtain ⟨n, hn⟩ := seen
  unfold judge conclude at hn
  rw [Option.map_map] at hn
  obtain ⟨r, ran, rfl⟩ := Option.map_eq_some_iff.mp hn
  have held : k.Holds x r.answer := base r.answer ⟨n, by simp [evaluator, ran]⟩
  simp only [Function.comp]
  unfold settle
  split
  next fs rows ans _ =>
    split
    next e found => exact sound fs e (ans ▸ held) found
    next => exact held
  next => exact held

theorem t3_judged {k : Catalogue} {detect : Detector} {host : Exec.HostCompiler}
    (h : Soundness k host) (sound : Detector.Sound k detect) :
    Obligations.T3 k (judge detect host) :=
  fun x hx => judged (sound x hx) (t3 h x hx)

/-- An independent operational derivation still needs a refinement into the
    machine. The budget and order of set enumeration are absent from this premise. -/
def Realizable (host : Exec.HostCompiler) (x : Request) (fs : List Pat) : Prop :=
  P1.Answerable x ∧ inconsistent? x.signature = none ∧ refute? host x = none ∧
  ∃ step rows, prepare x (host x) = .ok step ∧ Execution step {todo := [x.start]} (.ok rows) ∧
    writable x (outputs rows) = true ∧ SameSet (outputs rows) fs

theorem realized_answer {host : Exec.HostCompiler} {x : Request} {fs : List Pat}
    (h : Realizable host x fs) :
    ∃ gs, Answers (evaluator host) x (.finals gs) ∧ SameSet gs fs := by
  obtain ⟨hv, hc, hr, step, rows, hp, he, writes, same⟩ := h
  obtain ⟨n, hn⟩ := search_iff.mpr he
  refine ⟨outputs rows, ⟨n, ?_⟩, same⟩
  have valid := (P1.refusal_none x).mpr hv
  simp only [evaluator, run, valid, runValid, hc, hr, hp, explore, hn, Option.map, summarize,
    writes, ite_true]

theorem t4 {k : Catalogue} {host : Exec.HostCompiler}
    (refinement : ∀ x, k.valid x → k.boundary x.definition x.root = true → x.start.closed = true →
      ∀ used fs, k.derives x used fs →
        (∀ p ∈ used, ∃ v, selected x.readings p = some v) → Realizable host x fs) :
    Obligations.T4 k (evaluator host) :=
  fun x hx hb hg used fs hd hr => realized_answer (refinement x hx hb hg used fs hd hr)

end KoreLean.Exec
