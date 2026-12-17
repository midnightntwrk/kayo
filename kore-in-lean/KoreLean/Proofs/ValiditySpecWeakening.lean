import KoreLean.Proofs.ValiditySpec

namespace KoreLean.P1.Spec

variable {V W : Context} {params : List String} {p : Pat} {s : KSort}

def Extends (V W : Context) : Prop := ∀ t, V t → W t

theorem Extends.sort (ext : Extends V W) (h : WellSorted V params s) :
    WellSorted W params s := by
  unfold WellSorted at h ⊢
  induction h with
  | var member => exact .var member
  | app head _ ih =>
    obtain ⟨d, hd, eq, arity⟩ := head
    exact .app ⟨d, ext _ hd, eq, arity⟩ ih

theorem Extends.symbol (ext : Extends V W) {n : String} {d : SymbolDecl} (h : Symbol V n d) :
    Symbol W n d := by
  refine ⟨?_, h.2⟩
  rcases h.1 with plain | ⟨l, r, aliasDecl⟩
  · exact .inl (ext _ plain)
  · exact .inr ⟨l, r, ext _ aliasDecl⟩

theorem Extends.profile (ext : Extends V W) {h : Head} {ts : List KSort}
    (ok : Profile V h ts s) : Profile W h ts s := by
  obtain ⟨d, hd, rest⟩ := ok
  exact ⟨d, ext.symbol hd, rest⟩

theorem Extends.result (ext : Extends V W) (h : Result V p s) : Result W p s := by
  cases p with
  | app a ps =>
    obtain ⟨ts, profile⟩ := h
    exact ⟨ts, ext.profile profile⟩
  | _ => exact h

theorem Extends.arguments (ext : Extends V W) {ps : List Pat} {ts : List KSort}
    (ok : Arguments V ps ts) : Arguments W ps ts := by
  induction ok with
  | nil => exact .nil
  | cons head _ ih => exact .cons (ext.result head) ih

theorem Extends.node (ext : Extends V W) (h : TypingRule V params p) : TypingRule W params p := by
  obtain ⟨sorts, localRule⟩ := h
  refine ⟨fun _ hs => ext.sort (sorts _ hs), ?_⟩
  cases p with
  | app a ps =>
    obtain ⟨ts, out, profile, args⟩ := localRule
    exact ⟨ts, out, ext.profile profile, ext.arguments args⟩
  | un _ _ _ | test _ _ _ _ => exact ext.result localRule
  | bin _ _ _ _ | cmp _ _ _ _ _ => exact ⟨ext.result localRule.1, ext.result localRule.2⟩
  | bind _ _ _ _ => exact ⟨localRule.1, ext.result localRule.2⟩
  | _ => exact trivial

theorem Under.implies {P Q : List Var → Pat → Prop} {env : List Var}
    (h : Under P env p) (step : ∀ e q, P e q → Q e q) : Under Q env p := by
  induction h with
  | node head _ ih => exact .node (step _ _ head) ih

theorem Extends.typing (ext : Extends V W) (h : Everywhere (TypingRule V params) p) :
    Everywhere (TypingRule W params) p :=
  Under.implies h (fun _ _ ok => ext.node ok)

theorem Extends.typed (ext : Extends V W) (h : Typed V params p s) : Typed W params p s :=
  ⟨h.1, ext.typing h.2.1, ext.result h.2.2⟩

variable {d : Definition} {root : String}

theorem extends_of_reaches {n : String} (path : d.Reaches root n) :
    Extends (d.Visible n) (d.Visible root) := fun _ hs => Definition.Visible.lift path hs

theorem WellFormed.declared_sort (valid : WellFormed d) {sent : Sentence}
    (visible : d.Visible root sent) (mem : s ∈ declSorts sent) :
    WellSorted (d.Visible root) sent.params s := by
  obtain ⟨m, hm, path, declared⟩ := visible
  exact (extends_of_reaches path).sort (valid.sorts m hm sent declared s mem)

theorem WellFormed.nodes (valid : WellFormed d) {sent : Sentence}
    (visible : d.Visible root sent) (mem : p ∈ patterns sent) :
    Everywhere (TypingRule (d.Visible root) sent.params) p := by
  obtain ⟨m, hm, path, declared⟩ := visible
  exact (extends_of_reaches path).typing (valid.applications m hm sent declared p mem)

theorem WellFormed.axiom_nodes (valid : WellFormed d) {f : Formula}
    (visible : d.Visible root (.ax f)) :
    Everywhere (TypingRule (d.Visible root) f.params) f.body :=
  valid.nodes visible (.head _)

theorem Admissible.axiom_typed {x : Request} (ok : Admissible x) {f : Formula}
    (visible : x.definition.Visible x.root (.ax f)) (active : theoryBody f = true) :
    ∃ s, Typed (x.definition.Visible x.root) f.params f.body s := by
  obtain ⟨s, result⟩ := ok.axioms f visible active
  refine ⟨s, ?_, ok.text.axiom_nodes visible, result⟩
  obtain ⟨m, hm, _, declared⟩ := visible
  exact (ok.text.bindings m hm _ declared).2.1 f.body (.head _)

end KoreLean.P1.Spec

namespace KoreLean.P1

theorem Valid.axiom_nodes {d : Definition} (h : Valid d) {root : String} {f : Formula}
    (hf : f ∈ (Signature.ofModule d root).axioms) :
    f.body.every (nodeOK (Signature.ofModule d root) f.params) = true := by
  have pr := h.presents root
  have visible := (pr.text _).mp (Signature.mem_axioms.mp hf)
  exact (Spec.every_iff (Spec.nodeOK_iff pr f.params) f.body).mpr
    (((Spec.valid_iff d).mp h).axiom_nodes visible)

theorem Answerable.axiom_checked {x : Request} (h : Answerable x) {f : Formula}
    (hf : f ∈ x.signature.axioms) (active : theoryBody f = true) : patternOK x.signature f.params f.body = true := by
  have pr : x.signature.Presents (x.definition.Visible x.root) := h.1.requestPresents x
  have visible := (pr.text _).mp (Signature.mem_axioms.mp hf)
  exact (Spec.typed_iff pr f.params f.body).mpr (((Spec.answerable_iff x).mp h).axiom_typed visible active)

end KoreLean.P1
