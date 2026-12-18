import KoreLean.Logic
import KayoPrelude

namespace KayoBridge
open KoreLean KoreLean.Bridge

namespace Model

def standard : Standard := .withoutExtras (fun _ => True) (fun _ _ => 50)

def choice : Choice := fun key =>
  if key = Point.constructorMeaning.key then "no-confusion" else "one-value"

def base (x : Request) := TermModel.base standard x.signature choice

def frame (x : Request) := (base x).maximal

theorem realizes {x : Request} (clear : unopposed x.signature = true)
    (assigned : ExtendsReadings choice x.readings) (static : (base x).StaticRules) :
    (frame x).Realizes standard x :=
  ⟨rfl, rfl, assigned, Frame.maximal_lawful static trivial
    (TermModel.text (base x).Transition clear (by
      change choice Point.constructorMeaning.key = _
      decide) trivial trivial)⟩

def valuation (x : Request) : Valuation (frame x).M :=
  ⟨fun _ => TermModel.Term.extra, fun _ _ => False⟩

theorem hasStart {x : Request} (hw : (frame x).Realizes standard x)
    (live : Inhabits ((frame x).M.denotes (valuation x) x.start)) : HasStart standard x :=
  ⟨_, hw, valuation x, fun _ _ => ⟨trivial, fun _ _ => trivial⟩, live⟩

end Model

structure Chart (α : Type) where
  root : String
  states : List α
  complete : ∀ a, a ∈ states
  label : α → String
  distinct : Function.Injective label
  start : α
  next : α → Option α

namespace Chart

open Model

def ty : KSort := .app "SortCfg" []

variable {α : Type} (m : Chart α)

def head (a : α) : Head := ⟨m.label a, []⟩
def encode (a : α) : Pat := .app (m.head a) []
def step (a b : α) : Prop := m.next a = some b
def view : Bridge.Presentation α := ⟨ty, m.encode, m.step⟩

def symbol (a : α) : SymbolDecl :=
  ⟨m.label a, [], [], ty, false, [.app ⟨"constructor", []⟩ [], .app ⟨"functional", []⟩ []]⟩

def operation (a : α) : Operation := ⟨m.head a, [], ty⟩

def rule (a b : α) : Rule := ⟨[], ty, m.encode a, m.encode b, [], none, none⟩

def edges : List (α × α) := m.states.filterMap fun a => (m.next a).map (a, ·)

def rules : List Rule := m.edges.map fun (a, b) => m.rule a b

def sentences : List Sentence :=
  Sentence.sortDecl ⟨"SortCfg", [], false, []⟩ ::
    (m.states.map fun a => Sentence.symbol (m.symbol a)) ++
    (m.rules.map fun r => Sentence.ax r.formula)

def request : Request :=
  { definition := ⟨[], [⟨m.root, m.sentences, []⟩]⟩
    root := m.root
    start := m.encode m.start
    readings := [(Point.constructorMeaning.key, "no-confusion"), (Point.cardinality.key, "one-value")] }

structure Checked : Prop where
  clear : unopposed m.request.signature = true
  typed : m.request.signature.result? m.request.start = some ty
  symbols : m.request.signature.declarations = m.states.map m.symbol
  rewrites : m.request.signature.rules = m.rules

theorem deterministic : KayoSpec.Deterministic m.view.step :=
  fun _ _ _ h k => Option.some.inj (Eq.trans (Eq.symm h) k)

theorem mem_rules (r : Rule) : r ∈ m.rules ↔ ∃ a b, m.step a b ∧ r = m.rule a b := by
  simp only [rules, edges, List.mem_map, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨a, _, b, edge, rfl⟩, rfl⟩
    exact ⟨a, b, edge, rfl⟩
  · rintro ⟨a, b, edge, rfl⟩
    exact ⟨(a, b), ⟨a, m.complete a, b, edge, rfl⟩, rfl⟩

theorem scope : m.request.definition.scope m.root = m.request.definition.modules := by
  have keep (ns : Std.HashSet String) (names : List String) (h : ns.contains m.root = true) :
      (names.foldl (fun s n => s.insert n) ns).contains m.root = true := by
    induction names generalizing ns with
    | nil => exact h
    | cons n names ih => exact ih _ (by simp [Std.HashSet.contains_insert, h])
  simp only [Definition.scope, request, List.reverse_singleton, List.foldl_cons,
    List.foldl_nil, Std.HashSet.contains_insert, beq_self_eq_true, Bool.true_or, ite_true,
    List.filter_cons, List.filter_nil]
  rw [keep _ _ (by simp), ite_eq_left rfl]

theorem signature_sentences : m.request.signature.sentences = m.sentences := by
  change (Signature.ofModule m.request.definition m.root).sentences = _
  rw [Signature.ofModule, scope, Signature.sentences_ofSentences]
  simp [request]

theorem profile (a : α) : m.request.signature.profile? (m.head a) = some ([], ty) := by
  have hit : m.request.signature.symbols[m.label a]? = some (m.symbol a) := by
    change (Signature.ofModule m.request.definition m.root).symbols[m.label a]? = _
    rw [Signature.ofModule, scope, Signature.lookup_symbol]
    change (m.sentences ++ []).reverse.findSome? _ = _
    simp only [List.append_nil]
    cases found : m.sentences.reverse.findSome? (Signature.pickSymbol (m.label a)) with
    | none =>
      have mem : Sentence.symbol (m.symbol a) ∈ m.sentences.reverse := by
        simp [sentences]
        exact ⟨a, m.complete a, rfl⟩
      have := List.findSome?_eq_none_iff.mp found _ mem
      simp [Signature.pickSymbol, symbol] at this
    | some d =>
      obtain ⟨l, s, r, eq, hs, _⟩ := List.findSome?_eq_some_iff.mp found
      have mem : s ∈ m.sentences.reverse := by rw [eq]; simp
      simp only [List.mem_reverse, sentences, List.mem_cons, List.mem_append, List.mem_map] at mem
      rcases mem with (rfl | ⟨b, _, rfl⟩) | ⟨_, _, rfl⟩
      · contradiction
      · simp only [Signature.pickSymbol] at hs
        split at hs
        · next h =>
          have same := m.distinct (beq_iff_eq.mp h)
          subst b
          exact hs.symm
        · contradiction
      · contradiction
  unfold Signature.profile?
  change (m.request.signature.symbols[m.label a]?.bind _) = _
  rw [hit]
  rfl

theorem checked : m.Checked where
  clear := by
    rw [unopposed, signature_sentences, sentences, List.cons_append, List.all_cons, List.all_append,
      Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨rfl, List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
    · intro s hs
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
      rfl
    · intro s hs
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
      obtain ⟨_, _, _, rfl⟩ := (m.mem_rules r).mp hr
      rfl
  typed := by
    change m.request.signature.result? (.app (m.head m.start) []) = _
    rw [Signature.result?, profile]
    rfl
  symbols := by
    rw [Signature.declarations, signature_sentences, sentences]
    simp [List.filterMap_map, Function.comp_def]
  rewrites := by
    rw [Signature.rules, Signature.axioms, signature_sentences, sentences]
    simp [List.filterMap_map, Function.comp_def]
    rw [show List.filterMap (fun _ => (none : Option Formula)) m.states = [] by simp,
      List.filterMap_nil, List.nil_append, rules, List.filterMap_map]
    change List.filterMap (some ∘ fun p : α × α => m.rule p.1 p.2) m.edges = _
    rw [List.filterMap_eq_map]

variable {m} {w : Frame} {ρ : Valuation w.M} {a b : α} {z : w.M.Val}

theorem represents_iff :
    m.view.Represents w ρ a z ↔ w.M.rel (m.head a) [] z := by
  simp [Bridge.Presentation.Represents, view, encode, KoreLean.Model.denotes,
    KoreLean.Model.denote, KoreLean.Model.denoteArgs, head, Head.subst, KSort.substList]

namespace Checked

variable (ok : m.Checked) (hw : w.Realizes standard m.request)
include ok

theorem realizes : (frame m.request).Realizes standard m.request := by
  apply Model.realizes ok.clear
  · intro k v mem
    change (k, v) ∈ [(Point.constructorMeaning.key, "no-confusion"),
      (Point.cardinality.key, "one-value")] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro r hr
    change r ∈ m.request.signature.rules at hr
    rw [ok.rewrites, mem_rules] at hr
    obtain ⟨a, b, _, rfl⟩ := hr
    exact ⟨rfl, rfl, rfl⟩

theorem p3 : P3 standard m.request := Frame.hasModel ok.realizes

theorem hasStart : HasStart standard m.request := by
  apply Model.hasStart ok.realizes
  exact ⟨TermModel.Term.node (m.head m.start) [], represents_iff.mpr rfl⟩

include hw

theorem declared (a : α) : Declared w.sig (m.symbol a) (m.operation a) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  rw [hw.2.1, ok.symbols]
  exact List.mem_map_of_mem (m.complete a)

theorem functional (a : α) : w.M.Functional (m.operation a) :=
  hw.2.2.2.text.attributes.ctorCount _ _ (ok.declared hw a) rfl
    (hw.2.2.1 Point.cardinality.key "one-value" (.tail _ (.head _)))

theorem decode (ha : m.view.Represents w ρ a z) (hb : m.view.Represents w ρ b z) : a = b := by
  have clear : unopposed w.sig = true := hw.2.1.symm ▸ ok.clear
  have ctor (i : α) : ConstructorAt w.sig w.choice (m.operation i) :=
    .of_clear clear ⟨_, ok.declared hw i, rfl⟩
  apply m.distinct
  apply Decidable.byContradiction
  intro ne
  exact hw.2.2.2.text.attributes.separation _ _ (.inl clear) (.inl clear)
    (ctor a) (ctor b) ne rfl z ⟨[], trivial, represents_iff.mp ha⟩
    ⟨[], trivial, represents_iff.mp hb⟩

theorem rule_iff (r : Rule) :
    r ∈ w.sig.rules ↔ ∃ a b, m.step a b ∧ r = m.rule a b := by
  rw [hw.2.1, ok.rewrites, mem_rules]

theorem source {r : Rule} {σ : SortEnv} {η : Valuation w.M}
    (ha : m.view.Represents w ρ a z) (hit : w.MatchAt ty r σ η z) :
    ∃ b, m.step a b ∧ r = m.rule a b := by
  obtain ⟨i, j, edge, rfl⟩ := (ok.rule_iff hw _).mp hit.1
  have hi : m.view.Represents w ρ i z := by
    apply represents_iff.mpr
    have h := hit.2.2.2.2
    change w.M.denote σ η (.app (m.head i) []) z at h
    simpa [KoreLean.Model.denote, KoreLean.Model.denoteArgs, head, Head.subst, KSort.substList] using h
  rw [ok.decode hw ha hi]
  exact ⟨j, edge, rfl⟩

theorem covers : m.view.Covers w ρ := by
  intro a z ha y stepY
  obtain ⟨r, σ, η, _, hit, result⟩ := hw.2.2.2.closure _ _ _ stepY
  obtain ⟨b, edge, rfl⟩ := ok.source hw ha hit
  refine ⟨b, edge, represents_iff.mpr ?_⟩
  change w.M.denote σ η (.app (m.head b) []) y at result
  simpa [KoreLean.Model.denote, KoreLean.Model.denoteArgs, head, Head.subst, KSort.substList] using result

theorem lifts (sorted : ρ.Sorted w.sig KSort.var) : m.view.Lifts w ρ := by
  intro a b edge z ha
  have hit : w.MatchAt ty (m.rule a b) KSort.var ρ z :=
    ⟨(ok.rule_iff hw _).mpr ⟨a, b, edge, rfl⟩, (fun _ h => False.elim (List.not_mem_nil h)), rfl, sorted, ha⟩
  obtain ⟨y, hy⟩ := (ok.functional hw b).1 [] trivial
  have rep : m.view.Represents w ρ b y := represents_iff.mpr hy
  have enabled : w.Enabled ty (m.rule a b) z := by
    refine ⟨⟨_, _, hit, .inr ⟨y, rep⟩⟩, ?_⟩
    rintro r earlier ⟨_, _, other, _⟩
    obtain ⟨c, hc, rfl⟩ := ok.source hw ha other
    have eq := m.deterministic edge hc
    subst c
    exact (Int.lt_irrefl _) earlier
  exact hw.2.2.2.positive _ _ _ _ _ enabled hit ⟨y, rep⟩

theorem reflects (sorted : ρ.Sorted w.sig KSort.var) :
    m.view.ReflectsFinal w ρ (KayoSpec.Terminal m.view.step) := by
  intro a z ha
  constructor
  · rintro done r ⟨_, _, hit, _⟩
    obtain ⟨_, edge, _⟩ := ok.source hw ha hit
    exact done edge
  · intro final b edge
    obtain ⟨_, h, _⟩ := ok.lifts hw sorted a b edge z ha
    exact Frame.final_no_step hw.2.2.2 final h

omit hw in
theorem client : Client m.view standard m.request m.start (KayoSpec.Terminal m.view.step) where
  start := rfl
  typed := ok.typed
  covers := fun _ h _ _ => ok.covers h
  lifts := fun _ h _ sorted => ok.lifts h sorted
  reflects := fun _ h _ sorted => ok.reflects h sorted
  fills := by
    intro v h η sorted
    apply (ok.lifts h sorted).fills
    · intro a
      obtain ⟨z, hz⟩ := (ok.functional h a).1 [] trivial
      exact ⟨z, represents_iff.mpr hz⟩
    · intro b y z hy hz
      exact (ok.functional h b).2 [] trivial _ _ (represents_iff.mp hy) (represents_iff.mp hz)

end Checked
end Chart
end KayoBridge
