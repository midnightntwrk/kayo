import KayoBridge.Machine
import KayoBridge.Model

namespace KayoBridge
open KoreLean KoreLean.Bridge KayoSpec

abbrev RuleResult := Except String Pat

inductive Picker where
  | rule (index : Nat) (fire : Pat → RuleResult → Prop)
  | pick (left right : Picker)

def Picker.select : Picker → Pat → RuleResult → Prop
  | .rule _ fire, p, y => fire p y
  | .pick a b, p, y => a.select p y ∨ (¬ ∃ z, a.select p z) ∧ b.select p y

def Picker.Single (a : Picker) := ∀ ⦃p x y⦄, a.select p x → a.select p y → x = y

theorem Picker.Single.pick {a b : Picker} (l : a.Single) (r : b.Single) : (a.pick b).Single := by
  rintro p x y (hx | ⟨no, hx⟩) (hy | ⟨no', hy⟩)
  · exact l hx hy
  · exact (no' ⟨_, hx⟩).elim
  · exact (no ⟨_, hy⟩).elim
  · exact r hx hy

structure KoreRuleSet where
  machine : String
  picker : Picker

def KoreRuleSet.Config (k : KoreRuleSet) (p : Pat) : Prop :=
  ∃ t s, p = cfg k.machine t s hooksNil

def KoreStep (k : KoreRuleSet) (p q : Pat) : Prop :=
  k.Config p ∧ k.Config q ∧ k.picker.select p (.ok q)

abbrev KoreStar (k : KoreRuleSet) := Star (KoreStep k)
abbrev KoreSteps (k : KoreRuleSet) := StepsN (KoreStep k)

variable {S : Type} {step : S → S → Prop} {encode : S → Pat} {k : KoreRuleSet}
  {s u : S} {p : Pat} {n : Nat}

def ForwardSim (step : S → S → Prop) (encode : S → Pat) (k : KoreRuleSet) : Prop :=
  ∀ ⦃a b⦄, step a b → KoreStep k (encode a) (encode b)

def BackwardSim (step : S → S → Prop) (encode : S → Pat) (k : KoreRuleSet) : Prop :=
  ∀ ⦃a q⦄, KoreStep k (encode a) q → ∃ b, q = encode b ∧ step a b

theorem forward_sim_steps (f : ForwardSim step encode k) (run : StepsN step n s u) :
    KoreSteps k n (encode s) (encode u) := by
  induction run with
  | zero => exact .zero
  | succ e _ ih => exact .succ (f e) ih

theorem backward_sim_steps (b : BackwardSim step encode k) (run : KoreSteps k n (encode s) p) :
    ∃ u, p = encode u ∧ StepsN step n s u := by
  generalize eq : encode s = q at run
  induction run generalizing s with
  | zero => exact ⟨s, eq.symm, .zero⟩
  | succ e _ ih =>
    obtain ⟨v, hv, edge⟩ := b (eq.symm ▸ e : KoreStep k (encode s) _)
    obtain ⟨u, hu, rest⟩ := ih hv.symm
    exact ⟨u, hu, .succ edge rest⟩

theorem forward_sim_star (f : ForwardSim step encode k) (run : Star step s u) :
    KoreStar k (encode s) (encode u) := by
  induction run with
  | refl => exact .refl
  | step e _ ih => exact .step (f e) ih

theorem backward_sim_star (b : BackwardSim step encode k) (run : KoreStar k (encode s) p) :
    ∃ u, p = encode u ∧ Star step s u := by
  generalize eq : encode s = q at run
  induction run generalizing s with
  | refl => exact ⟨s, eq.symm, .refl⟩
  | step e _ ih =>
    obtain ⟨v, hv, edge⟩ := b (eq.symm ▸ e : KoreStep k (encode s) _)
    obtain ⟨u, hu, rest⟩ := ih hv.symm
    exact ⟨u, hu, .step edge rest⟩

theorem kore_invariant_transfer (b : BackwardSim step encode k) {P : S → Prop}
    (pres : KayoSpec.Preserved step P) (init : P s) (run : KoreStar k (encode s) p) :
    ∃ u, p = encode u ∧ P u := by
  obtain ⟨u, rfl, path⟩ := backward_sim_star b run
  exact ⟨u, rfl, path.preserved pres init⟩

theorem kore_terminal_transfer (f : ForwardSim step encode k) (b : BackwardSim step encode k) :
    Terminal (KoreStep k) (encode s) ↔ Terminal step s := by
  refine ⟨fun stop _ e => stop (f e), ?_⟩
  intro stop q e
  obtain ⟨_, _, edge⟩ := b e
  exact stop edge

theorem kore_deterministic_final (f : ForwardSim step encode k) (b : BackwardSim step encode k)
    (det : Deterministic step) (run : Star step s u) (done : Terminal step u) :
    KoreStar k (encode s) p ∧ Terminal (KoreStep k) p ↔ p = encode u := by
  constructor
  · rintro ⟨path, stop⟩
    obtain ⟨v, rfl, hv⟩ := backward_sim_star b path
    exact congrArg encode (det.terminal_unique hv run ((kore_terminal_transfer f b).mp stop) done)
  · rintro rfl
    exact ⟨forward_sim_star f run, (kore_terminal_transfer f b).mpr done⟩

theorem kore_termination_transfer (b : BackwardSim step encode k) {rank : S → Nat}
    (decr : TerminatesBy step rank) (s : S) : Acc (fun q p => KoreStep k p q) (encode s) := by
  induction s using decr.wellFounded.induction with
  | h s ih =>
    constructor
    intro q e
    obtain ⟨u, rfl, edge⟩ := b e
    exact ih u edge

namespace KoreRuleSet

def tapeVar : Var := ⟨"Vart", sortVal, false⟩
def stateVar : Var := ⟨"Vars", sortVal, false⟩
def hookVar : Var := ⟨"Varh", sortVal, false⟩

def call (m : String) (t s h : Pat) : Picker → Pat
  | .rule i _ => ctor ("LblR'" ++ m ++ "'" ++ toString i) [t, s, h, intDV 0]
  | .pick a b => ctor "LblPickStep" [call m t s h a, call m t s h b]

variable (k : KoreRuleSet)

def args (t s h : Pat) := [call k.machine t s h k.picker, strDV k.machine, t, s, h]

def emitted : Rule :=
  ⟨[], sortCfg, cfg k.machine (.var tapeVar) (.var stateVar) (.var hookVar),
    ctor ("LblMStep'" ++ k.machine) (k.args (.var tapeVar) (.var stateVar) (.var hookVar)),
    [ctor "priority" [.lit "50"]], none, none⟩

def sortString : KSort := .app "SortString" []
def cfgArgs := [sortString, sortVal, sortVal, sortVal]
def fnAttrs := [ctor "function" []]
def ctorAttrs := [ctor "constructor" [], ctor "functional" [], ctor "injective" []]

def cfgDecl : SymbolDecl := ⟨"LblMCfg", [], cfgArgs, sortCfg, false, ctorAttrs⟩

private def evaluatorDecl (m : String) (i : Nat) : SymbolDecl :=
  ⟨"LblR'" ++ m ++ "'" ++ toString i, [],
    [sortVal, sortVal, sortVal, .app "SortInt" []], sortVal, false, fnAttrs⟩

def evaluators (m : String) : Picker → List SymbolDecl
  | .rule i _ => [evaluatorDecl m i]
  | .pick a b => evaluators m a ++ evaluators m b

private def evaluatorsWork (m : String) (work : List Picker) (acc : List SymbolDecl) : List SymbolDecl :=
  match work with
  | [] => acc
  | .rule i _ :: rest => evaluatorsWork m rest (evaluatorDecl m i :: acc)
  | .pick a b :: rest => evaluatorsWork m (b :: a :: rest) acc
termination_by (work.map sizeOf).sum
decreasing_by all_goals simp_wf; omega

private theorem evaluatorsWork_eq (m : String) (work : List Picker) (acc : List SymbolDecl) :
    evaluatorsWork m work acc = work.foldl (fun acc a => evaluators m a ++ acc) acc := by
  fun_induction evaluatorsWork <;>
    simp_all only [List.foldl_nil, List.foldl_cons, evaluators, List.singleton_append,
      List.append_assoc]

private def evaluatorsFast (m : String) (a : Picker) : List SymbolDecl :=
  evaluatorsWork m [a] []

@[csimp] theorem evaluators_eq_fast : evaluators = evaluatorsFast := by
  funext m a
  simp [evaluatorsFast, evaluatorsWork_eq]

def stepDecl : SymbolDecl :=
  ⟨"LblMStep'" ++ k.machine, [], sortVal :: cfgArgs, sortCfg, false, fnAttrs⟩

def symbols : List SymbolDecl :=
  cfgDecl :: k.stepDecl ::
  ⟨"LblMHalt", [], cfgArgs, sortCfg, false, ctorAttrs⟩ ::
  ⟨"LblMErr", [], [sortVal], sortCfg, false, ctorAttrs⟩ ::
  ⟨"LblPickStep", [], [sortVal, sortVal], sortVal, false, fnAttrs⟩ ::
  evaluators k.machine k.picker

def body : List Sentence :=
  [.sortDecl ⟨"SortMCfg", [], false, []⟩, .sortDecl ⟨"SortVal", [], false, []⟩,
   .sortDecl ⟨"SortString", [], false, []⟩, .sortDecl ⟨"SortInt", [], false, []⟩] ++
   (k.symbols.reverse.map Sentence.symbol) ++ [.ax k.emitted.formula]

def request : Request :=
  { definition := ⟨[], [⟨"KAYO-MACHINE", k.body, []⟩]⟩
    root := "KAYO-MACHINE"
    start := k.emitted.lhs }

def halt (t s h : Pat) := ctor "LblMHalt" [strDV k.machine, t, s, h]
def refusal (code : String) := ctor "LblMErr" [ctor "LblAbr" [ctor "LblRefused" [strDV code]]]

def output (t s h q : Pat) : Prop :=
  let p := cfg k.machine t s h
  (∃ t' s', q = cfg k.machine t' s' h ∧ k.picker.select p (.ok q)) ∨
  (∃ code, q = refusal code ∧ k.picker.select p (.error code)) ∨
  (q = k.halt t s h ∧ ¬ ∃ y, k.picker.select p y)

def raw (p q : Pat) : Prop := ∃ t s h, p = cfg k.machine t s h ∧ k.output t s h q

theorem projected {p q : Pat} :
    KoreStep k p q ↔ k.Config p ∧ k.Config q ∧ k.raw p q := by
  constructor
  · rintro ⟨⟨t, s, rfl⟩, ⟨u, v, rfl⟩, fire⟩
    exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, t, s, hooksNil, rfl, .inl ⟨u, v, rfl, fire⟩⟩
  · rintro ⟨hp, hq, t, s, h, rfl, out⟩
    refine ⟨hp, hq, ?_⟩
    rcases out with ⟨_, _, _, hit⟩ | ⟨_, rfl, _⟩ | ⟨rfl, _⟩
    · exact hit
    · obtain ⟨_, _, eq⟩ := hq
      exact False.elim ((by decide : "LblMErr" ≠ "LblMCfg") (ctor_inj.mp eq).1)
    · obtain ⟨_, _, eq⟩ := hq
      exact False.elim ((by decide : "LblMHalt" ≠ "LblMCfg") (ctor_inj.mp eq).1)

def algebra : KoreLean.Model where
  Val := Pat
  carrier := fun _ _ => True
  token := fun s v p => p = .dv s v
  rel := fun hd xs p =>
    if hd.name = "LblMStep'" ++ k.machine then
      ∃ t s h, xs = k.args t s h ∧ k.output t s h p
    else p = .app hd xs
  step := fun _ _ _ => False

def base : Frame := ⟨Model.standard, k.request.signature, Model.choice, k.algebra, fun _ => 50⟩
def frame := k.base.maximal

theorem scope : k.request.definition.scope k.request.root = k.request.definition.modules := by
  have empty : (KModule.mk "KAYO-MACHINE" k.body []).imports = [] := by
    simp [KModule.imports, body, List.filterMap_map, Function.comp_def]
  simp [Definition.scope, request, empty]

theorem sentences : k.request.signature.sentences = k.body := by
  change (Signature.ofModule k.request.definition k.request.root).sentences = _
  rw [Signature.ofModule, scope, Signature.sentences_ofSentences]
  simp [request]

theorem rules : k.request.signature.rules = [k.emitted] := by
  rw [Signature.rules, Signature.axioms, sentences]
  simp [body, List.filterMap_map, Function.comp_def]
  rw [show List.filterMap (fun _ => (none : Option Formula)) k.symbols = [] by simp]
  rfl

theorem declarations : k.request.signature.declarations = k.symbols.reverse := by
  rw [Signature.declarations, sentences]
  simp [body, List.filterMap_map, Function.comp_def]

theorem eval_attrs (m : String) (a : Picker) (d : SymbolDecl)
    (mem : d ∈ evaluators m a) : d.attrs = fnAttrs ∧ d.hooked = false := by
  induction a with
  | rule => simp [evaluators] at mem; subst d; exact ⟨rfl, rfl⟩
  | pick _ _ l r => exact (List.mem_append.mp mem).elim l r

theorem symbols_cases {d : SymbolDecl} (mem : d ∈ k.symbols) :
    (d.attrs = fnAttrs ∧ d.hooked = false) ∨
    (d.attrs = ctorAttrs ∧ d.hooked = false ∧ d.name ≠ "LblMStep'" ++ k.machine) := by
  simp only [symbols, List.mem_cons] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | h
  · exact .inr ⟨rfl, rfl, by intro e; have := congrArg String.toList e; simp [cfgDecl] at this⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl, by intro e; have := congrArg String.toList e; simp at this⟩
  · exact .inr ⟨rfl, rfl, by intro e; have := congrArg String.toList e; simp at this⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inl (eval_attrs _ _ _ h)

theorem clear : unopposed k.request.signature = true := by
  rw [unopposed, sentences, body, List.all_append, List.all_append]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, List.all_eq_true.mpr ?_⟩, rfl⟩
  intro s mem
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp mem
  change (!lawForm d && !d.hooked && (!hasAttr d.attrs "sortInjection" &&
    (!bare d.attrs "constructor" || stableConstructor d))) = true
  unfold lawForm stableConstructor
  rcases k.symbols_cases (List.mem_reverse.mp hd) with ⟨a,b⟩ | ⟨a,b,_⟩ <;> rw [a, b] <;> rfl

theorem typed : k.request.signature.result? k.request.start = some sortCfg := by
  have syms : k.request.signature.symbols =
      (Signature.ofModule k.request.definition k.request.root).symbols := rfl
  have start : k.request.start = .app ⟨"LblMCfg", []⟩
      [strDV k.machine, .var tapeVar, .var stateVar, .var hookVar] := rfl
  have hit : k.request.signature.symbols["LblMCfg"]? = some cfgDecl := by
    rw [syms, Signature.ofModule, scope, Signature.lookup_symbol]
    simp [request, body, symbols]
    rfl
  rw [start, Signature.result?, Signature.profile?]
  simp only [hit]
  rfl

theorem static : k.base.StaticRules := by
  intro r hr
  change r ∈ k.request.signature.rules at hr
  rw [rules, List.mem_singleton] at hr
  subst r
  have fin (a : Picker) :
      (call k.machine (.var tapeVar) (.var stateVar) (.var hookVar) a).finalForm = true := by
    induction a with
    | rule => rfl
    | pick a b ha hb => simp [call, ctor, Pat.finalForm, Pat.finalArgs, ha, hb]
  have rhs : k.emitted.rhs.finalForm = true := by
    simp [emitted, args, ctor, Pat.finalForm, Pat.finalArgs, fin, strDV]
  exact ⟨rfl, rhs, rhs⟩

theorem output_unique (one : k.picker.Single) {t s h p q : Pat}
    (a : k.output t s h p) (b : k.output t s h q) : p = q := by
  rcases a with ⟨_, _, _, hp⟩ | ⟨c, rfl, hp⟩ | ⟨rfl, hp⟩ <;>
    rcases b with ⟨_, _, _, hq⟩ | ⟨d, rfl, hq⟩ | ⟨rfl, hq⟩
  · exact Except.ok.inj (one hp hq)
  · cases one hp hq
  · exact (hq ⟨_, hp⟩).elim
  · cases one hp hq
  · exact congrArg refusal (Except.error.inj (one hp hq))
  · exact (hq ⟨_, hp⟩).elim
  · exact (hp ⟨_, hq⟩).elim
  · exact (hp ⟨_, hq⟩).elim
  · rfl

theorem unique (one : k.picker.Single) (f : Operation) : k.frame.M.SingleValued f := by
  intro xs _ p q a b
  change k.algebra.rel f.head xs p at a
  change k.algebra.rel f.head xs q at b
  simp only [algebra] at a b
  split at a
  · next eq =>
      rw [ite_eq_left eq] at b
      obtain ⟨t,s,h,rfl, hp⟩ := a
      obtain ⟨t',s',h',same,hq⟩ := b
      simp only [args, List.cons.injEq] at same
      obtain ⟨_, _, rfl, rfl, rfl, _⟩ := same
      exact k.output_unique one hp hq
  · next ne => rw [ite_eq_right ne] at b; exact a.trans b.symm

def Free (f : Operation) := f.head.name ≠ "LblMStep'" ++ k.machine

theorem free_of_decl {d f} (decl : Declared k.request.signature d f)
    (test : d.attrs ≠ fnAttrs) : k.Free f := by
  have mem := decl.1
  rw [declarations, List.mem_reverse] at mem
  rcases k.symbols_cases mem with ⟨eq, _⟩ | ⟨_, _, ne⟩
  · exact (test eq).elim
  · rw [decl.2.2.2]
    exact ne

theorem free_ctor {f} (c : ConstructorAt k.request.signature Model.choice f) : k.Free f := by
  obtain ⟨d, decl, mark, _⟩ := c
  exact k.free_of_decl decl (by intro e; rw [e] at mark; contradiction)

theorem rel {f} (free : k.Free f) (xs : List Pat) (p : Pat) :
    k.frame.M.rel f.head xs p ↔ p = Pat.app f.head xs := by
  change k.algebra.rel f.head xs p ↔ _
  unfold Free at free
  simp [algebra, free]

theorem functional (one : k.picker.Single) {f} (free : k.Free f) : k.frame.M.Functional f :=
  ⟨fun xs _ => ⟨_, (k.rel free xs _).mpr rfl⟩, k.unique one f⟩

theorem injective {f} (free : k.Free f) : k.frame.M.Injective f := by
  intro xs ys _ _ z hx hy
  exact (Pat.app.inj (((k.rel free _ _).mp hx).symm.trans ((k.rel free _ _).mp hy))).2

theorem realizes (one : k.picker.Single) : k.frame.Realizes Model.standard k.request := by
  refine ⟨rfl, rfl, (fun _ _ h => nomatch h), Frame.maximal_lawful k.static trivial ?_⟩
  have clear := k.clear
  have noCast {f} (cast : StrictCast k.request.signature f) : False := by
    obtain ⟨_, _, _, below, _⟩ := cast
    exact unopposed_no_below clear below
  have ctor {d f} (decl : Declared k.request.signature d f)
      (mark : constructorTerm d = true) : k.Free f := by
    apply k.free_of_decl decl
    intro e
    simp [constructorTerm, e, show hasAttr fnAttrs "function" = true by rfl] at mark
  have freeBare {d f key} (decl : Declared k.request.signature d f)
      (absent : bare fnAttrs key = false) (mark : bare d.attrs key = true) : k.Free f :=
    k.free_of_decl decl (fun eq => Bool.false_ne_true (absent.symm.trans (eq ▸ mark)))
  refine {
    sorted := ⟨fun _ _ => ⟨valUnit, trivial⟩, fun _ _ _ _ _ _ _ _ _ => trivial,
      fun _ _ _ _ _ => trivial, fun _ _ _ _ => ⟨trivial, trivial⟩⟩
    sentences := fun _ hf ha => False.elim (Bool.false_ne_true ((unopposed_no_assertion clear hf).symm.trans ha))
    aliases := fun d l r mem => False.elim (unopposed_no_alias clear d l r mem)
    attributes := ?_
    injections := ⟨fun _ _ h => False.elim (unopposed_no_below clear h),
      fun _ _ h => False.elim (unopposed_no_below clear h),
      fun _ _ _ h => False.elim (unopposed_no_below clear h),
      fun _ _ h => False.elim (unopposed_no_below clear h),
      fun _ _ _ h => False.elim (unopposed_no_below clear h)⟩
    units := Units.of_clear clear
    builtin := trivial
    extra := trivial }
  exact {
    presentation := Presentation.of_clear clear
    algebraic := Rulings.Algebra.of_clear clear
    functionBoundAt := fun _ f _ _ => k.unique one f
    totalBound := fun _ _ d m _ => (k.functional one (freeBare d rfl m)).1
    ctorTotal := fun _ _ d m => (k.functional one (ctor d m)).1
    ctorCount := fun _ _ d m _ => k.functional one (ctor d m)
    functional := fun _ _ d m _ => k.functional one (freeBare d rfl m)
    uniqueOutput := fun _ _ d m _ => k.functional one (freeBare d rfl m)
    injective := fun _ _ d m _ => k.injective (freeBare d rfl m)
    constructorTotal := fun _ _ c => (k.functional one (k.free_ctor c)).1
    monoAt := fun _ c _ => k.injective (k.free_ctor c)
    apartAt := by
      rintro f g cf _ _ cg ne _ z ⟨xs, _, hx⟩ ⟨ys, _, hy⟩
      rcases cf with c | cast
      · rcases cg with ⟨cast, _⟩ | ⟨d, _⟩ | cast
        · exact noCast cast
        · have a := (k.rel (k.free_ctor c) xs z).mp hx
          have b := (k.rel (k.free_ctor d) ys z).mp hy
          exact ne (congrArg Head.name (Pat.app.inj (a.symm.trans b)).1)
        · exact noCast cast.2
      · exact noCast cast.2
    cover := by
      rintro _ _ (h | ⟨h, _⟩)
      · exact False.elim ((by decide : Model.choice Point.constructorMeaning.key ≠ "constructors-for-sort") h)
      · exact False.elim ((by decide : Model.choice Point.constructorMeaning.key ≠ "constructors-unless-equated") h)
    finite := fun _ _ h => False.elim
      ((by decide : Model.choice Point.constructorMeaning.key ≠ "constructors-for-sort") h) }

def bind (t s h : Pat) : Valuation k.algebra :=
  ⟨fun x => if x = tapeVar then t else if x = stateVar then s else h, fun _ _ => False⟩

theorem lhs (σ : SortEnv) (ρ : Valuation k.algebra) (z : Pat) :
    k.algebra.denote σ ρ k.emitted.lhs z ↔
      z = cfg k.machine (ρ.elem tapeVar) (ρ.elem stateVar) (ρ.elem hookVar) := by
  have ne : "LblMCfg" ≠ "LblMStep'" ++ k.machine := by
    intro e
    have := congrArg String.toList e
    simp [String.toList_append] at this
  simp [emitted, Rule.lhs, cfg, ctor, strDV, KoreLean.Model.denote, KoreLean.Model.denoteArgs,
    algebra, Head.subst, KSort.substList, KSort.subst, tapeVar, stateVar, hookVar, ne]

theorem denote_call (σ : SortEnv) (ρ : Valuation k.algebra) (a : Picker) (z : k.algebra.Val) :
    k.algebra.denote σ ρ (call k.machine (.var tapeVar) (.var stateVar) (.var hookVar) a) z ↔
      z = call k.machine (ρ.elem tapeVar) (ρ.elem stateVar) (ρ.elem hookVar) a := by
  induction a generalizing z with
  | rule i fire =>
    have ne : "LblR'" ++ k.machine ++ "'" ++ i.repr ≠ "LblMStep'" ++ k.machine := by
      intro e
      have := congrArg String.toList e
      simp [String.toList_append] at this
    simp [call, ctor, KoreLean.Model.denote, KoreLean.Model.denoteArgs, intDV, algebra,
      Head.subst, KSort.substList, KSort.subst, tapeVar, stateVar, hookVar, ne]
  | pick a b ha hb =>
    have ne : "LblPickStep" ≠ "LblMStep'" ++ k.machine := by
      intro e
      have := congrArg String.toList e
      simp [String.toList_append] at this
    simp only [call, ctor, KoreLean.Model.denote, KoreLean.Model.denoteArgs, ha, hb]
    simp [algebra, Head.subst, KSort.substList, ne]

theorem rhs (σ : SortEnv) (ρ : Valuation k.algebra) (z : Pat) :
    k.algebra.denote σ ρ k.emitted.rhs z ↔
      k.output (ρ.elem tapeVar) (ρ.elem stateVar) (ρ.elem hookVar) z := by
  simp only [emitted, args, ctor, KoreLean.Model.denote, KoreLean.Model.denoteArgs, denote_call]
  simp [algebra, Head.subst, KSort.substList, KSort.subst, tapeVar, stateVar, hookVar,
    strDV, KoreLean.Model.denote, args]

  constructor
  · rintro ⟨_, _, _, ⟨_, rfl, rfl, rfl⟩, h⟩
    exact h
  · exact fun h => ⟨_, _, _, ⟨rfl, rfl, rfl, rfl⟩, h⟩

theorem rule_mem (r : Rule) : r ∈ k.base.sig.rules ↔ r = k.emitted := by
  change r ∈ k.request.signature.rules ↔ _
  rw [rules, List.mem_singleton]

theorem source (t s h : Pat) :
    k.base.MatchAt sortCfg k.emitted KSort.var (k.bind t s h) (cfg k.machine t s h) :=
  ⟨(k.rule_mem _).mpr rfl, (fun _ h => False.elim (List.not_mem_nil h)), rfl,
    (fun _ _ => ⟨trivial, fun _ _ => trivial⟩), (k.lhs _ _ _).mpr rfl⟩

theorem step_iff (p q : Pat) : k.frame.M.step sortCfg p q ↔ k.raw p q := by
  change k.base.Transition sortCfg p q ↔ _
  constructor
  · rintro ⟨r, σ, ρ, _, hit, out⟩
    obtain rfl := (k.rule_mem r).mp hit.1
    exact ⟨_, _, _, (k.lhs _ _ _).mp hit.2.2.2.2, (k.rhs σ ρ q).mp out⟩
  · rintro ⟨t, s, h, rfl, out⟩
    have hit := k.source t s h
    have result := (k.rhs KSort.var (k.bind t s h) q).mpr out
    refine ⟨_, _, _, ⟨⟨_, _, hit, .inr ⟨q, result⟩⟩, ?_⟩, hit, result⟩
    rintro r lt ⟨_, _, other, _⟩
    obtain rfl := (k.rule_mem r).mp other.1
    exact (Int.lt_irrefl _) lt

theorem hasStart (one : k.picker.Single) (t s h : Pat) : HasStart Model.standard k.request :=
  ⟨_, k.realizes one, Valuation.rebase (M := k.base.M) (k.bind t s h) k.base.Transition,
    (fun _ _ => ⟨trivial, fun _ _ => trivial⟩), cfg k.machine t s h,
    ((k.static.match_iff k.base.Transition _).mpr (k.source t s h)).2.2.2.2⟩

theorem raw_deterministic (one : k.picker.Single) : Deterministic k.raw := by
  rintro _ _ _ ⟨t, s, h, rfl, a⟩ ⟨u, v, g, eq, b⟩
  obtain ⟨rfl, rfl, rfl⟩ := cfg_inj.mp eq
  exact k.output_unique one a b

theorem final_of_stop {p q : Pat} (config : k.Config p) (stop : Terminal (KoreStep k) p)
    (last : k.raw p q) : Terminal k.raw q := by
  obtain ⟨t, s, rfl⟩ := config
  obtain ⟨_, _, _, eq, out⟩ := last
  obtain ⟨rfl, rfl, rfl⟩ := cfg_inj.mp eq
  rintro _ ⟨_, _, _, next, _⟩
  rcases out with ⟨_, _, rfl, hit⟩ | ⟨_, rfl, _⟩ | ⟨rfl, _⟩
  · exact stop ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, hit⟩
  · exact (by decide : "LblMErr" ≠ "LblMCfg") (ctor_inj.mp next).1
  · exact (by decide : "LblMHalt" ≠ "LblMCfg") (ctor_inj.mp next).1

end KoreRuleSet

structure RuleSound (k : KoreRuleSet) : Prop where
  realizes : k.frame.Realizes Model.standard k.request
  typed : k.request.signature.result? k.request.start = some sortCfg
  positive : k.frame.Positive
  exactSteps : ∀ p q, KoreStep k p q ↔ k.Config p ∧ k.Config q ∧ k.frame.M.step sortCfg p q

structure ModelRuleSound (k : KoreRuleSet) : Prop extends RuleSound k where
  p3 : P3 Model.standard k.request
  hasStart : HasStart Model.standard k.request
  deterministic : Deterministic k.raw

theorem model_rule_sound (k : KoreRuleSet) (one : k.picker.Single) : ModelRuleSound k where
  realizes := k.realizes one
  typed := k.typed
  positive := (k.realizes one).2.2.2.positive
  exactSteps := fun p q => by rw [k.step_iff, k.projected]
  p3 := Frame.hasModel (k.realizes one)
  hasStart := k.hasStart one fieldNil valUnit hooksNil
  deterministic := k.raw_deterministic one

theorem kore_raw_final (sound : ModelRuleSound k) (f : ForwardSim step encode k)
    (b : BackwardSim step encode k) (run : Star step s u) (stop : Terminal step u)
    (cfg : k.Config (encode u)) (finish : ∃ q, k.raw (encode u) q) :
    ∃ q, k.raw (encode u) q ∧ ∀ p,
      Star k.raw (encode s) p ∧ Terminal k.raw p ↔ p = q := by
  obtain ⟨q, last⟩ := finish
  have done := k.final_of_stop cfg ((kore_terminal_transfer f b).mpr stop) last
  have lift {p r} (path : KoreStar k p r) : Star k.raw p r := by
    induction path with
    | refl => exact .refl
    | step e _ ih => exact .step ((k.projected.mp e).2.2) ih
  have path := (lift (forward_sim_star f run)).trans (.step last .refl)
  exact ⟨q, last, fun _ => ⟨fun ⟨h, t⟩ => sound.deterministic.terminal_unique h path t done,
    by rintro rfl; exact ⟨path, done⟩⟩⟩

def KoreRuleSet.projectSteps (k : KoreRuleSet) (edge : Pat → Pat → Prop) : KoreRuleSet :=
  ⟨k.machine, .rule 0 fun p z => ∃ q, z = .ok q ∧ edge p q⟩

theorem KoreRuleSet.projectSteps_iff (k : KoreRuleSet) (edge : Pat → Pat → Prop) (p q : Pat) :
    KoreStep (k.projectSteps edge) p q ↔ k.Config p ∧ k.Config q ∧ edge p q := by
  simp [KoreStep, projectSteps, Picker.select, Config]

structure VerifiedSimulation (step : S → S → Prop) (encode : S → Pat) (k : KoreRuleSet) : Prop where
  forward : ForwardSim step encode k
  backward : BackwardSim step encode k

namespace VerifiedSimulation

theorem steps (sim : VerifiedSimulation step encode k) :
    KoreSteps k n (encode s) p ↔ ∃ u, p = encode u ∧ StepsN step n s u :=
  ⟨backward_sim_steps sim.backward, by rintro ⟨_, rfl, h⟩; exact forward_sim_steps sim.forward h⟩

theorem star (sim : VerifiedSimulation step encode k) :
    KoreStar k (encode s) p ↔ ∃ u, p = encode u ∧ Star step s u :=
  ⟨backward_sim_star sim.backward, by rintro ⟨_, rfl, h⟩; exact forward_sim_star sim.forward h⟩

theorem invariant (sim : VerifiedSimulation step encode k) {P : S → Prop}
    (pres : KayoSpec.Preserved step P) (init : P s) (run : KoreStar k (encode s) p) :
    ∃ u, p = encode u ∧ P u :=
  kore_invariant_transfer sim.backward pres init run

end VerifiedSimulation
end KayoBridge
