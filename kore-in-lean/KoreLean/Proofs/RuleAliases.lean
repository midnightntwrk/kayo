import KoreLean.Builtins.ScalarProof.Call
import KoreLean.Parser.RuleAliases
import KoreLean.Proofs.Results

namespace KoreLean.Parser.RuleAliases
open Exec

inductive ValueSteps (ss : List Sentence) : Pat → Pat → Prop where
  | done {p} (normal : mentions (aliases ss) p = false) : ValueSteps ss p p
  | step {p q} (used : mentions (aliases ss) p = true)
      (rest : ValueSteps ss (valueStep ss p) q) : ValueSteps ss p q

theorem values_sound (ss : List Sentence) (n : Nat) (p q : Pat)
    (ok : values ss n p = some q) : ValueSteps ss p q := by
  induction n generalizing p with
  | zero =>
    rw [values] at ok
    split at ok
    · contradiction
    next quiet => cases Option.some.inj ok; exact .done (by simpa using quiet)
  | succ n ih =>
    rw [values] at ok
    split at ok
    next used => exact .step used (ih _ ok)
    next quiet => cases Option.some.inj ok; exact .done (by simpa using quiet)

mutual
  /-- Derivation from the written alias declarations. Arguments are
      resolved before their application. Sort arguments are installed
      at each call, before following the next alias. A result is a
      normal form: no judgment leaves a supported application in place.
      No fuel, search order or computed rule index occurs here. -/
  inductive Expands (ss : List Sentence) : Pat → Pat → Prop where
    | conditions {p q} (steps : ValueSteps ss p q) : Expands ss p q
    | other {p : Pat} (shape : ∀ h args, p ≠ .app h args) : Expands ss p p
    | call {d : SymbolDecl} {xs : List Pat} {rhs : Pat} {us : List KSort}
        {args resolved : List Pat} {q : Pat}
        (kids : ExpandsAll ss args resolved)
        (decl : .aliasDecl d (.app ⟨d.name,d.params.map KSort.var⟩ xs) rhs ∈ ss)
        (sorts : d.params.length = us.length) (arity : xs.length = resolved.length)
        (ground : us.all KSort.ground = true) (closed : resolved.all constant = true)
        (linear : forwards xs rhs = true) (allowed : (elementFormals xs || additive xs rhs) = true)
        (next : Expands ss (rhs.subst (KSort.inst d.params us)
          (fun v => (xs.zip resolved).lookup (.var v))) q) :
        Expands ss (.app ⟨d.name,us⟩ args) q
    | stuck {h : Head} {args resolved : List Pat} (kids : ExpandsAll ss args resolved)
        (normal : ∀ s ∈ ss, apply? h resolved s = none) :
        Expands ss (.app h args) (.app h resolved)

  inductive ExpandsAll (ss : List Sentence) : List Pat → List Pat → Prop where
    | nil : ExpandsAll ss [] []
    | cons {p q : Pat} {ps qs : List Pat} (head : Expands ss p q) (tail : ExpandsAll ss ps qs) :
        ExpandsAll ss (p :: ps) (q :: qs)
end

theorem all_sound {ss : List Sentence} {f : Pat → Option Pat}
    (sound : ∀ p q, f p = some q → Expands ss p q) :
    ∀ ps qs, all f ps = some qs → ExpandsAll ss ps qs
  | [], qs, ok => by
    cases Option.some.inj ok
    exact .nil
  | p :: ps, qs, ok => by
    obtain ⟨q,head,rest⟩ := Builtin.CheckedCall.bind_some ok
    obtain ⟨rs,tail,eq⟩ := Builtin.CheckedCall.bind_some rest
    cases Option.some.inj eq
    exact .cons (sound p q head) (all_sound sound ps rs tail)

theorem expand_sound (ss : List Sentence) :
    ∀ (n : Nat) (p q : Pat), expand ss n p = some q → Expands ss p q := by
  intro n
  induction n with
  | zero => intro p q ok; cases ok
  | succ n ih =>
    intro p q ok
    cases p with
    | app h args =>
      obtain ⟨name0,sorts0⟩ := h
      rw [expand] at ok
      obtain ⟨resolved,kids,rest⟩ := Builtin.CheckedCall.bind_some ok
      have ks := all_sound ih args resolved kids
      split at rest
      next r hit =>
        obtain ⟨s,mem,step⟩ := List.exists_of_findSome?_eq_some hit
        unfold apply? at step
        split at step
        next d g xs rhs =>
          obtain ⟨guards,eq⟩ := Builtin.CheckedCall.guard_some step
          simp only [Bool.and_eq_true,beq_iff_eq] at guards
          obtain ⟨⟨⟨⟨⟨⟨⟨name,sorts⟩,lhs⟩,arity⟩,linear⟩,union⟩,closed⟩,ground⟩ := guards
          rw [lhs] at mem
          subst name0
          rw [← Option.some.inj eq] at rest
          exact .call ks mem sorts arity ground closed linear union (ih _ _ rest)
        next => contradiction
      next miss =>
        cases Option.some.inj rest
        exact .stuck ks (List.findSome?_eq_none_iff.mp miss)
    | _ =>
      cases Option.some.inj ok
      exact .other (fun _ _ eq => by cases eq)

/-- A bearing sentence has only its rule reading. In particular the
    relation cannot leave an alias that may denote a rewrite in place. -/
inductive SentenceStep (ss : List Sentence) : Sentence → Sentence → Prop where
  | rule {ps : List String} {p : Pat} {attrs : Attrs} {t : KSort} {l r : Pat}
      (derivation : Expands ss p (.bin .rewrites t l r))
      (clear : mentions (aliases ss) (.bin .rewrites t l r) = false) :
      SentenceStep ss (.ax ⟨ps,p,attrs⟩) (.ax ⟨ps,.bin .rewrites t l r,attrs⟩)
  | inert {s : Sentence} (quiet : bears ss s = false) : SentenceStep ss s s

theorem rule_shape {ss : List Sentence} {n : Nat} {s t : Sentence} (hit : rule? ss n s = some t) :
    ∃ ps p attrs u l r, s = .ax ⟨ps,p,attrs⟩ ∧ t = .ax ⟨ps,.bin .rewrites u l r,attrs⟩ ∧
      Expands ss p (.bin .rewrites u l r) ∧ mentions (aliases ss) (.bin .rewrites u l r) = false := by
  unfold rule? at hit
  split at hit
  next ps p attrs =>
    split at hit
    · dsimp only at hit
      generalize result : (if writesRewrite p then values ss n p else resolve ss n p) = res at hit
      split at hit
      next u l r =>
        split at hit
        · contradiction
        rename_i clear
        cases Option.some.inj hit
        refine ⟨ps,p,attrs,u,l,r,rfl,rfl,?_,by simpa using clear⟩
        split at result
        · exact .conditions (values_sound _ _ _ _ result)
        · exact expand_sound _ _ _ _ result
      next => contradiction
    · contradiction
  next => contradiction

theorem rule_sound (ss : List Sentence) (n : Nat) (s : Sentence)
    (ok : (bears ss s && (rule? ss n s).isNone) = false) :
    SentenceStep ss s ((rule? ss n s).getD s) := by
  cases hit : rule? ss n s with
  | none =>
    rw [hit] at ok
    exact .inert (by simpa using ok)
  | some t =>
    obtain ⟨ps,p,attrs,u,l,r,rfl,rfl,derivation,clear⟩ := rule_shape hit
    exact .rule derivation clear

theorem SentenceStep.rule_of_bears {ss : List Sentence} {s t : Sentence}
    (step : SentenceStep ss s t) (active : bears ss s = true) :
    ∃ ps p attrs u l r, s = .ax ⟨ps,p,attrs⟩ ∧ t = .ax ⟨ps,.bin .rewrites u l r,attrs⟩ ∧
      Expands ss p (.bin .rewrites u l r) ∧ mentions (aliases ss) (.bin .rewrites u l r) = false := by
  cases step with
  | rule derivation clear => exact ⟨_,_,_,_,_,_,rfl,rfl,derivation,clear⟩
  | inert quiet => rw [quiet] at active; contradiction

/-- After macro elimination, rule expansion preserves the order and
    attributes of all remaining sentences. -/
inductive RuleSteps : Request → Request → Prop where
  | quiet {x : Request} {m : KModule} (safe : contained x = true) (one : x.definition.modules = [m])
      (body : ∀ s ∈ m.sentences, bears m.sentences s = false)
      (start : startBears m.sentences x.start = false) : RuleSteps x x
  | scope {x : Request} (safe : contained x = true) (several : ∀ m, x.definition.modules ≠ [m])
      (body : ∀ s ∈ x.signature.sentences, bears x.signature.sentences s = false)
      (start : startBears x.signature.sentences x.start = false) : RuleSteps x x
  | moduleBody {x : Request} {m : KModule} {ss : List Sentence} {p : Pat}
      (safe : contained x = true) (one : x.definition.modules = [m])
      (body : ∃ f, ss = m.sentences.map f ∧ ∀ s ∈ m.sentences, SentenceStep m.sentences s (f s))
      (start : (Expands m.sentences x.start p ∧ constant p = true) ∨ p = x.start)
      (rest : startBears m.sentences p = false) :
      RuleSteps x {x with
        definition := {x.definition with modules := [{m with sentences := ss}]}
        start := p
        writtenCensus := preserve x}

structure Elaborates (x y : Request) : Prop where
  protectedRulesOK : protectedRules x = true
  expansion : ∃ z, eliminate? x = some z ∧ RuleSteps z y
  safe : surviving y = true

theorem Elaborates.written_containment {x y : Request} (derived : Elaborates x y)
    {s : Sentence} (mem : s ∈ x.definition.modules.flatMap KModule.sentences) :
    let ss := x.definition.modules.flatMap KModule.sentences
    let removed := macros ss x (hot ss)
    (declarationOK ss x (hot ss) removed s || removable ss x (hot ss) removed s) = true ∧
      isolated (hot ss) s = true := by
  have safe := derived.protectedRulesOK
  simp only [protectedRules,Bool.and_eq_true,List.all_eq_true] at safe
  exact ⟨safe.1.1.2 s mem,safe.1.2 s mem⟩

theorem Elaborates.containment {x y : Request} (derived : Elaborates x y)
    {s : Sentence} (mem : s ∈ y.signature.sentences) :
    let ss := y.signature.sentences
    declarationOK ss y (hot ss) (macros ss y (hot ss)) s = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp derived.safe).2 s mem

def Calls (ss : List Sentence) (a b : String) : Prop :=
  ∃ d lhs rhs, Sentence.aliasDecl d lhs rhs ∈ ss ∧ d.name = a ∧ b ∈ P1.references rhs

private theorem cycle_walk {ss : List Sentence} {a b : String}
    (edge : Calls ss a b) (back : Path (Calls ss) b a) (n : Nat) :
    P1.Spec.Walk (P1.aliasDependencies ss) n a := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨d,l,r,mem,rfl,_⟩ := edge
    exact ⟨_,List.mem_filterMap.mpr ⟨_,mem,rfl⟩,rfl⟩
  | succ n ih =>
    have tail : P1.Spec.Walk (P1.aliasDependencies ss) n b := by
      cases back with
      | refl => exact ih edge (.refl _)
      | cons next rest => exact ih next (rest.trans (.cons edge (.refl _)))
    obtain ⟨d,l,r,mem,rfl,ref⟩ := edge
    exact ⟨_,List.mem_filterMap.mpr ⟨_,mem,rfl⟩,⟨b,ref,tail⟩,rfl⟩

theorem acyclic_sound {ss : List Sentence} (ok : acyclic ss = true)
    {a b : String} (edge : Calls ss a b) : ¬Path (Calls ss) b a := by
  intro back
  have mem := (P1.Spec.survivors_iff _ _ _).mpr
    (cycle_walk edge back (P1.aliasDependencies ss).length)
  rw [List.isEmpty_iff.mp ok] at mem
  contradiction

theorem cycle_rejected {x : Request} {a b : String}
    (edge : Calls (x.definition.modules.flatMap KModule.sentences) a b)
    (back : Path (Calls (x.definition.modules.flatMap KModule.sentences)) b a) :
    elaborate x = .error ticket := by
  unfold elaborate
  split
  next ok =>
    simp only [protectedRules,Bool.and_eq_true] at ok
    exact False.elim (acyclic_sound ok.1.1.1 edge back)
  · rfl

theorem Elaborates.acyclic_written {x y : Request} (derived : Elaborates x y) :
    let ss := x.definition.modules.flatMap KModule.sentences
    ∀ {a b}, Calls ss a b → ¬Path (Calls ss) b a := by
  have ok := derived.protectedRulesOK
  simp only [protectedRules,Bool.and_eq_true] at ok
  exact fun {_ _} edge => acyclic_sound ok.1.1.1 edge

theorem Elaborates.acyclic_surviving {x y : Request} (derived : Elaborates x y)
    {d : SymbolDecl} {lhs rhs : Pat}
    (mem : Sentence.aliasDecl d lhs rhs ∈ y.signature.sentences) :
    ∀ b ∈ P1.references rhs, ¬Path (Calls y.signature.sentences) b d.name :=
  fun _ ref => acyclic_sound (Bool.and_eq_true_iff.mp derived.safe).1 ⟨d,lhs,rhs,mem,rfl,ref⟩

theorem Elaborates.surviving_additive {x y : Request} (derived : Elaborates x y)
    {d : SymbolDecl} {lhs rhs : Pat}
    (mem : Sentence.aliasDecl d lhs rhs ∈ y.signature.sentences) :
    let ss := y.signature.sentences
    let rules := hot ss
    ∃ h xs, lhs = .app h xs ∧ mentions (macros ss y rules) rhs = false ∧
      (if writesRewrite rhs || mentions rules rhs then elementFormals xs = true ∧ forwards xs rhs = true
       else (additive xs rhs = true ∧ hasConnective rhs = false) ∨
         (elementFormals xs = true ∧ diagonal xs rhs = true ∧ diagonalUses ss y d.name = true)) := by
  have ok := derived.containment mem
  cases lhs with
  | app h xs =>
    refine ⟨h,xs,rfl,?_⟩
    simp only [declarationOK,pointwise,Bool.and_eq_true,Bool.not_eq_true',
      Bool.or_eq_true] at ok ⊢
    split <;> grind
  | _ => contradiction

theorem Elaborates.surviving_diagonal_elemVars {x y : Request} (derived : Elaborates x y)
    {d : SymbolDecl} {h : Head} {xs : List Pat} {rhs : Pat}
    (mem : Sentence.aliasDecl d (.app h xs) rhs ∈ y.signature.sentences)
    (shape : diagonal xs rhs = true) :
    let ss := y.signature.sentences
    (∀ p ∈ diagonalPatterns y,
      P1.Spec.Everywhere (fun q => elementUse d.name q = true) p) ∧
    (∀ e l r, Sentence.aliasDecl e l r ∈ ss → e.name ≠ d.name →
      ∀ p ∈ sentencePatterns (.aliasDecl e l r), d.name ∉ P1.references p) := by
  have uses : diagonalUses y.signature.sentences y d.name = true := by
    have ok := derived.containment mem
    unfold diagonal at shape
    split at shape
    next a b t v body =>
      simp only [declarationOK,Bool.and_eq_true] at ok
      split at ok
      · have bad : forwards [.var a,.var b] (.bind .ex t v body) = true := (Bool.and_eq_true_iff.mp ok.2).2
        contradiction
      · have impossible : hasConnective (.bind .ex t v body) = true := rfl
        simp only [pointwise,impossible,Bool.not_true,Bool.and_false,Bool.false_or,Bool.and_eq_true] at ok
        exact ok.2.2
    · contradiction
  obtain ⟨apps,others⟩ := Bool.and_eq_true_iff.mp uses
  constructor
  · intro p hp
    exact (P1.Spec.every_iff (f := elementUse d.name) (fun _ => Iff.rfl) p).mp
      (List.all_eq_true.mp apps p hp)
  · intro e l r hm ne p hp
    have ok := List.all_eq_true.mp others _ hm
    have only := (Bool.or_eq_true_iff.mp ok).resolve_left (fun h => ne (eq_of_beq h))
    simpa using List.all_eq_true.mp only p hp

theorem elementUse_args {g : Head} {args : List Pat}
    (ok : elementUse g.name (.app g args) = true) :
    args.length = 2 ∧ ∀ a ∈ args, ∃ v, a = .var v ∧ v.isSet = false := by
  simp [elementUse] at ok
  refine ⟨ok.1,fun a ha => ?_⟩
  have yes := List.all_eq_true.mp ok.2 a ha
  cases a <;> simp at yes ⊢
  exact yes

theorem declaration_strict {ss : List Sentence} {x : Request} {rules removed : List String} {d : SymbolDecl} {h : Head}
    {xs : List Pat} {rhs : Pat} {u : Var}
    (ok : declarationOK ss x rules removed (.aliasDecl d (.app h xs) rhs) = true)
    (formal : Pat.var u ∈ xs) (set : u.isSet = true) : forcesEmpty u rhs = true := by
  have no : elementFormals xs ≠ true := by
    intro yes
    have h := List.all_eq_true.mp yes _ formal
    simp [set] at h
  simp only [declarationOK,Bool.and_eq_true] at ok
  have add : additive xs rhs = true := by
    have body := ok.2
    split at body
    · exact False.elim (no (Bool.and_eq_true_iff.mp body).1)
    · simp [pointwise,no] at body
      exact body.1
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp add _ formal)).1

theorem initial_sound (ss : List Sentence) (n : Nat) (p : Pat) :
    (Expands ss p (initial ss n p) ∧ constant (initial ss n p) = true) ∨ initial ss n p = p := by
  unfold initial
  split
  next q found =>
    split
    next closed => exact .inl ⟨expand_sound _ _ _ _ found,closed⟩
    next => exact .inr rfl
  next => exact .inr rfl

theorem module_sound {x y : Request} (safe : contained x = true)
    (run : expandRules? x = some y) : RuleSteps x y := by
  unfold expandRules? at run
  split at run
  next m one =>
    dsimp only at run
    split at run
    · contradiction
    next covered =>
      have steps : ∀ s ∈ m.sentences, (bears m.sentences s &&
          (rule? m.sentences (aliases m.sentences).length s).isNone) = false := by
        intro s mem
        cases h : (bears m.sentences s && (rule? m.sentences (aliases m.sentences).length s).isNone) with
        | false => rfl
        | true => exact False.elim (covered (List.any_eq_true.mpr ⟨s,mem,h⟩))
      split at run
      next none =>
        split at run
        · contradiction
        next start =>
          cases Option.some.inj run
          refine .quiet safe one ?_ (by simpa using start)
          intro s mem
          have unruled : (rule? m.sentences (aliases m.sentences).length s).isNone = true := by
            cases h : rule? m.sentences (aliases m.sentences).length s with
            | none => rfl
            | some t =>
              have found : m.sentences.any (fun s =>
                  (rule? m.sentences (aliases m.sentences).length s).isSome) = true :=
                List.any_eq_true.mpr ⟨s,mem,by rw [h]; rfl⟩
              rw [found] at none
              contradiction
          have both := steps s mem
          rw [unruled,Bool.and_true] at both
          exact both
      next =>
        split at run
        · contradiction
        next start =>
          cases Option.some.inj run
          exact .moduleBody safe one ⟨_,rfl,fun s mem => rule_sound _ _ s (steps s mem)⟩
            (initial_sound _ _ _) (by simpa [candidate] using start)
  next several =>
    dsimp only at run
    split at run
    · contradiction
    next covered =>
      simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at covered
      cases Option.some.inj run
      refine .scope safe (fun m one => several m one) ?_ covered.2
      intro s mem
      cases h : bears x.signature.sentences s with
      | false => rfl
      | true =>
        have found : x.signature.sentences.any (bears x.signature.sentences) = true :=
          List.any_eq_true.mpr ⟨s,mem,h⟩
        rw [found] at covered
        exact absurd covered.1 (by decide)

inductive Outcome (x : Request) : Except End Request → Prop where
  | ok {y : Request} (derived : Elaborates x y) (valid : P1.Answerable y) : Outcome x (.ok y)
  | refused {z y : Request} {id : String}
      (expanded : eliminate? x = some z) (rules : expandRules? z = some y)
      (invalid : P1.refusal y = some id) : Outcome x (.error (.refused id))
  | unread : Outcome x (.error ticket)

theorem checked (x : Request) : Outcome x (elaborate x) := by
  unfold elaborate
  split
  case isFalse => exact .unread
  next protectedOK =>
    unfold elaborateModule
    split
    · exact .unread
    next z expanded =>
      split
      · exact .unread
      next safe =>
        split
        · exact .unread
        next y rules =>
          split
          · exact .unread
          next clean =>
            split
            next id invalid => exact .refused expanded rules invalid
            next valid =>
              exact .ok ⟨protectedOK,
                ⟨z,expanded,module_sound (by simpa using safe) rules⟩,by simpa using clean⟩
                ((P1.refusal_none _).mp valid)

theorem accepted {x y : Request} (run : elaborate x = .ok y) :
    Elaborates x y ∧ P1.Answerable y := by
  have out := checked x
  rw [run] at out
  cases out with
  | ok derived valid => exact ⟨derived,valid⟩

/-- No accepted elaboration retains a bearing sentence of a single
    module: each is a rule sentence at its original position. -/
theorem Elaborates.complete {raw x y : Request} {m : KModule} (derived : Elaborates raw y)
    (expanded : eliminate? raw = some x)
    (one : x.definition.modules = [m]) {s : Sentence} (mem : s ∈ m.sentences)
    (active : bears m.sentences s = true) :
    ∃ ps p attrs u l r, s = .ax ⟨ps,p,attrs⟩ ∧ Expands m.sentences p (.bin .rewrites u l r) ∧
      mentions (aliases m.sentences) (.bin .rewrites u l r) = false ∧
      ∃ m', y.definition.modules = [m'] ∧ .ax ⟨ps,.bin .rewrites u l r,attrs⟩ ∈ m'.sentences := by
  obtain ⟨z,h,steps⟩ := derived.expansion
  cases Option.some.inj (expanded.symm.trans h)
  cases steps with
  | quiet _ one' body _ =>
    cases List.cons.inj (one.symm.trans one') |>.1
    rw [body s mem] at active
    contradiction
  | scope _ several => exact False.elim (several m one)
  | moduleBody _ one' body _ _ =>
    cases List.cons.inj (one.symm.trans one') |>.1
    obtain ⟨f,rfl,steps⟩ := body
    obtain ⟨ps,p,attrs,u,l,r,rfl,image,derivation,clear⟩ := (steps s mem).rule_of_bears active
    exact ⟨ps,p,attrs,u,l,r,rfl,derivation,clear,_,rfl,image ▸ List.mem_map_of_mem mem⟩

theorem source {text root start : String} {rs : Readings} {x y : Request}
    (parsed : read text root start rs = .ok (.accepted x y)) :
    SourceRequest text root start rs x ∧ Surface.Checked text start x ∧
      P1.Answerable x ∧ Elaborates (theoryInput text x) y ∧ P1.Answerable y := by
  unfold read at parsed
  cases raw : surfaceRequest text root start rs with
  | error _ => rw [raw] at parsed; contradiction
  | ok result =>
    rw [raw] at parsed
    cases result with
    | accepted z =>
      dsimp only at parsed
      cases run : elaborate (theoryInput text z) with
      | error e => rw [run] at parsed; cases Except.ok.inj parsed
      | ok w =>
        rw [run] at parsed
        dsimp only at parsed
        split at parsed
        · cases Except.ok.inj parsed
        cases Except.ok.inj parsed
        obtain ⟨grammar,valid,written⟩ := surfaceRequest_source raw
        exact ⟨grammar,written,valid,accepted run⟩
    | _ => cases Except.ok.inj parsed

/-- No accepted request holds a domain value t815 leaves unclassified. -/
theorem classified {text root start : String} {rs : Readings} {x y : Request}
    (parsed : read text root start rs = .ok (.accepted x y)) :
    Builtin.Outside.unread x = false ∧ Builtin.Outside.unread y = false := by
  unfold read at parsed
  cases raw : surfaceRequest text root start rs with
  | error _ => rw [raw] at parsed; contradiction
  | ok result =>
    rw [raw] at parsed
    cases result with
    | accepted z =>
      dsimp only at parsed
      cases run : elaborate (theoryInput text z) with
      | error e => rw [run] at parsed; cases Except.ok.inj parsed
      | ok w =>
        rw [run] at parsed
        dsimp only at parsed
        split at parsed
        · cases Except.ok.inj parsed
        next plain =>
          cases Except.ok.inj parsed
          exact Bool.or_eq_false_iff.mp (Bool.not_eq_true _ ▸ plain)
    | _ => cases Except.ok.inj parsed

/-- An end issued by the reader is a ticket or the P1 refusal of the
    candidate built from the checked source. -/
theorem halted {text root start : String} {rs : Readings} {x : Request} {e : End}
    (parsed : read text root start rs = .ok (.halted x e)) :
    SourceRequest text root start rs x ∧ P1.Answerable x ∧
      (e = ticket ∨ e = Builtin.Outside.ticket ∨
        ∃ id z y, e = .refused id ∧ eliminate? (theoryInput text x) = some z ∧
          expandRules? z = some y ∧ P1.refusal y = some id) := by
  unfold read at parsed
  cases raw : surfaceRequest text root start rs with
  | error _ => rw [raw] at parsed; contradiction
  | ok result =>
    rw [raw] at parsed
    cases result with
    | accepted z =>
      dsimp only at parsed
      cases run : elaborate (theoryInput text z) with
      | ok w =>
        rw [run] at parsed
        dsimp only at parsed
        split at parsed
        · cases Except.ok.inj parsed
          obtain ⟨grammar,valid,_⟩ := surfaceRequest_source raw
          exact ⟨grammar,valid,.inr (.inl rfl)⟩
        · cases Except.ok.inj parsed
      | error f =>
        rw [run] at parsed
        cases Except.ok.inj parsed
        obtain ⟨grammar,valid,_⟩ := surfaceRequest_source raw
        refine ⟨grammar,valid,?_⟩
        have out := checked (theoryInput text x)
        rw [run] at out
        cases out with
        | refused expanded rules invalid => exact .inr (.inr ⟨_,_,_,rfl,expanded,rules,invalid⟩)
        | unread => exact .inl rfl
    | _ => cases Except.ok.inj parsed

theorem graph {b : Backend} {std : Standard} {text root start : String} {rs : Readings}
    {x y : Request} {fs : List Pat} {rows : Certificate}
    (sound : b.Sound) (laws : b.Supports std)
    (parsed : read text root start rs = .ok (.accepted x y))
    (replay : verify (b.host y) y ⟨.finals fs,.graph rows⟩ = true) :
    (SourceRequest text root start rs x ∧ Surface.Checked text start x ∧
      P1.Answerable x ∧ Elaborates (theoryInput text x) y) ∧
    P1.Spec.Admissible y ∧ Writable y fs ∧ P2 std y fs :=
  have s := source parsed
  ⟨⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1⟩,sound.graph laws replay⟩

end KoreLean.Parser.RuleAliases
