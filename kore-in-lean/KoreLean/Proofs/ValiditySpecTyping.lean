import KoreLean.Proofs.ValiditySpecTree

namespace KoreLean.P1.Spec

def NameRule (V : Context) (p : Pat) : Prop :=
  (∀ s ∈ p.localSorts, SortNames V s) ∧
    match p with
    | .app h _ => ∃ d, Symbol V h.name d
    | _ => True

def Profile (V : Context) (h : Head) (args : List KSort) (result : KSort) : Prop :=
  ∃ d, Symbol V h.name d ∧ d.params.length = h.sorts.length ∧
    KSort.substList (KSort.inst d.params h.sorts) d.args = args ∧
    d.result.subst (KSort.inst d.params h.sorts) = result

/-- Result annotations are part of syntax except at applications.
    Bare string literals have no result sort. -/
def Result (V : Context) : Pat → KSort → Prop
  | .app h _, s => ∃ ts, Profile V h ts s
  | p, s => p.annotatedSort? = some s

inductive Arguments (V : Context) : List Pat → List KSort → Prop where
  | nil : Arguments V [] []
  | cons {p ps s ss} : Result V p s → Arguments V ps ss → Arguments V (p :: ps) (s :: ss)

def Application (V : Context) (h : Head) (ps : List Pat) : Prop :=
  ∃ ts s, Profile V h ts s ∧ Arguments V ps ts

def TypingRule (V : Context) (params : List String) (p : Pat) : Prop :=
  (∀ s ∈ p.localSorts, WellSorted V params s) ∧
    match p with
    | .app h ps => Application V h ps
    | .un _ s a | .test _ s _ a => Result V a s
    | .bin _ s a b | .cmp _ s _ a b => Result V a s ∧ Result V b s
    | .bind op s x a =>
      (x.isSet = op.fixed ∧ (op.fixed = true → x.ty = s)) ∧ Result V a s
    | _ => True

def Typed (V : Context) (params : List String) (p : Pat) (s : KSort) : Prop :=
  BoundPattern params p ∧ Everywhere (TypingRule V params) p ∧ Result V p s

variable {sig : Signature} {V : Context}

theorem namesOK_iff (pr : sig.Presents V) (p : Pat) :
    namesOK sig p = true ↔ Everywhere (NameRule V) p := by
  let check := fun q : Pat => q.localSorts.all (checksNames sig) &&
    match q with
    | .app h _ => sig.symbols.contains h.name
    | _ => true
  refine every_iff (f := check) (rule := NameRule V) ?_ p
  intro q
  cases q <;> simp only [check, NameRule, Bool.and_eq_true, List.all_eq_true,
    checksNames_iff pr, symbolExists_iff pr, and_true]

private theorem profile_of_lookup {h : Head} {d : SymbolDecl}
    (found : sig.symbols[h.name]? = some d) (arity : d.params.length = h.sorts.length) :
    sig.profile? h = some (KSort.substList (KSort.inst d.params h.sorts) d.args,
      d.result.subst (KSort.inst d.params h.sorts)) := by
  simp [Signature.profile?, found, guard, arity]

theorem profile_iff (pr : sig.Presents V) (h : Head) (ts : List KSort) (s : KSort) :
    sig.profile? h = some (ts, s) ↔ Profile V h ts s := by
  constructor
  · intro valid
    cases found : sig.symbols[h.name]? with
    | none => simp [Signature.profile?, found] at valid
    | some d =>
      by_cases arity : d.params.length = h.sorts.length
      · rw [profile_of_lookup (h := h) found arity, Option.some.injEq, Prod.mk.injEq] at valid
        exact ⟨d, (pr.symbol _ _).mp found, arity, valid⟩
      · simp [Signature.profile?, guard, found, arity] at valid
        contradiction
  · rintro ⟨d, declared, arity, rfl, rfl⟩
    exact profile_of_lookup (h := h) ((pr.symbol _ _).mpr declared) arity

theorem result_iff (pr : sig.Presents V) (p : Pat) (s : KSort) :
    sig.result? p = some s ↔ Result V p s := by
  cases p with
  | app h ps =>
    change (sig.profile? h).map Prod.snd = some s ↔ ∃ ts, Profile V h ts s
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨⟨ts, t⟩, found, eq⟩
      change t = s at eq
      subst t
      exact ⟨ts, (profile_iff pr _ _ _).mp found⟩
    · rintro ⟨ts, found⟩
      exact ⟨(ts, s), (profile_iff pr _ _ _).mpr found, rfl⟩
  | _ => rfl

theorem hasResult_iff (pr : sig.Presents V) (p : Pat) :
    (sig.result? p).isSome = true ↔ ∃ s, Result V p s := by
  rw [Option.isSome_iff_exists]
  exact exists_congr (result_iff pr p)

theorem argumentsOK_iff (pr : sig.Presents V) (ps : List Pat) (ts : List KSort) :
    argumentsOK sig ps ts = true ↔ Arguments V ps ts := by
  induction ps generalizing ts with
  | nil =>
    cases ts with
    | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
    | cons _ _ => exact ⟨fun h => by simp [argumentsOK] at h, fun h => by cases h⟩
  | cons p ps ih =>
    cases ts with
    | nil => exact ⟨fun h => by simp [argumentsOK] at h, fun h => by cases h⟩
    | cons t ts =>
      have tail := ih ts
      rw [argumentsOK, Bool.and_eq_true, beq_iff_eq] at tail
      rw [argumentsOK, List.length_cons, List.length_cons, Bool.and_eq_true, beq_iff_eq,
        Nat.succ.injEq, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
      constructor
      · rintro ⟨size, head, rest⟩
        exact .cons ((result_iff pr _ _).mp (eq_of_beq head)) (tail.mp ⟨size, rest⟩)
      · intro ok
        cases ok with
        | cons head rest =>
          have h := tail.mpr rest
          exact ⟨h.1, beq_of_eq ((result_iff pr _ _).mpr head), h.2⟩

private theorem application_iff (pr : sig.Presents V) (h : Head) (ps : List Pat) :
    (match sig.profile? h with
      | none => false
      | some (ts, _) => argumentsOK sig ps ts) = true ↔ Application V h ps := by
  cases prof : sig.profile? h with
  | none =>
    constructor
    · intro h; contradiction
    · rintro ⟨ts, s, ht, _⟩
      have good := (profile_iff pr _ _ _).mpr ht
      rw [prof] at good
      contradiction
  | some pair =>
    obtain ⟨ts, s⟩ := pair
    change argumentsOK sig ps ts = true ↔ _
    rw [argumentsOK_iff pr]
    constructor
    · exact fun args => ⟨ts, s, (profile_iff pr _ _ _).mp prof, args⟩
    · rintro ⟨us, u, hu, args⟩
      have same := Option.some.inj (prof.symm.trans ((profile_iff pr _ _ _).mpr hu))
      cases same
      exact args

theorem nodeOK_iff (pr : sig.Presents V) (params : List String) (p : Pat) :
    nodeOK sig params p = true ↔ TypingRule V params p := by
  unfold nodeOK TypingRule
  rw [Bool.and_eq_true]
  refine and_congr ?_ ?_
  · rw [List.all_eq_true]
    exact forall_congr' fun s => forall_congr' fun _ => sortOK_iff pr params s
  · cases p with
    | app h ps => exact application_iff pr h ps
    | bind op s x a =>
      cases fixed : op.fixed <;> simp [fixed, result_iff pr]
    | _ => simp only [Bool.and_eq_true, beq_iff_eq, result_iff pr]

theorem typed_iff (pr : sig.Presents V) (params : List String) (p : Pat) :
    patternOK sig params p = true ↔ ∃ s, Typed V params p s := by
  rw [patternOK, Bool.and_eq_true, Bool.and_eq_true, bindingOK_iff,
    every_iff (nodeOK_iff pr params), hasResult_iff pr]
  constructor
  · rintro ⟨⟨bindings, nodes⟩, s, result⟩
    exact ⟨s, bindings, nodes, result⟩
  · rintro ⟨s, bindings, nodes, result⟩
    exact ⟨⟨bindings, nodes⟩, s, result⟩

end KoreLean.P1.Spec
