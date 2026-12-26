import KoreLean.Builtins.Equality.Conditional
import KoreLean.Rulings.Unwritten

/-! Strict application propagates an empty argument through every enclosing
    application. Only negative axioms surviving the text repair pass count. -/

namespace KoreLean.Builtin.EmptyArgument

def bans (sig : Signature) (h : Head) (p : Pat) (f : Formula) : Bool :=
  match f.body with
  | .un .neg s a =>
    let body := match a with
      | .bin .conj _ b (.top _) => b
      | _ => a
    match body with
    | .app g [.var x] =>
      decide (g = h ∧ x.isSet = false ∧ f.params = [] ∧
        (a = body ∨ a = .bin .conj s body (.top s)) ∧
        sig.result? p = some x.ty ∧ p.every (P1.nodeOK sig []) = true ∧
        sig.profile? h = some ([x.ty],s) ∧ h.sorts.all (sig.sortOK []) = true) &&
        factAxiom sig f
    | _ => false
  | _ => false

def empty (sig : Signature) (root : Pat) : Pat → Bool
  | .app h [p] => Equality.requiresTerm (.app h [p]) root && sig.axioms.any (bans sig h p)
  | _ => false

def indexed (sig : Signature) (root : Pat) : Pat → Bool
  | .app h [p] => Equality.requiresTerm (.app h [p]) root && sig.negatives.any (bans sig h p)
  | _ => false

@[csimp] theorem empty_eq_indexed : @empty = @indexed := by
  funext sig root p
  unfold empty indexed
  split
  next h a _ =>
    rw [Signature.negatives_eq, List.any_filter]
    congr 2
    funext f
    unfold bans Signature.negative
    split <;> simp_all
  · rfl

private def bannedAt (sig : Signature) : Pat → Bool
  | .app h [p] => sig.negatives.any (bans sig h p)
  | _ => false

mutual
  private def scan (sig : Signature) : Pat → Bool
    | p@(.app _ ps) => bannedAt sig p || scanArgs sig ps
    | _ => false

  private def scanArgs (sig : Signature) : List Pat → Bool
    | [] => false
    | p :: ps => scan sig p || scanArgs sig ps
end

mutual
  private theorem scan_spec (sig : Signature) (p : Pat) :
      scan sig p = true ↔ ∃ q, Equality.requiresTerm q p = true ∧ bannedAt sig q = true := by
    cases p with
    | app h ps =>
      rw [scan, Bool.or_eq_true, scanArgs_spec]
      constructor
      · rintro (hit | ⟨q, need, hit⟩)
        · exact ⟨_, by simp [Equality.requiresTerm], hit⟩
        · exact ⟨q, by simp [Equality.requiresTerm, need], hit⟩
      · rintro ⟨q, need, hit⟩
        rw [Equality.requiresTerm, Bool.or_eq_true] at need
        rcases need with same | child
        · exact .inl ((eq_of_beq same).symm ▸ hit)
        · exact .inr ⟨q, child, hit⟩
    | _ =>
      change false = true ↔ _
      rw [Bool.false_eq_true, false_iff]
      rintro ⟨q, same, hit⟩
      have eq := eq_of_beq same
      cases eq
      exact Bool.false_ne_true hit

  private theorem scanArgs_spec (sig : Signature) (ps : List Pat) :
      scanArgs sig ps = true ↔ ∃ q, Equality.requiresArg q ps = true ∧ bannedAt sig q = true := by
    cases ps with
    | nil => simp [scanArgs, Equality.requiresArg]
    | cons p ps =>
      simp only [scanArgs, Bool.or_eq_true, scan_spec sig p, scanArgs_spec sig ps,
        Equality.requiresArg]
      constructor
      · rintro (⟨q, need, hit⟩ | ⟨q, need, hit⟩)
        · exact ⟨q, .inl need, hit⟩
        · exact ⟨q, .inr need, hit⟩
      · rintro ⟨q, need | need, hit⟩
        · exact .inl ⟨q, need, hit⟩
        · exact .inr ⟨q, need, hit⟩
end

private theorem calls_app (h : Head) (ps : List Pat) :
    Rulings.Unwritten.calls (.app h ps) = .app h ps :: ps.flatMap Rulings.Unwritten.calls := by
  unfold Rulings.Unwritten.calls
  rw [Pat.fold]
  dsimp only
  congr 1
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [Pat.foldList, List.flatten_cons, List.flatMap_cons, ih]

mutual
  private theorem required_mem_calls (h : Head) (arg root : Pat)
      (need : Equality.requiresTerm (.app h [arg]) root = true) :
      .app h [arg] ∈ Rulings.Unwritten.calls root := by
    cases root with
    | app g ps =>
      rw [Equality.requiresTerm, Bool.or_eq_true] at need
      rw [calls_app]
      rcases need with same | child
      · rw [eq_of_beq same]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (required_mem_callArgs h arg ps child)
    | _ => exact nomatch (eq_of_beq need)

  private theorem required_mem_callArgs (h : Head) (arg : Pat) (ps : List Pat)
      (need : Equality.requiresArg (.app h [arg]) ps = true) :
      .app h [arg] ∈ ps.flatMap Rulings.Unwritten.calls := by
    cases ps with
    | nil => contradiction
    | cons p ps =>
      rw [Equality.requiresArg, Bool.or_eq_true] at need
      rw [List.flatMap_cons, List.mem_append]
      exact need.elim
        (fun hit => .inl (required_mem_calls h arg p hit))
        (fun hit => .inr (required_mem_callArgs h arg ps hit))
end

private def hasEmpty (sig : Signature) (root : Pat) : Bool :=
  (Rulings.Unwritten.calls root).any (empty sig root)

private def hasEmptyFast (sig : Signature) (root : Pat) : Bool :=
  if sig.negatives.isEmpty then false else scan sig root

@[csimp] private theorem hasEmpty_eq_fast : hasEmpty = hasEmptyFast := by
  funext sig root
  apply Bool.eq_iff_iff.mpr
  simp only [hasEmpty, empty_eq_indexed, List.any_eq_true, hasEmptyFast]
  have spec (q : Pat) :
      indexed sig root q = true ↔ Equality.requiresTerm q root = true ∧ bannedAt sig q = true := by
    unfold indexed bannedAt
    split <;> simp
  constructor
  · rintro ⟨q, _, hit⟩
    obtain ⟨need, banned⟩ := (spec q).mp hit
    by_cases noneLeft : sig.negatives.isEmpty = true
    · have emptyList := List.isEmpty_iff.mp noneLeft
      unfold bannedAt at banned
      split at banned <;> simp [emptyList] at banned
    · rw [ite_eq_right noneLeft, scan_spec]
      exact ⟨q, need, banned⟩
  · split
    · intro impossible
      contradiction
    · intro found
      obtain ⟨q, need, banned⟩ := (scan_spec sig root).mp found
      refine ⟨q, ?_, (spec q).mpr ⟨need, banned⟩⟩
      unfold bannedAt at banned
      split at banned
      · exact required_mem_calls _ _ _ need
      · contradiction

def Facts (sig : Signature) (M : Model) : Prop :=
  ∀ f ∈ sig.axioms, factAxiom sig f = true → M.Satisfies sig f

def plugin : Plugin where
  spec := fun sig _ => Facts sig
  host := fun sig _ c =>
    let root := Pat.app c.op.head c.args
    if hasEmpty sig root then .undefined else .unknown

variable {sig : Signature} {M : Model} {ρ : Valuation M}

theorem impossible (facts : Facts sig M) (sorted : M.Sorted sig) (typed : ρ.Sorted sig KSort.var)
    {f : Formula} {h : Head} {p : Pat} (mem : f ∈ sig.axioms) (ok : bans sig h p f = true) :
    ¬ Inhabits (M.denotes ρ (.app h [p])) := by
  unfold bans at ok
  split at ok
  next s a eq =>
    dsimp only at ok
    split at ok
    next g x form =>
      obtain ⟨test,active⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨rfl,elem,params,shape,out,kids,prof,ts⟩ := of_decide_eq_true test
      rw [form] at shape
      rintro ⟨z,hz⟩
      rw [Model.denotes, Model.app_unary, Head.subst_id] at hz
      obtain ⟨u,den,rel⟩ := hz
      have input := sorted.of_every _ _ kids out ρ typed u den
      have output := sorted.symbols g _ _ prof ts [u] ⟨input,trivial⟩ z rel
      have put := typed.put (x := x) (v := u) (by rw [KSort.subst_id]; exact input)
      have ax := facts f mem active s (by rw [eq]; rfl) KSort.var
        (by rw [params]; intro _ m; cases m) _ put z (by rw [KSort.subst_id]; exact output)
      rw [eq,Model.denote,Model.unary] at ax
      have val : M.denotes (ρ.put x u) (.app g [.var x]) z := by
        rw [Model.denotes,Model.app_unary,Head.subst_id]
        exact ⟨u,by rw [Model.elem_iff elem]; simp [Valuation.put],rel⟩
      apply ax.2
      rcases shape with rfl | rfl
      · exact val
      · rw [Model.denote,Model.binary]
        exact ⟨val,by rw [Model.denote,KSort.subst_id]; exact output⟩
    next => contradiction
  next => contradiction

theorem plugin_sound : plugin.Sound := by
  intro sig rs choice ext M sorted facts h ps c ok ρ typed
  let root := Pat.app c.op.head c.args
  change CorrectResult M ρ c (if hasEmpty sig root then .undefined else .unknown)
  by_cases yes : hasEmpty sig root = true
  · rw [ite_eq_left yes]
    obtain ⟨p,_,found⟩ := List.any_eq_true.mp (show (Rulings.Unwritten.calls root).any
      (empty sig root) = true from yes)
    unfold empty at found
    split at found
    next g a _ =>
      obtain ⟨need,hit⟩ := Bool.and_eq_true_iff.mp found
      obtain ⟨f,mem,active⟩ := List.any_eq_true.mp hit
      exact fun live => impossible facts sorted typed mem active (Equality.requiresTerm_sound _ need live)
    next => contradiction
  · rw [ite_eq_right yes]
    exact True.intro

end KoreLean.Builtin.EmptyArgument
