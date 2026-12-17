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

def Facts (sig : Signature) (M : Model) : Prop :=
  ∀ f ∈ sig.axioms, factAxiom sig f = true → M.Satisfies sig f

def plugin : Plugin where
  spec := fun sig _ => Facts sig
  host := fun sig _ c =>
    let root := Pat.app c.op.head c.args
    if (Rulings.Unwritten.calls root).any (empty sig root) then .undefined else .unknown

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
  simp only [plugin]
  split
  next yes =>
    obtain ⟨p,_,found⟩ := List.any_eq_true.mp yes
    unfold empty at found
    split at found
    next g a _ =>
      obtain ⟨need,hit⟩ := Bool.and_eq_true_iff.mp found
      obtain ⟨f,mem,active⟩ := List.any_eq_true.mp hit
      exact fun live => impossible facts sorted typed mem active (Equality.requiresTerm_sound _ need live)
    next => contradiction
  next => exact True.intro

end KoreLean.Builtin.EmptyArgument
