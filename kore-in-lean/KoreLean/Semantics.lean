import KoreLean.Signature

namespace KoreLean

abbrev Region (α : Type) := α → Prop

def Included {α : Type} (a b : Region α) : Prop := ∀ x, a x → b x

def Inhabits {α : Type} (a : Region α) : Prop := ∃ x, a x

def SameRegion {α : Type} (a b : Region α) : Prop := ∀ x, a x ↔ b x

/-- A common universe permits overlapping carriers without implicit coercions.
    Sorting and nonemptiness are obligations on interpretations of a signature. -/
structure Model where
  Val : Type
  carrier : KSort → Region Val
  rel : Head → List Val → Region Val
  token : KSort → String → Region Val
  step : KSort → Val → Val → Prop

structure Valuation (M : Model) where
  elem : Var → M.Val
  sets : Var → Region M.Val

namespace Valuation

variable {M : Model}

def put (ρ : Valuation M) (x : Var) (v : M.Val) : Valuation M :=
  { ρ with elem := fun y => if y == x then v else ρ.elem y }

def putSet (ρ : Valuation M) (x : Var) (a : Region M.Val) : Valuation M :=
  { ρ with sets := fun y => if y == x then a else ρ.sets y }

def Sorted (ρ : Valuation M) (sig : Signature) (σ : SortEnv) : Prop :=
  ∀ x : Var, sig.sortOK [] (x.ty.subst σ) = true →
    M.carrier (x.ty.subst σ) (ρ.elem x) ∧ Included (ρ.sets x) (M.carrier (x.ty.subst σ))

end Valuation

def GroundEnv (sig : Signature) (params : List String) (σ : SortEnv) : Prop :=
  ∀ n ∈ params, sig.sortOK [] (σ n) = true

namespace Model

def TypedArgs (M : Model) : List KSort → List M.Val → Prop
  | [], [] => True
  | s :: ss, x :: xs => M.carrier s x ∧ M.TypedArgs ss xs
  | _, _ => False

def HasProfile (M : Model) (h : Head) (args : List KSort) (out : KSort) : Prop :=
  ∀ xs, M.TypedArgs args xs → Included (M.rel h xs) (M.carrier out)

structure Sorted (M : Model) (sig : Signature) : Prop where
  nonempty : ∀ s, sig.sortOK [] s = true → Inhabits (M.carrier s)
  symbols : ∀ h args out, sig.profile? h = some (args, out) →
    h.sorts.all (sig.sortOK []) = true → M.HasProfile h args out
  tokens : ∀ s t, sig.sortOK [] s = true → Included (M.token s t) (M.carrier s)
  steps : ∀ s x y, M.step s x y → M.carrier s x ∧ M.carrier s y

end Model
end KoreLean

namespace KoreLean.Fix

variable {α : Type}

def least (F : Region α → Region α) : Region α :=
  fun x => ∀ a, Included (F a) a → a x

def greatest (F : Region α → Region α) : Region α :=
  fun x => ∃ a, Included a (F a) ∧ a x

def Monotone (F : Region α → Region α) : Prop :=
  ∀ a b, Included a b → Included (F a) (F b)

variable {F : Region α → Region α}

theorem least_closed (h : Monotone F) : Included (F (least F)) (least F) :=
  fun x hx a ha => ha x (h _ a (fun _ hy => hy a ha) x hx)

theorem least_fixed (h : Monotone F) : SameRegion (least F) (F (least F)) :=
  fun x => ⟨fun hx => hx _ (h _ _ (least_closed h)), least_closed h x⟩

theorem greatest_closed (h : Monotone F) : Included (greatest F) (F (greatest F)) := by
  intro x hx
  obtain ⟨a, ha, hax⟩ := hx
  exact h a _ (fun _ hy => ⟨a, ha, hy⟩) x (ha x hax)

theorem greatest_fixed (h : Monotone F) : SameRegion (greatest F) (F (greatest F)) :=
  fun x => ⟨greatest_closed h x, fun hx => ⟨_, h _ _ (greatest_closed h), hx⟩⟩

end KoreLean.Fix

namespace KoreLean

namespace Model

def unary (M : Model) (s : KSort) (op : Unary) (p : Region M.Val) : Region M.Val :=
  match op with
  | .neg => fun z => M.carrier s z ∧ ¬ p z
  | .next => fun z => ∃ y, M.step s z y ∧ p y

def binary (M : Model) (s : KSort) (op : Binary)
    (p q : Region M.Val) : Region M.Val :=
  match op with
  | .conj => fun z => p z ∧ q z
  | .disj => fun z => p z ∨ q z
  | .imp => fun z => M.carrier s z ∧ (p z → q z)
  | .iff => fun z => M.carrier s z ∧ (p z ↔ q z)
  | .rewrites => fun z => M.carrier s z ∧ (p z → M.unary s .next q z)

def quantify (M : Model) (σ : SortEnv) (ρ : Valuation M) (op : Binder)
    (s : KSort) (x : Var) (body : Valuation M → Region M.Val) : Region M.Val :=
  let domain := M.carrier (x.ty.subst σ)
  let F := fun (a : Region M.Val) (z : M.Val) =>
    domain z ∧ body (ρ.putSet x (fun v => domain v ∧ a v)) z
  match op with
  | .ex => fun z => ∃ v, domain v ∧ body (ρ.put x v) z
  | .all => fun z => M.carrier s z ∧ ∀ v, domain v → body (ρ.put x v) z
  | .mu => Fix.least F
  | .nu => Fix.greatest F

def testRegion (M : Model) (a s : KSort) (op : TestOp) (p : Region M.Val) : Region M.Val :=
  fun z => M.carrier s z ∧
    match op with
    | .ceil => Inhabits p
    | .floor => Included (M.carrier a) p

def compareRegion (M : Model) (s : KSort) (op : CompareOp)
    (p q : Region M.Val) : Region M.Val :=
  fun z => M.carrier s z ∧
    match op with
    | .eq => SameRegion p q
    | .mem => ∃ v, p v ∧ q v

mutual
  /-- Evaluate with a sort substitution and an environment for the original binders.
      A bare string has no object sort and is excluded at the request boundary. -/
  def denote (M : Model) (σ : SortEnv) (ρ : Valuation M) : Pat → Region M.Val
    | .var x => if x.isSet then ρ.sets x else fun z => z = ρ.elem x
    | .lit _ => fun _ => False
    | .app h ps => fun z => ∃ xs, M.denoteArgs σ ρ ps xs ∧ M.rel (h.subst σ) xs z
    | .top s => M.carrier (s.subst σ)
    | .bot _ => fun _ => False
    | .un o s p => M.unary (s.subst σ) o (M.denote σ ρ p)
    | .bin o s p q => M.binary (s.subst σ) o (M.denote σ ρ p) (M.denote σ ρ q)
    | .bind b s x p => M.quantify σ ρ b (s.subst σ) x (fun η => M.denote σ η p)
    | .test o a s p => M.testRegion (a.subst σ) (s.subst σ) o (M.denote σ ρ p)
    | .cmp o _ s p q => M.compareRegion (s.subst σ) o (M.denote σ ρ p) (M.denote σ ρ q)
    | .dv s t => M.token (s.subst σ) t

  def denoteArgs (M : Model) (σ : SortEnv) (ρ : Valuation M) :
      List Pat → List M.Val → Prop
    | [] => fun xs => xs = []
    | p :: ps => fun xs => ∃ v vs, xs = v :: vs ∧ M.denote σ ρ p v ∧ M.denoteArgs σ ρ ps vs
end

def denotes (M : Model) (ρ : Valuation M) (p : Pat) := M.denote KSort.var ρ p

def unionOf (M : Model) (ρ : Valuation M) (ps : List Pat) : Region M.Val :=
  fun z => ∃ p ∈ ps, M.denotes ρ p z

def Satisfies (M : Model) (sig : Signature) (f : Formula) : Prop :=
  ∀ s, sig.result? f.body = some s →
  ∀ σ, GroundEnv sig f.params σ →
  ∀ ρ : Valuation M, ρ.Sorted sig σ →
  Included (M.carrier (s.subst σ)) (M.denote σ ρ f.body)

def Defines (M : Model) (sig : Signature) (d : SymbolDecl) (l r : Pat) : Prop :=
  ∀ σ, GroundEnv sig d.params σ →
  ∀ ρ : Valuation M, ρ.Sorted sig σ →
  SameRegion (M.denote σ ρ l) (M.denote σ ρ r)

end Model

abbrev Theory := Model → Prop

def Entails (T U : Theory) : Prop := ∀ M, T M → U M

def HasModel (T : Theory) : Prop := ∃ M, T M

end KoreLean
