import KoreLean.Semantics.Domains
import KoreLean.Semantics.Applications
import KoreLean.Rewriting
import KoreLean.Proofs.ValiditySpecTyping

namespace KoreLean
open P1.Spec

variable {V : P1.Spec.Context} {params : List String} {left : Pat} {s : KSort}

variable {sig : Signature}

theorem meetTrue_result (h : Result V left s) : Result V (meetTrue sig left) s := by
  unfold meetTrue
  split
  · exact h
  · split <;> exact h
  · exact h

private theorem meetTrue_under {rule : List Var → Pat → Prop}
    (meet : ∀ op a p q, rule [] (.bin op a p q) → rule [] (.bin op a (meetTrue sig p) (meetTrue sig q)))
    (test : ∀ b t p q, rule [] (.cmp .eq b t p q) → rule [] (.cmp .mem b t p q))
    (left : Pat) (h : Under rule [] left) : Under rule [] (meetTrue sig left) := by
  fun_induction meetTrue sig left with
  | case1 a p q left right =>
    cases h with
    | node head kids =>
      refine .node (meet _ _ _ _ head) ?_
      rw [children, List.forall_mem_cons, List.forall_mem_singleton]
      exact ⟨left (kids p (.head _)), right (kids q (.tail _ (.head _)))⟩
  | case2 b t p q =>
    cases h with
    | node head kids => exact .node (test _ _ _ _ head) kids
  | case3 | case4 => exact h

theorem meetTrue_typed (h : Typed V params left s) : Typed V params (meetTrue sig left) s :=
  ⟨meetTrue_under (fun _ _ _ _ x => x) (fun _ _ _ _ x => x) left h.1,
   meetTrue_under (fun _ _ _ _ x => ⟨x.1, meetTrue_result x.2.1, meetTrue_result x.2.2⟩)
     (fun _ _ _ _ x => x) left h.2.1, meetTrue_result h.2.2⟩

def readConjunct (sig : Signature) (p : Pat) : Pat :=
  if sig.atBool p then
    match p with
    | .cmp .eq b t a c => .cmp .mem b t a c
    | _ => p
  else p

theorem meetTrue_conjuncts (sig : Signature) (p : Pat) :
    conjuncts (meetTrue sig p) = (conjuncts p).map (readConjunct sig) := by
  fun_induction meetTrue sig p with
  | case1 _ _ _ l r => simp [conjuncts,l,r]
  | case2 | case3 => simp [conjuncts,readConjunct, *]
  | case4 p =>
    cases p with
    | bin op => cases op <;> first | rfl | grind
    | cmp op => cases op <;> first | rfl | grind
    | _ => rfl

def requirementHolds (sig : Signature) {M : Model} (σ : SortEnv) (ρ : Valuation M)
    (z : M.Val) (p : Pat) : Prop :=
  if sig.atBool p then
    match p with
    | .cmp .eq _ t l r =>
      M.carrier (t.subst σ) z ∧ ∃ v, M.denote σ ρ l v ∧ M.denote σ ρ r v
    | _ => M.denote σ ρ p z
  else M.denote σ ρ p z

theorem meetTrue_denote (sig : Signature) {M : Model} (σ : SortEnv) (ρ : Valuation M)
    (p : Pat) (z : M.Val) :
    M.denote σ ρ (meetTrue sig p) z ↔ ∀ q ∈ meets p, requirementHolds sig σ ρ z q := by
  fun_induction meetTrue sig p with
  | case1 _ _ _ l r => simp only [Model.denote,Model.binary,meets,List.forall_mem_append,l,r]
  | case2 | case3 =>
    simp only [meets,List.forall_mem_singleton,requirementHolds]
    split <;> first | rfl | contradiction
  | case4 p =>
    have one : meets p = [p] := by unfold meets; split <;> first | rfl | grind
    rw [one,List.forall_mem_singleton]
    unfold requirementHolds
    split
    · split <;> first | rfl | grind
    · rfl

namespace Plain

variable {M : Model} {σ : SortEnv} {ρ : Valuation M} {a b : Pat} {op : Binary}

private def Aligned (σ : SortEnv) (same : Var → Var → Bool) (ρ η : Valuation M) :=
  ∀ u v, same u v = true → M.denote σ ρ (.var u) = M.denote σ η (.var v)

variable {same : Var → Var → Bool} {η : Valuation M}

private theorem aligned_put (ok : Aligned σ same ρ η) {x y : Var}
    (hx : x.isSet = false) (hy : y.isSet = false) (z : M.Val) :
    Aligned σ (extend same x y) (ρ.put x z) (η.put y z) := by
  intro u v h
  by_cases eq : u = x
  · subst u
    have e : v = y := by simpa [extend] using h
    subst v
    simp [Model.denote,Valuation.put,hx,hy]
  · simp [extend,eq] at h
    simpa [Model.denote,Valuation.put,eq,h.1] using ok u v h.2

private theorem aligned_set (ok : Aligned σ same ρ η) {x y : Var}
    (hx : x.isSet = true) (hy : y.isSet = true) (z : Region M.Val) :
    Aligned σ (extend same x y) (ρ.putSet x z) (η.putSet y z) := by
  intro u v h
  by_cases eq : u = x
  · subst u
    have e : v = y := by simpa [extend] using h
    subst v
    simp [Model.denote,Valuation.putSet,hx,hy]
  · simp [extend,eq] at h
    simpa [Model.denote,Valuation.putSet,eq,h.1] using ok u v h.2

private inductive Valid : Pat → Prop where
  | node {p} : (match p with
      | .bind op _ x _ => x.isSet = op.fixed
      | _ => True) → (∀ q ∈ children p, Valid q) → Valid p

mutual
  private theorem alpha_eq {same : Var → Var → Bool} {ρ η : Valuation M} (p q : Pat) (valid : Valid p) (ok : Aligned σ same ρ η) (hit : alpha same p q = true) :
      M.denote σ ρ p = M.denote σ η q := by
    obtain ⟨root,kids⟩ := valid
    cases p <;> cases q <;> simp only [alpha,Bool.and_eq_true,beq_iff_eq] at hit <;> try contradiction
    case var.var => exact ok _ _ hit
    case app.app =>
      obtain ⟨rfl,h⟩ := hit
      rw [children] at kids
      rw [Model.denote,Model.denote,alphaArgs_eq _ _ kids ok h]
    case un.un =>
      obtain ⟨⟨rfl,rfl⟩,h⟩ := hit
      rw [Model.denote,Model.denote,alpha_eq _ _ (kids _ (.head _)) ok h]
    case bin.bin =>
      obtain ⟨⟨⟨rfl,rfl⟩,h⟩,k⟩ := hit
      rw [Model.denote,Model.denote,alpha_eq _ _ (kids _ (.head _)) ok h,alpha_eq _ _ (kids _ (.tail _ (.head _))) ok k]
    case test.test =>
      obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,h⟩ := hit
      rw [Model.denote,Model.denote,alpha_eq _ _ (kids _ (.head _)) ok h]
    case cmp.cmp =>
      obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,h⟩,k⟩ := hit
      rw [Model.denote,Model.denote,alpha_eq _ _ (kids _ (.head _)) ok h,alpha_eq _ _ (kids _ (.tail _ (.head _))) ok k]
    case bind.bind b s x a c t y d =>
      obtain ⟨⟨⟨⟨rfl,rfl⟩,ty⟩,kind⟩,h⟩ := hit
      have hx : x.isSet = b.fixed := root
      have hy := kind.symm.trans hx
      rw [Model.denote,Model.denote]
      cases b with
      | ex | all =>
        have body := fun z => alpha_eq a d (kids _ (.head _)) (aligned_put ok hx hy z) h
        simp only [Model.quantify,ty,body]
      | mu | nu =>
        have body := fun z => alpha_eq a d (kids _ (.head _)) (aligned_set ok hx hy z) h
        simp only [Model.quantify,ty,body]
    all_goals simp_all only [Model.denote] <;> grind

  private theorem alphaArgs_eq {same : Var → Var → Bool} {ρ η : Valuation M} (ps qs : List Pat) (kids : ∀ p ∈ ps, Valid p) (ok : Aligned σ same ρ η)
      (hit : alphaArgs same ps qs = true) : M.denoteArgs σ ρ ps = M.denoteArgs σ η qs := by
    cases ps <;> cases qs <;> try contradiction
    · rfl
    obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp hit
    rw [Model.denoteArgs,Model.denoteArgs,alpha_eq _ _ (kids _ (.head _)) ok h,alphaArgs_eq _ _ (List.forall_mem_cons.mp kids).2 ok k]
end

private theorem alpha_denote (valid : Valid a) (hit : alpha (· == ·) a b = true) :
    M.denote σ ρ a = M.denote σ ρ b :=
  alpha_eq a b valid (fun _ _ eq => by rw [eq_of_beq eq]) hit

theorem alpha_denote_of_every {check : Pat → Bool}
    (kind : ∀ op s x p, check (.bind op s x p) = true → x.isSet = op.fixed)
    (ok : a.every check = true) (hit : alpha (· == ·) a b = true) :
    M.denote σ ρ a = M.denote σ ρ b := by
  refine alpha_denote ?_ hit
  have tree := (every_iff (f := check) (fun _ => Iff.rfl) a).mp ok
  unfold Everywhere at tree
  clear hit ok
  generalize ([] : List Var) = env at tree
  induction tree with
  | @node _ p root _ ih =>
    apply Valid.node _ ih
    cases p <;> first | trivial | exact kind _ _ _ _ root

private theorem unique_mem {ps : List Pat} {p : Pat} (hp : p ∈ unique ps) : p ∈ ps := by
  cases ps with
  | nil => contradiction
  | cons a xs =>
    change p ∈ uniqueFrom a xs at hp
    induction xs generalizing a with
    | nil => exact hp
    | cons b bs ih =>
      rw [uniqueFrom] at hp
      split at hp
      · simp only [List.mem_cons] at *
        grind
      · exact (List.mem_cons.mp hp).elim (fun e => e ▸ .head _) (fun h => .tail _ (ih _ h))

private theorem unique_ne {ps : List Pat} (ne : ps ≠ []) : unique ps ≠ [] := by
  cases ps with
  | nil => contradiction
  | cons a xs =>
    change uniqueFrom a xs ≠ []
    induction xs generalizing a with
    | nil => simp [uniqueFrom]
    | cons b bs ih => rw [uniqueFrom]; split <;> simp [ih]

private theorem unique_forall {ps : List Pat} (ok : ∀ p ∈ ps, Valid p)
    (D : Region M.Val → Prop) :
    (∀ p ∈ unique ps, D (M.denote σ ρ p)) ↔ ∀ p ∈ ps, D (M.denote σ ρ p) := by
  cases ps with
  | nil => rfl
  | cons a xs =>
    change (∀ p ∈ uniqueFrom a xs, _) ↔ _
    induction xs generalizing a with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.forall_mem_cons] at ok
      rw [uniqueFrom]
      split
      next hit =>
        rw [ih a (List.forall_mem_cons.mpr ⟨ok.1,ok.2.2⟩)]
        simp [alpha_denote (σ := σ) (ρ := ρ) ok.1 hit]
      · rw [List.forall_mem_cons,ih b (List.forall_mem_cons.mpr ok.2)]
        simp

private def holdsAt (op : Binary) (D : Pat → Prop) (ps : List Pat) :=
  if op = .conj then ∀ p ∈ ps, D p else ∃ p ∈ ps, D p

private theorem parts_hit (op : Binary) (s : KSort) (p : Pat) : ∃ q, q ∈ parts op s p := by
  fun_induction parts op s p with
  | case1 _ _ _ _ _ ih _ =>
    obtain ⟨q,h⟩ := ih
    exact ⟨q,List.mem_append_left _ h⟩
  | _ => exact ⟨_,.head _⟩

private theorem parts_iff (s : KSort) (p : Pat) (z : M.Val) (kind : op = .conj ∨ op = .disj) :
    holdsAt op (fun q => M.denote σ ρ q z) (parts op s p) ↔ M.denote σ ρ p z := by
  fun_induction parts op s p with
  | case1 b t l r same ih jh =>
    simp only [Bool.and_eq_true,beq_iff_eq] at same
    obtain ⟨rfl,rfl⟩ := same
    rcases kind with rfl|rfl <;>
      simp [holdsAt, List.mem_append, or_imp, forall_and, or_and_right, exists_or,
        Model.denote, Model.binary] at ih jh ⊢ <;> grind
  | _ => simp [holdsAt]

private theorem nest_iff (s : KSort) (ps : List Pat) (z : M.Val) (kind : op = .conj ∨ op = .disj)
    (ne : ps ≠ []) :
    M.denote σ ρ (nest op s ps) z ↔ holdsAt op (fun q => M.denote σ ρ q z) ps := by
  fun_induction nest op s ps with
  | case1 => contradiction
  | case2 => simp [holdsAt]
  | case3 a b rest ih =>
    have tail := ih (by simp)
    rcases kind with rfl|rfl <;>
      simp only [Model.denote,Model.binary,tail] <;> simp [holdsAt]

private def atomic : Pat → Bool
  | .un .neg .. | .bin .conj .. | .bin .disj .. => false
  | _ => true

private inductive Safe (M : Model) (σ : SortEnv) (ρ : Valuation M) (s : KSort) : Pat → Prop where
  | other {p} : atomic p = true → Valid p →
      Included (M.denote σ ρ p) (M.carrier (s.subst σ)) → Safe M σ ρ s p
  | neg {p} : Safe M σ ρ s p → Safe M σ ρ s (.un .neg s p)
  | conj {p q} : Safe M σ ρ s p → Safe M σ ρ s q → Safe M σ ρ s (.bin .conj s p q)
  | disj {p q} : Safe M σ ρ s p → Safe M σ ρ s q → Safe M σ ρ s (.bin .disj s p q)

private theorem Safe.inside (h : Safe M σ ρ s a) :
    Included (M.denote σ ρ a) (M.carrier (s.subst σ)) := by
  induction h with
  | other _ _ sub => exact sub
  | neg => exact fun _ h => h.1
  | conj _ _ l _ => exact fun z h => l z h.1
  | disj _ _ l r => exact fun z h => Or.elim h (l z) (r z)

private theorem Safe.valid (h : Safe M σ ρ s a) : Valid a := by
  induction h with
  | other _ ok _ => exact ok
  | neg _ ih => exact .node trivial (List.forall_mem_singleton.mpr ih)
  | conj _ _ l r | disj _ _ l r =>
    exact .node trivial (List.forall_mem_cons.mpr ⟨l,List.forall_mem_singleton.mpr r⟩)

private theorem safe_top : Safe M σ ρ s (.top s) :=
  .other rfl (.node trivial (by simp [children])) (fun _ h => h)

private theorem safe_bot : Safe M σ ρ s (.bot s) :=
  .other rfl (.node trivial (by simp [children])) (fun _ h => False.elim h)

private theorem parts_safe (p : Pat) (h : Safe M σ ρ s p) (kind : op = .conj ∨ op = .disj) :
    ∀ q ∈ parts op s p, Safe M σ ρ s q := by
  fun_induction parts op s p with
  | case1 _ _ _ _ same ih jh =>
    simp only [Bool.and_eq_true,beq_iff_eq] at same
    obtain ⟨rfl,rfl⟩ := same
    rcases kind with rfl|rfl <;> cases h <;> try contradiction
    all_goals
      rename_i l r
      exact List.forall_mem_append.mpr ⟨ih l,jh r⟩
  | _ => exact List.forall_mem_singleton.mpr h

private theorem subsumes_sound {n : Nat} (hit : subsumes s n a b = true)
    (ha : Safe M σ ρ s a) (hb : Safe M σ ρ s b) :
    Included (M.denote σ ρ a) (M.denote σ ρ b) := by
  induction n generalizing a b with
  | zero => contradiction
  | succ n ih =>
    intro z h
    unfold subsumes subsumesBy at hit
    split at hit
    next eq =>
      rwa [← alpha_denote (ρ := ρ) ha.valid eq]
    have left (hit : (parts .conj s a).any (fun p => subsumes s n p b) = true) :
        M.denote σ ρ b z := by
      obtain ⟨p,mem,sub⟩ := List.any_eq_true.mp hit
      have all := (parts_iff s a z (.inl rfl)).mpr h
      exact ih sub (parts_safe a ha (.inl rfl) p mem) hb z (all p mem)
    have right (hit : (parts .disj s b).any (fun q => subsumes s n a q) = true) :
        M.denote σ ρ b z := by
      obtain ⟨q,mem,sub⟩ := List.any_eq_true.mp hit
      exact (parts_iff s b z (.inr rfl)).mp ⟨q,mem,ih sub ha (parts_safe b hb (.inr rfl) q mem) z h⟩
    split at hit <;> try simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hit
    · exact False.elim h
    · subst_vars; exact ha.inside z h
    · cases ha with
      | other => contradiction
      | disj l r => exact Or.elim h (ih hit.1.2 l hb z) (ih hit.2 r hb z)
    · cases hb with
      | other => contradiction
      | conj l r => exact ⟨ih hit.1.2 ha l z h,ih hit.2 ha r z h⟩
    · exact hit.elim (fun e => left e.2) (fun e => right e.2)
    · exact left hit.2
    · exact right hit.2
    · cases ha with
      | other => contradiction
      | neg l =>
        cases hb with
        | other => contradiction
        | neg r => exact ⟨h.1,fun d => h.2 (ih hit.2 r l z d)⟩
    · contradiction

private theorem fold_context (o : Pat) (os : List Pat) (kind : op = .conj ∨ op = .disj)
    (good : ∀ p ∈ o :: os, Safe M σ ρ s p) (z : M.Val) :
    Safe M σ ρ s (os.foldl (.bin op s) o) ∧
    (M.denote σ ρ (os.foldl (.bin op s) o) z ↔ holdsAt op (fun p => M.denote σ ρ p z) (o :: os)) := by
  induction os generalizing o with
  | nil => exact ⟨good o (.head _),by simp [holdsAt]⟩
  | cons p ps ih =>
    simp only [List.forall_mem_cons] at good
    have pair : Safe M σ ρ s (.bin op s o p) := by
      rcases kind with rfl|rfl
      · exact .conj good.1 good.2.1
      · exact .disj good.1 good.2.1
    obtain ⟨ok,eq⟩ := ih _ (List.forall_mem_cons.mpr ⟨pair,good.2.2⟩)
    refine ⟨ok,eq.trans ?_⟩
    rcases kind with rfl|rfl <;> simp [holdsAt,Model.denote,Model.binary,and_assoc,or_assoc]

private theorem prune_ne (op : Binary) (s : KSort) (acc rest : List Pat)
    (ne : acc.reverse ++ rest ≠ []) : prune op s acc rest ≠ [] := by
  induction rest generalizing acc with
  | nil => simpa [prune] using ne
  | cons y ys ih =>
    rw [prune]
    split
    next hit =>
      apply ih
      intro empty
      rw [empty,redundant] at hit
      contradiction
    · exact ih _ (by simp)

private theorem prune_typed {P : Pat → Prop} (op : Binary) (s : KSort) (acc rest : List Pat)
    (good : ∀ p ∈ acc.reverse ++ rest, P p) : ∀ p ∈ prune op s acc rest, P p := by
  induction rest generalizing acc with
  | nil => simpa [prune] using good
  | cons y ys ih =>
    rw [prune]
    split <;> apply ih <;> simp only [List.forall_mem_append,List.forall_mem_cons,
      List.reverse_cons] at good ⊢ <;> grind

private theorem prune_denote (acc rest : List Pat) (kind : op = .conj ∨ op = .disj)
    (good : ∀ p ∈ acc.reverse ++ rest, Safe M σ ρ s p) (z : M.Val) :
    holdsAt op (fun p => M.denote σ ρ p z) (prune op s acc rest) ↔
      holdsAt op (fun p => M.denote σ ρ p z) (acc.reverse ++ rest) := by
  induction rest generalizing acc with
  | nil => simp [prune]
  | cons y ys ih =>
    rw [prune]
    split
    next hit =>
      have hy := good y (by simp)
      have others : ∀ p ∈ acc.reverse ++ ys, Safe M σ ρ s p :=
        fun p hp => good p (by simp at hp ⊢; grind)
      rw [ih acc others]
      have swap : holdsAt op (fun p => M.denote σ ρ p z) (acc.reverse ++ y :: ys) ↔
          holdsAt op (fun p => M.denote σ ρ p z) (y :: (acc.reverse ++ ys)) := by
        simp only [holdsAt, (List.perm_middle (a := y) (l₁ := acc.reverse) (l₂ := ys)).mem_iff]
      rw [swap]
      generalize acc.reverse ++ ys = xs at hit others ⊢
      cases xs with
      | nil => contradiction
      | cons o os =>
        obtain ⟨safe,eq⟩ := fold_context o os kind others z
        rcases kind with rfl|rfl
        · have h := subsumes_sound hit safe hy z
          simp only [holdsAt,ite_true,List.forall_mem_cons] at eq ⊢
          grind
        · have h := subsumes_sound hit hy safe z
          simp [holdsAt] at eq ⊢
          grind
    · simpa using ih (y :: acc) (by simpa using good)

variable {absorb : Bool} {scope : List Var}

private theorem join_ne (absorb : Bool) (op : Binary) (s : KSort) (a b : Pat) :
    joinParts scope absorb op s a b ≠ [] := by
  unfold joinParts
  dsimp only
  generalize e : List.mergeSort _ _ = ps
  obtain ⟨x,hx⟩ := parts_hit op s a
  have mem : x ∈ ps := by
    rw [← e,List.mem_mergeSort,List.mem_append]
    exact .inl hx
  have ne := unique_ne (ps := ps) (fun empty => List.not_mem_nil (empty ▸ mem))
  split
  · exact prune_ne op s [] _ ne
  · exact ne

private theorem join_eq (ha : Safe M σ ρ s a) (hb : Safe M σ ρ s b) (kind : op = .conj ∨ op = .disj) :
    M.denote σ ρ (join scope absorb op s a b) = M.denote σ ρ (.bin op s a b) := by
  funext z
  apply propext
  rw [join,nest_iff s _ z kind (join_ne (scope := scope) absorb op s a b)]
  unfold joinParts
  dsimp only
  generalize h : List.mergeSort _ _ = ps
  have mem (p : Pat) : p ∈ ps ↔ p ∈ parts op s a ∨ p ∈ parts op s b := by
    rw [← h,List.mem_mergeSort,List.mem_append]
  have da := parts_iff (σ := σ) (ρ := ρ) s a z kind
  have db := parts_iff (σ := σ) (ρ := ρ) s b z kind
  have safe : ∀ p ∈ ps, Safe M σ ρ s p := fun p hp =>
    ((mem p).mp hp).elim (parts_safe a ha kind p) (parts_safe b hb kind p)
  have valid := fun p hp => (safe p hp).valid
  have clean : holdsAt op (fun p => M.denote σ ρ p z) (unique ps) ↔
      holdsAt op (fun p => M.denote σ ρ p z) ps := by
    unfold holdsAt
    split
    · exact unique_forall valid (fun d => d z)
    · have h := unique_forall (σ := σ) (ρ := ρ) valid (fun d => ¬d z)
      simpa using not_congr h
  have good : ∀ p ∈ unique ps, Safe M σ ρ s p := fun p hp => safe p (unique_mem hp)
  suffices holdsAt op (fun p => M.denote σ ρ p z) ps ↔ M.denote σ ρ (.bin op s a b) z by
    split
    · exact (prune_denote [] _ kind good z).trans (clean.trans this)
    · exact clean.trans this
  rcases kind with rfl|rfl <;>
    simp only [Model.denote,Model.binary,← da,← db] <;>
    simp [holdsAt,mem,or_imp,forall_and,or_and_right,exists_or]

private theorem joinParts_mem {p : Pat} (hp : p ∈ joinParts scope absorb op s a b) :
    p ∈ parts op s a ∨ p ∈ parts op s b := by
  unfold joinParts at hp
  dsimp only at hp
  split at hp
  · apply prune_typed (P := fun p => p ∈ parts op s a ∨ p ∈ parts op s b) op s [] _ _ p hp
    intro q hq
    simpa using unique_mem hq
  · simpa using unique_mem hp

private theorem join_safe (ha : Safe M σ ρ s a) (hb : Safe M σ ρ s b)
    (kind : op = .conj ∨ op = .disj) : Safe M σ ρ s (join scope absorb op s a b) := by
  have all : ∀ p ∈ joinParts scope absorb op s a b, Safe M σ ρ s p := fun p hp =>
    (joinParts_mem hp).elim (parts_safe a ha kind p) (parts_safe b hb kind p)
  unfold join
  generalize joinParts scope absorb op s a b = ps at all ⊢
  fun_induction nest op s ps with
  | case1 => exact safe_bot
  | case2 => exact all _ (.head _)
  | case3 _ _ _ ih =>
    have rest := ih (List.forall_mem_cons.mp all).2
    rcases kind with rfl|rfl
    · exact .conj (all _ (.head _)) rest
    · exact .disj (all _ (.head _)) rest

variable {isBool : KSort → Bool}

open Builtin

def BoolModel (M : Model) (σ : SortEnv) (isBool : KSort → Bool) : Prop :=
  ∀ t, isBool t = true → Nonempty (Representation booleans M (t.subst σ))

theorem boolModel (laws : Interprets booleans sig M) : BoolModel M σ sig.boolSort := by
  intro t ht
  have hook : domainName? sig t = some booleans.hook := eq_of_beq ht
  match t with
  | .app n [] =>
    change Nonempty (Representation booleans M (.app n []))
    apply laws
    · cases h : sig.sorts[n]? with
      | none => simp [domainName?,h] at hook
      | some d =>
        cases e : d.params with
        | nil => simp [Signature.sortOK,KSort.fold,KSort.foldList,h,e]
        | cons => simp [domainName?,h,e] at hook; contradiction
    · exact hook
  | .app _ (_::_) | .var _ => contradiction

theorem bool_complement (r : Representation booleans M s) (v : Bool) :
    M.token s (toString (!v)) = M.unary s .neg (M.token s (toString v)) := by
  have token (b : Bool) (z : M.Val) : M.token s (toString b) z ↔ r.encode b = z := by
    apply r.literal_iff (v := b) rfl
    intro a eq
    change toString b = toString (a : Bool) at eq
    cases b <;> cases a <;> first | rfl | contradiction
  funext z
  apply propext
  simp only [Model.unary,token,r.carrier]
  constructor
  · rintro rfl
    exact ⟨⟨_,rfl⟩,fun h => by have := r.injective _ _ h; cases v <;> contradiction⟩
  · rintro ⟨⟨w,rfl⟩,ne⟩
    cases v <;> cases w <;> first | rfl | exact False.elim (ne rfl)

theorem flip_denote (laws : BoolModel M σ isBool) {t : String}
    (hit : boolFlip? isBool s a = some t) :
    M.denote σ ρ (.dv s t) = M.denote σ ρ (.un .neg s a) := by
  simp only [boolFlip?,Bool.and_eq_true,beq_iff_eq] at hit
  split at hit
  next h =>
    obtain ⟨ok,rfl⟩ := h
    cases Option.some.inj hit
    exact bool_complement (Classical.choice (laws s ok)) true
  split at hit
  next h =>
    obtain ⟨ok,rfl⟩ := h
    cases Option.some.inj hit
    exact bool_complement (Classical.choice (laws s ok)) false
  contradiction

private theorem safe_neg (laws : BoolModel M σ isBool) (ha : Safe M σ ρ s a) : Safe M σ ρ s (neg isBool s a) := by
  unfold neg
  split
  next t hit =>
    refine .other rfl (.node trivial (by simp [children])) ?_
    rw [flip_denote laws hit]
    exact fun _ h => h.1
  split
  · exact safe_bot
  split
  · exact safe_top
  split
  · cases ha with
    | neg h => exact h
    | other => contradiction
  · exact .neg ha

private theorem neg_eq (laws : BoolModel M σ isBool) (ha : Safe M σ ρ s a) :
    M.denote σ ρ (neg isBool s a) = M.denote σ ρ (.un .neg s a) := by
  unfold neg
  split
  next t hit => exact flip_denote laws hit
  funext z
  apply propext
  simp only [beq_iff_eq]
  split
  · subst a; simp [Model.denote,Model.unary]
  split
  · subst a; simp [Model.denote,Model.unary]
  split
  · cases ha with
    | neg h =>
      have inside := h.inside z
      simp only [Model.denote,Model.unary]
      grind
    | other => contradiction
  · rfl

variable {fn : String → Bool}

theorem absorbs_disj (hit : absorbs .disj a b = true) (z : M.Val) :
    M.denote σ ρ a z → M.denote σ ρ b z := by
  unfold absorbs at hit
  split at hit
  · simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hit
    rcases hit with ⟨rfl,rfl|rfl⟩ <;> simp only [Model.denote,Model.binary] <;> grind
  · contradiction

theorem absorbs_conj (hit : absorbs .conj a b = true) (z : M.Val) :
    M.denote σ ρ b z → M.denote σ ρ a z := by
  unfold absorbs at hit
  split at hit
  · simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hit
    rcases hit with ⟨rfl,rfl|rfl⟩ <;> simp only [Model.denote,Model.binary] <;> grind
  · contradiction

private theorem binary_eq (laws : BoolModel M σ isBool) (op : Binary) (ha : Safe M σ ρ s a) (hb : Safe M σ ρ s b) :
    M.denote σ ρ (binary scope isBool fn absorb op s a b) = M.denote σ ρ (.bin op s a b) := by
  funext z
  apply propext
  have l := ha.inside z
  have r := hb.inside z
  have eq (hit : alpha (· == ·) a b = true) : M.denote σ ρ a z = M.denote σ ρ b z :=
    congrFun (alpha_denote ha.valid hit) z
  cases op <;> simp only [binary, finishChain, Bool.or_eq_true, beq_iff_eq] <;> repeat' split
  all_goals first
    | rfl
    | exact Iff.of_eq (congrFun (join_eq (scope := scope) ha hb (by simp)) z)
    | first | rw [join_eq (scope := scope) ha ha (by simp)] | rw [join_eq (scope := scope) hb hb (by simp)] | skip
      try rw [neg_eq laws ha]
      try rw [neg_eq laws hb]
      have top : M.denote σ ρ (.top s) z ↔ M.carrier (s.subst σ) z := Iff.rfl
      have bot : ¬M.denote σ ρ (.bot s) z := fun h => h
      simp only [Model.denote,Model.unary,Model.binary]
      grind

private theorem safe_binary (laws : BoolModel M σ isBool) (op : Binary) (ha : Safe M σ ρ s a) (hb : Safe M σ ρ s b)
    (inside : Included (M.denote σ ρ (binary scope isBool fn absorb op s a b)) (M.carrier (s.subst σ))) :
    Safe M σ ρ s (binary scope isBool fn absorb op s a b) := by
  revert inside
  cases op <;> simp only [binary,finishChain] <;> repeat' split
  all_goals intro inside
  all_goals first
    | exact ha
    | exact hb
    | exact safe_neg laws ha
    | exact safe_neg laws hb
    | exact .other rfl (.node trivial (by simp [children,ha.valid,hb.valid])) inside
    | exact join_safe (scope := scope) ha hb (by simp)
    | exact join_safe (scope := scope) ha ha (by simp)
    | exact join_safe (scope := scope) hb hb (by simp)

variable {mode : Mode}

private theorem binder_eq {x : Var} {b : Binder} (h : ρ.Sorted sig σ)
    (ih : ∀ η : Valuation M, η.Sorted sig σ → M.denote σ η (normalizeIn scope isBool fn mode a) = M.denote σ η a) :
    M.denote σ ρ (.bind b s x (normalizeIn scope isBool fn mode a)) = M.denote σ ρ (.bind b s x a) := by
  have fixed : ∀ z : Region M.Val, (ρ.putSet x (fun v => M.carrier (x.ty.subst σ) v ∧ z v)).Sorted sig σ := by
    intro z y ty
    refine ⟨(h y ty).1, ?_⟩
    by_cases eq : y = x
    · subst y
      simp only [Valuation.putSet,beq_self_eq_true,ite_true]
      exact fun _ hit => hit.1
    · simpa [Valuation.putSet,eq] using (h y ty).2
  rw [Model.denote,Model.denote]
  cases b with
  | mu | nu =>
    unfold Model.quantify
    dsimp only
    congr 1
    funext z
    rw [ih _ (fixed z)]
  | ex =>
    funext z
    apply propext
    apply exists_congr
    intro v
    exact and_congr_right fun hv => Iff.of_eq (congrFun (ih _ (h.put hv)) z)
  | all =>
    funext z
    apply propext
    refine and_congr_right fun _ => forall_congr' fun v => ?_
    exact forall_congr' fun hv => Iff.of_eq (congrFun (ih _ (h.put hv)) z)

private theorem arg_result {ps : List Pat} {ts : List KSort} (args : Arguments V ps ts) :
    ∀ p ∈ ps, ∃ t, Result V p t := by
  induction args with
  | nil => simp
  | cons head _ tail => exact List.forall_mem_cons.mpr ⟨⟨_,head⟩,tail⟩

private theorem args_eq {ps : List Pat} {ts : List KSort} (args : Arguments V ps ts)
    (ih : ∀ p ∈ ps, ∀ t, Result V p t → M.denote σ ρ (normalizeIn scope isBool fn mode p) = M.denote σ ρ p) :
    M.denoteArgs σ ρ (ps.map (normalizeIn scope isBool fn mode)) = M.denoteArgs σ ρ ps := by
  induction args with
  | nil => rfl
  | cons head _ tail =>
    rw [List.map_cons,Model.denoteArgs,Model.denoteArgs,ih _ (.head _) _ head,
      tail (fun q h => ih q (.tail _ h))]

private theorem plain_app (h : Head) (ps : List Pat) :
    normalizeIn scope isBool fn mode (.app h ps) = .app h (ps.map (normalizeIn scope isBool fn (mode.child none))) := by
  rw [normalizeIn]
  congr 1
  induction ps with
  | nil => rfl
  | cons _ _ ih => rw [normalizeArgs,List.map_cons,ih]

private theorem sound (laws : BoolModel M σ isBool)
    (carry : ∀ {e p t}, Under (fun _ => TypingRule V params) e p → Result V p t →
      ∀ η : Valuation M, η.Sorted sig σ → Included (M.denote σ η p) (M.carrier (t.subst σ)))
    {env p} (typed : Under (fun _ => TypingRule V params) env p) :
    ∀ t, Result V p t → ∀ η : Valuation M, η.Sorted sig σ →
      M.denote σ η (normalizeIn scope isBool fn mode p) = M.denote σ η p ∧ Safe M σ η t (normalizeIn scope isBool fn mode p) := by
  induction typed generalizing mode scope with
  | @node env p root kids ih =>
    intro t out η sorted
    have inside := carry (.node root kids) out η sorted
    have finish {q : Pat} (shape : atomic q = true) (valid : Valid q)
        (eq : M.denote σ η q = M.denote σ η p) :
        M.denote σ η q = M.denote σ η p ∧ Safe M σ η t q :=
      ⟨eq,.other shape valid (eq.symm ▸ inside)⟩
    cases p with
    | app h ps =>
      obtain ⟨_,_,_,args⟩ := root.2
      have same := args_eq (M := M) (σ := σ) (ρ := η) args
        (fun p hp u r => (ih p hp (scope := scope) (mode := mode.child none) u r η sorted).1)
      rw [plain_app]
      apply finish rfl
      · refine .node trivial ?_
        rw [children,List.forall_mem_map]
        intro p hp
        obtain ⟨t,r⟩ := arg_result args p hp
        exact (ih p hp (scope := scope) (mode := mode.child none) t r η sorted).2.valid
      rw [Model.denote,Model.denote,same]
    | un op u p =>
      have eq : u = t := Option.some.inj out
      subst u
      obtain ⟨same,ok⟩ := ih p (.head _) (scope := scope) (mode := mode.child none) t root.2 η sorted
      cases op with
      | neg =>
        rw [normalizeIn]
        exact ⟨by rw [neg_eq laws ok, Model.denote,Model.denote,same],safe_neg laws ok⟩
      | next =>
        apply finish rfl
        · exact .node trivial (List.forall_mem_singleton.mpr ok.valid)
        change M.denote σ η (.un .next t (normalizeIn scope isBool fn (mode.child none) p)) = _
        rw [Model.denote,Model.denote,same]
    | bin op u p q =>
      have eq : u = t := Option.some.inj out
      subst u
      let sub := mode.child (some (op,t))
      obtain ⟨left,l⟩ := ih p (.head _) (scope := scope) (mode := sub) t root.2.1 η sorted
      obtain ⟨right,r⟩ := ih q (.tail _ (.head _)) (scope := scope) (mode := sub) t root.2.2 η sorted
      have same : M.denote σ η (binary scope isBool fn (mode.absorb op t) op t
          (normalizeIn scope isBool fn sub p) (normalizeIn scope isBool fn sub q)) = M.denote σ η (.bin op t p q) := by
        rw [binary_eq (scope := scope) (fn := fn) (absorb := mode.absorb op t) laws op l r,Model.denote,Model.denote,left,right]
      exact ⟨same,safe_binary (scope := scope) (fn := fn) (absorb := mode.absorb op t) laws op l r (same.symm ▸ inside)⟩
    | bind op u x p =>
      apply finish rfl
      · exact .node root.2.1.1 (List.forall_mem_singleton.mpr
          (ih p (.head _) (scope := x :: scope) (mode := mode.child none) u root.2.2 η sorted).2.valid)
      exact binder_eq sorted (fun ν h => (ih p (.head _) (scope := x :: scope) (mode := mode.child none) u root.2.2 ν h).1)
    | test op u v p =>
      apply finish rfl
      · exact .node trivial (List.forall_mem_singleton.mpr
          (ih p (.head _) (scope := scope) (mode := mode.child none) u root.2 η sorted).2.valid)
      change M.denote σ η (.test op u v (normalizeIn scope isBool fn (mode.child none) p)) = _
      rw [Model.denote,Model.denote,(ih p (.head _) (scope := scope) (mode := mode.child none) u root.2 η sorted).1]
    | cmp op u v p q =>
      apply finish rfl
      · exact .node trivial (List.forall_mem_cons.mpr
          ⟨(ih p (.head _) (scope := scope) (mode := mode.compare op) u root.2.1 η sorted).2.valid,
           List.forall_mem_singleton.mpr
            (ih q (.tail _ (.head _)) (scope := scope) (mode := mode.compare op) u root.2.2 η sorted).2.valid⟩)
      change M.denote σ η (.cmp op u v (normalizeIn scope isBool fn (mode.compare op) p)
        (normalizeIn scope isBool fn (mode.compare op) q)) = _
      rw [Model.denote,Model.denote,(ih p (.head _) (scope := scope) (mode := mode.compare op) u root.2.1 η sorted).1,
        (ih q (.tail _ (.head _)) (scope := scope) (mode := mode.compare op) u root.2.2 η sorted).1]
    | _ => exact finish rfl (.node trivial (by simp [normalizeIn,children])) rfl

private theorem conjunction_iff (ps : List Pat) (z : M.Val) (ne : ∃ p, p ∈ ps)
    (safe : ∀ p ∈ ps, Safe M σ ρ s p) :
    M.denote σ ρ (conjunction s ps) z ↔ ∀ p ∈ ps, M.denote σ ρ p z := by
  have inside := fun p hp => (safe p hp).inside
  unfold conjunction
  split
  next bot =>
    exact ⟨False.elim,fun h => h _ (List.contains_iff_mem.mp bot)⟩
  dsimp only
  generalize e : List.mergeSort _ _ = xs
  have valid : ∀ p ∈ xs, Valid p := by
    intro p hp
    rw [← e,List.mem_mergeSort,List.mem_flatMap] at hp
    obtain ⟨q,hq,mem⟩ := hp
    exact (parts_safe q (safe q (List.mem_filter.mp hq).1) (.inl rfl) p mem).valid
  have reps : (∀ q ∈ unique xs, M.denote σ ρ q z) ↔
      ∀ p ∈ ps, p ≠ .top s → M.denote σ ρ p z := by
    rw [unique_forall (σ := σ) (ρ := ρ) valid (fun d => d z)]
    rw [← e]
    simp only [List.mem_mergeSort,List.mem_flatMap,List.mem_filter,bne_iff_ne]
    have part := fun p => parts_iff (σ := σ) (ρ := ρ) s p z (op := .conj) (.inl rfl)
    simp only [holdsAt,ite_true]at part
    grind
  split
  next empty =>
    rw [empty] at reps
    obtain ⟨p,hp⟩ := ne
    exact ⟨fun h q hq => by
      by_cases eq : q = .top s
      · subst q; exact h
      · exact reps.mp (by simp) q hq eq,fun h => inside p hp z (h p hp)⟩
  next q qs eq =>
    rw [eq] at reps
    rw [nest_iff s (q :: qs) z (.inl rfl) (by simp)]
    simp only [holdsAt,ite_true]
    constructor
    · intro all p hp
      by_cases top : p = .top s
      · subst p
        have hq : q ∈ unique xs := eq.symm ▸ List.Mem.head _
        have hv := unique_mem hq
        rw [← e,List.mem_mergeSort,List.mem_flatMap] at hv
        obtain ⟨u,hu,_⟩ := hv
        obtain ⟨hu,diff⟩ := List.mem_filter.mp hu
        exact inside u hu z (reps.mp all u hu (bne_iff_ne.mp diff))
      · exact reps.mp all p hp top
    · exact fun h => reps.mpr fun p hp _ => h p hp

private theorem parts_nodes (p : Pat) (nodes : Everywhere (TypingRule V params) p)
    (out : Result V p s) : ∀ q ∈ parts .conj s p, Everywhere (TypingRule V params) q ∧ Result V q s := by
  fun_induction parts .conj s p with
  | case1 _ _ _ _ same ih jh =>
    simp only [Bool.and_eq_true,beq_iff_eq] at same
    obtain ⟨rfl,rfl⟩ := same
    obtain ⟨root,kids⟩ := nodes
    exact List.forall_mem_append.mpr ⟨ih (kids _ (.head _)) root.2.1,
      jh (kids _ (.tail _ (.head _))) root.2.2⟩
  | _ => exact List.forall_mem_singleton.mpr ⟨nodes,out⟩

end Plain

theorem plainWith_denote {isBool : KSort → Bool} {fn : String → Bool} {sig : Signature} {M : Model} {σ : SortEnv} {η : Valuation M}
    (laws : Plain.BoolModel M σ isBool)
    (carry : ∀ {e p t}, Under (fun _ => TypingRule V params) e p → Result V p t →
      ∀ ν : Valuation M, ν.Sorted sig σ → Included (M.denote σ ν p) (M.carrier (t.subst σ)))
    (nodes : Everywhere (TypingRule V params) left) (out : Result V left s)
    (sorted : η.Sorted sig σ) : M.denote σ η (plainWith isBool fn left) = M.denote σ η left := by
  unfold plainWith
  split
  next t a b =>
    have eq : t = s := Option.some.inj out
    subst t
    let p := Pat.bin .conj s a b
    have sound (q : Pat) (mem : q ∈ Plain.parts .conj s p) :=
      Plain.sound (scope := []) (mode := .condition) (fn := fn) laws carry (Plain.parts_nodes p nodes out q mem).1 s
        (Plain.parts_nodes p nodes out q mem).2 η sorted
    funext z
    apply propext
    rw [Plain.conjunction_iff, List.forall_mem_map]
    · have parts := Plain.parts_iff (σ := σ) (ρ := η) s p z (op := .conj) (.inl rfl)
      exact Iff.trans (forall_congr' fun q => forall_congr' fun h =>
        Iff.of_eq (congrFun (sound q h).1 z)) parts
    · obtain ⟨q,h⟩ := Plain.parts_hit .conj s p
      exact ⟨_,List.mem_map_of_mem h⟩
    · intro q h
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact (sound r hr).2
  · exact (Plain.sound (scope := []) (mode := .condition) laws carry nodes s out η sorted).1

theorem plain_denote {sig : Signature} {M : Model} {σ : SortEnv} {η : Valuation M}
    (carry : ∀ {e p t}, Under (fun _ => TypingRule V params) e p → Result V p t →
      ∀ ν : Valuation M, ν.Sorted sig σ → Included (M.denote σ ν p) (M.carrier (t.subst σ)))
    (nodes : Everywhere (TypingRule V params) left) (out : Result V left s)
    (sorted : η.Sorted sig σ) : M.denote σ η (plain left) = M.denote σ η left :=
  (Plain.sound (scope := []) (mode := .operand) (fn := fun _ => false) (isBool := fun _ => false)
    (fun _ h => by contradiction) carry nodes s out η sorted).1

namespace Plain

private structure AtSort (V : P1.Spec.Context) (params : List String) (env : List Var)
    (s : KSort) (p : Pat) : Prop where
  bound : Under (BindingRule params) env p
  nodes : Under (fun _ => TypingRule V params) env p
  out : Result V p s

variable {mode : Mode} {absorb : Bool} {isBool : KSort → Bool} {env : List Var} {p q : Pat} {op : Binary} {fn : String → Bool} {scope : List Var}

private theorem AtSort.children (h : AtSort V params env s (.bin op s p q)) :
    AtSort V params env s p ∧ AtSort V params env s q := by
  obtain ⟨⟨_,bs⟩,⟨root,ts⟩,_⟩ := h
  exact ⟨⟨bs p (.head _),ts p (.head _),root.2.1⟩,
    ⟨bs q (.tail _ (.head _)),ts q (.tail _ (.head _)),root.2.2⟩⟩

private theorem AtSort.bin (a : AtSort V params env s p) (b : AtSort V params env s q)
    (ps : Parameters params s) (ws : WellSorted V params s) :
    AtSort V params env s (.bin op s p q) := by
  refine ⟨.node ⟨?_,trivial⟩ ?_,.node ⟨?_,a.out,b.out⟩ ?_,rfl⟩
  · exact List.forall_mem_singleton.mpr ps
  · exact List.forall_mem_cons.mpr ⟨a.bound,List.forall_mem_singleton.mpr b.bound⟩
  · exact List.forall_mem_singleton.mpr ws
  · exact List.forall_mem_cons.mpr ⟨a.nodes,List.forall_mem_singleton.mpr b.nodes⟩

private theorem parts_typed (op : Binary) (p : Pat) (a : AtSort V params env s p) :
    ∀ q ∈ parts op s p, AtSort V params env s q := by
  fun_induction parts op s p with
  | case1 _ _ _ _ same ih jh =>
    simp only [Bool.and_eq_true,beq_iff_eq] at same
    obtain ⟨rfl,rfl⟩ := same
    exact List.forall_mem_append.mpr ⟨ih a.children.1,jh a.children.2⟩
  | _ => exact List.forall_mem_singleton.mpr a

private theorem nest_typed (ps : Parameters params s) (ws : WellSorted V params s)
    {x : Pat} {rest : List Pat} (good : ∀ z ∈ x :: rest, AtSort V params env s z) :
    AtSort V params env s (nest op s (x :: rest)) := by
  induction rest generalizing x with
  | nil => exact good x (.head _)
  | cons y ys ih =>
    exact (good x (.head _)).bin (ih (List.forall_mem_cons.mp good).2) ps ws

private theorem join_typed (op : Binary) (a : AtSort V params env s p) (b : AtSort V params env s q)
    (ps : Parameters params s) (ws : WellSorted V params s) :
    AtSort V params env s (join scope absorb op s p q) := by
  have all : ∀ x ∈ joinParts scope absorb op s p q, AtSort V params env s x := fun x hx =>
    (joinParts_mem hx).elim (parts_typed op p a x) (parts_typed op q b x)
  have ne := join_ne (scope := scope) absorb op s p q
  unfold join
  generalize joinParts scope absorb op s p q = xs at ne all ⊢
  cases xs with
  | nil => contradiction
  | cons => exact nest_typed ps ws all

private theorem neg_typed (a : AtSort V params env s p)
    (ps : Parameters params s) (ws : WellSorted V params s) :
    AtSort V params env s (neg isBool s p) := by
  unfold neg
  split
  · exact ⟨.node ⟨List.forall_mem_singleton.mpr ps,trivial⟩ (by simp [children]),
      .node ⟨List.forall_mem_singleton.mpr ws,trivial⟩ (by simp [children]),rfl⟩
  split
  · exact ⟨.node ⟨List.forall_mem_singleton.mpr ps,trivial⟩ (by simp [children]),
      .node ⟨List.forall_mem_singleton.mpr ws,trivial⟩ (by simp [children]),rfl⟩
  split
  · exact ⟨.node ⟨List.forall_mem_singleton.mpr ps,trivial⟩ (by simp [children]),
      .node ⟨List.forall_mem_singleton.mpr ws,trivial⟩ (by simp [children]),rfl⟩
  split
  next t x _ _ _ =>
    have eq : t = s := Option.some.inj a.out
    subst t
    obtain ⟨⟨_,bs⟩,⟨root,ts⟩,_⟩ := a
    exact ⟨bs x (.head _),ts x (.head _),root.2⟩
  · exact ⟨.node ⟨List.forall_mem_singleton.mpr ps,trivial⟩ (List.forall_mem_singleton.mpr a.bound),
      .node ⟨List.forall_mem_singleton.mpr ws,a.out⟩ (List.forall_mem_singleton.mpr a.nodes),rfl⟩

private theorem binary_typed (op : Binary) (a : AtSort V params env s p) (b : AtSort V params env s q)
    (ps : Parameters params s) (ws : WellSorted V params s) :
    AtSort V params env s (binary scope isBool fn absorb op s p q) := by
  have top : AtSort V params env s (.top s) :=
    ⟨.node ⟨List.forall_mem_singleton.mpr ps,trivial⟩ (by simp [children]),
      .node ⟨List.forall_mem_singleton.mpr ws,trivial⟩ (by simp [children]),rfl⟩
  have bot : AtSort V params env s (.bot s) :=
    ⟨.node ⟨List.forall_mem_singleton.mpr ps,trivial⟩ (by simp [children]),
      .node ⟨List.forall_mem_singleton.mpr ws,trivial⟩ (by simp [children]),rfl⟩
  cases op <;> simp only [binary,finishChain] <;> repeat' split
  all_goals first
    | exact a | exact b | exact top | exact bot | exact a.bin b ps ws
    | exact neg_typed a ps ws | exact neg_typed b ps ws
    | exact join_typed _ a b ps ws | exact join_typed _ a a ps ws | exact join_typed _ b b ps ws

private theorem normalize_typed (nodes : Under (fun _ => TypingRule V params) env p) :
    Under (BindingRule params) env p → ∀ s, Result V p s → AtSort V params env s (normalizeIn scope isBool fn mode p) := by
  induction nodes generalizing mode scope with
  | @node e p root kids ih =>
    rintro ⟨bound,bs⟩ t out
    cases p with
    | app h args =>
      obtain ⟨ts,u,profile,inputs⟩ := root.2
      have mapped (xs : List Pat) (us : List KSort) (typed : Arguments V xs us)
          (sub : ∀ x ∈ xs, x ∈ args) :
          Arguments V (xs.map (normalizeIn scope isBool fn (mode.child none))) us ∧
          ∀ x ∈ xs, ∃ s, AtSort V params e s (normalizeIn scope isBool fn (mode.child none) x) := by
        induction typed with
        | nil => exact ⟨.nil,by simp⟩
        | @cons x xs s ss r _ rest =>
          have first := ih x (sub x (.head _)) (scope := scope) (mode := mode.child none) (bs x (sub x (.head _))) s r
          have tail := rest (fun y m => sub y (.tail _ m))
          exact ⟨.cons first.out tail.1,List.forall_mem_cons.mpr ⟨⟨s,first⟩,tail.2⟩⟩
      obtain ⟨argsOK,all⟩ := mapped _ _ inputs (fun _ => id)
      rw [plain_app]
      refine ⟨.node bound ?_,.node ⟨root.1,_,_,profile,argsOK⟩ ?_,out⟩
      all_goals
        intro y mem
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
        obtain ⟨_,a⟩ := all x hx
        first | exact a.bound | exact a.nodes
    | bin op u x y =>
      have eq : u = t := Option.some.inj out
      subst u
      let sub := mode.child (some (op,t))
      exact binary_typed (absorb := mode.absorb op t) op
        (ih x (.head _) (scope := scope) (mode := sub) (bs x (.head _)) t root.2.1)
        (ih y (.tail _ (.head _)) (scope := scope) (mode := sub) (bs y (.tail _ (.head _))) t root.2.2)
        (bound.1 t (.head _)) (root.1 t (.head _))
    | un op u x =>
      have eq : u = t := Option.some.inj out
      subst u
      have a := ih x (.head _) (scope := scope) (mode := mode.child none) (bs x (.head _)) t root.2
      cases op with
      | neg => exact neg_typed a (bound.1 t (.head _)) (root.1 t (.head _))
      | next => exact ⟨.node bound (List.forall_mem_singleton.mpr a.bound),
          .node ⟨root.1,a.out⟩ (List.forall_mem_singleton.mpr a.nodes),out⟩
    | bind op u v x =>
      have a := ih x (.head _) (scope := v :: scope) (mode := mode.child none) (bs x (.head _)) u root.2.2
      exact ⟨.node bound (List.forall_mem_singleton.mpr a.bound),
        .node ⟨root.1,root.2.1,a.out⟩ (List.forall_mem_singleton.mpr a.nodes),out⟩
    | test op u v x =>
      have a := ih x (.head _) (scope := scope) (mode := mode.child none) (bs x (.head _)) u root.2
      exact ⟨.node bound (List.forall_mem_singleton.mpr a.bound),
        .node ⟨root.1,a.out⟩ (List.forall_mem_singleton.mpr a.nodes),out⟩
    | cmp op u v x y =>
      have a := ih x (.head _) (scope := scope) (mode := mode.compare op) (bs x (.head _)) u root.2.1
      have b := ih y (.tail _ (.head _)) (scope := scope) (mode := mode.compare op) (bs y (.tail _ (.head _))) u root.2.2
      exact ⟨.node bound (List.forall_mem_cons.mpr ⟨a.bound,List.forall_mem_singleton.mpr b.bound⟩),
        .node ⟨root.1,a.out,b.out⟩ (List.forall_mem_cons.mpr ⟨a.nodes,List.forall_mem_singleton.mpr b.nodes⟩),out⟩
    | _ => exact ⟨.node bound bs,.node root kids,out⟩

private theorem plainWith_typed (h : AtSort V params env s p) :
    AtSort V params env s (plainWith isBool fn p) := by
  unfold plainWith
  split
  next t a b =>
    have eq : t = s := Option.some.inj h.out
    subst t
    have ps : Parameters params s := by obtain ⟨r,_⟩ := h.bound; exact r.1 _ (.head _)
    have ws : WellSorted V params s := by obtain ⟨r,_⟩ := h.nodes; exact r.1 _ (.head _)
    unfold conjunction
    split
    · exact ⟨.node ⟨List.forall_mem_singleton.mpr ps,trivial⟩ (by simp [children]),
        .node ⟨List.forall_mem_singleton.mpr ws,trivial⟩ (by simp [children]),rfl⟩
    dsimp only
    generalize e : List.mergeSort _ _ = xs
    have all : ∀ x ∈ xs, AtSort V params env s x := by
      intro x hx
      rw [← e,List.mem_mergeSort,List.mem_flatMap] at hx
      obtain ⟨q,hq,hx⟩ := hx
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
      have typed := parts_typed .conj _ h r hr
      exact parts_typed .conj _ (normalize_typed (scope := []) (mode := .condition) typed.nodes typed.bound s typed.out) x hx
    split
    · exact ⟨.node ⟨List.forall_mem_singleton.mpr ps,trivial⟩ (by simp [children]),
        .node ⟨List.forall_mem_singleton.mpr ws,trivial⟩ (by simp [children]),rfl⟩
    next x rest eq =>
      apply nest_typed ps ws
      rw [← eq]
      exact fun x hx => all x (unique_mem hx)
  · exact normalize_typed h.nodes h.bound s h.out

end Plain

namespace Plain
open PatternOrder

private def Matches (same : Var → Var → Bool) (e f : List Var) :=
  ∀ x y, same x y = true ↔ indexVar e x = indexVar f y

private theorem indexVar_eq (e f : List Var) (x y : Var) :
    indexVar e x = indexVar f y ↔
      e.idxOf? x = f.idxOf? y ∧ (e.idxOf? x = none → x.name = y.name) ∧
      x.ty = y.ty ∧ x.isSet = y.isSet := by
  unfold indexVar
  cases e.idxOf? x <;> cases f.idxOf? y <;> simp only [Var.mk.injEq,String.ofList_inj,List.cons.injEq,List.replicate_inj,String.toList_inj] <;> simp

private theorem matches_self (e : List Var) : Matches (· == ·) e e := by
  intro x y
  rw [beq_iff_eq]
  refine ⟨fun h => by rw [h],fun h => ?_⟩
  rw [indexVar_eq] at h
  cases hx : e.idxOf? x with
  | none => have := h.2.1 hx; cases x; cases y; grind
  | some i =>
    obtain ⟨_,ex,_⟩ := List.idxOf?_eq_some_iff.mp hx
    obtain ⟨_,ey,_⟩ := List.idxOf?_eq_some_iff.mp (h.1.symm.trans hx)
    exact ex.symm.trans ey

private theorem Matches.extend {e f : List Var} {same : Var → Var → Bool}
    (ok : Matches same e f) {x y : Var} (ty : x.ty = y.ty) (kind : x.isSet = y.isSet) :
    Matches (Plain.extend same x y) (x :: e) (y :: f) := by
  intro u v
  by_cases a : x = u <;> by_cases b : y = v
  · subst u v
    simp [Plain.extend,indexVar_eq,List.idxOf?_cons,ty,kind]
  all_goals
    have m := ok u v
    simp only [Plain.extend,beq_iff_eq,indexVar_eq,List.idxOf?_cons] at m ⊢
    cases he : e.idxOf? u <;> cases hf : f.idxOf? v <;> simp_all [Ne.symm]

private theorem alpha_indexed {same : Var → Var → Bool} {e f : List Var}
    (ok : Matches same e f) (p q : Pat) :
    alpha same p q = true ↔ indexed e p = indexed f q := by
  induction p using Pat.rec (motive_2 := fun ps => ∀ {same e f}, Matches same e f →
      ∀ qs, alphaArgs same ps qs = true ↔ indexedArgs e ps = indexedArgs f qs)
      generalizing same e f q with
  | nil => rename_i qs; cases qs <;> simp [alphaArgs,indexedArgs]
  | cons p ps ih rest =>
    rename_i m qs
    cases qs <;> simp [alphaArgs,indexedArgs,ih m,rest m]
  | bind b s x p ih =>
    cases q <;> simp [alpha,indexed,and_assoc]
    rename_i c t y q
    by_cases ty : x.ty = y.ty <;> by_cases kind : x.isSet = y.isSet
    · simp [ih (ok.extend ty kind),ty,kind]
    all_goals simp [ty,kind]
  | app _ _ ih | un _ _ _ ih | test _ _ _ _ ih =>
    cases q <;> simp [alpha,indexed,ih ok,and_assoc]
  | bin _ _ _ _ ih jh | cmp _ _ _ _ _ ih jh =>
    cases q <;> simp [alpha,indexed,ih ok,jh ok,and_assoc]
  | var => cases q <;> simp [alpha,indexed,ok _ _]
  | _ => cases q <;> simp [alpha,indexed]

theorem alphaKey_eq_iff_alpha (p q : Pat) :
    alpha (· == ·) p q = true ↔ alphaKey [] p = alphaKey [] q := by
  rw [alpha_indexed (matches_self [])]
  exact ⟨congrArg key, key_injective⟩

section
attribute [local instance] lexOrd

theorem unique_sorted_alpha_distinct (e : List Var) (ps : List Pat) :
    (unique (ps.mergeSort (leIn e))).Pairwise (fun p q => alpha (· == ·) p q = false) := by
  have sorted := List.pairwise_map.mp (sorted_indexed e ps)
  generalize ps.mergeSort (leIn e) = xs at sorted ⊢
  cases xs with
  | nil => exact .nil
  | cons a xs =>
    rw [unique]
    induction xs generalizing a with
    | nil => exact .cons (by simp) .nil
    | cons b bs ih =>
      obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
      rw [uniqueFrom]
      split
      · exact ih a (List.pairwise_cons.mpr
          ⟨fun p hp => first p (.tail _ hp),(List.pairwise_cons.mp tail).2⟩)
      next diff =>
        refine .cons ?_ (ih b tail)
        intro p hp
        have mem := unique_mem (ps := b :: bs) hp
        apply Bool.eq_false_iff.mpr
        intro same
        have eq := (alpha_indexed (matches_self e) a p).mp same
        apply diff
        apply (alpha_indexed (matches_self e) a b).mpr
        rcases List.mem_cons.mp mem with rfl|mem
        · exact eq
        have rev := (List.pairwise_cons.mp tail).1 p mem
        rw [← eq] at rev
        exact key_injective (Std.LawfulEqOrd.eq_of_compare
          (Std.OrientedCmp.isLE_antisymm (first b (.head _)) rev))
end

private theorem alpha_beq (e : List Var) (p q : Pat) :
    alpha (· == ·) p q = (indexed e p == indexed e q) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,alpha_indexed (matches_self e)]

private theorem indexed_parts (e : List Var) (op : Binary) (s : KSort) (p : Pat) :
    (parts op s p).map (indexed e) = parts op s (indexed e p) := by
  fun_induction parts op s p with
  | case1 _ _ _ _ h ih jh => simp only [indexed,parts,h,ite_true,List.map_append,ih,jh]
  | case2 _ _ _ _ h => simp [parts,indexed,h]
  | case3 p h => cases p <;> first | rfl | exact False.elim (h _ _ _ _ rfl)

private theorem indexed_nest (e : List Var) (op : Binary) (s : KSort) (ps : List Pat) :
    indexed e (nest op s ps) = nest op s (ps.map (indexed e)) := by
  fun_induction nest op s ps <;> simp_all [nest,indexed]

set_option maxHeartbeats 1000000 in
private theorem indexed_subsumes (e : List Var) (s : KSort) (n : Nat) (a b : Pat) :
    subsumes s n a b = subsumesBy (· == ·) s n (indexed e a) (indexed e b) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    unfold subsumes at *
    unfold subsumesBy
    rw [alpha_beq e]
    have bin (op i : Binary) (t : KSort) (p q : Pat) :
        parts op s (.bin i t (indexed e p) (indexed e q)) =
          (parts op s (.bin i t p q)).map (indexed e) := (indexed_parts e op s (.bin i t p q)).symm
    cases a
    case' bin op _ _ _ => cases op
    case' un op _ _ => cases op
    all_goals
      cases b
      case' bin op _ _ _ => cases op
      case' un op _ _ => cases op
    all_goals first | rfl | simp only [indexed,ih,bin,List.any_map,Function.comp_def] <;> rfl

section
variable {e f : List Var} {a b c d : Pat} {ps qs : List Pat}

private theorem uniqueFrom_compat (ha : indexed e a = indexed f b)
    (h : ps.map (indexed e) = qs.map (indexed f)) :
    (uniqueFrom a ps).map (indexed e) = (uniqueFrom b qs).map (indexed f) := by
  induction ps generalizing a b qs with
  | nil => cases qs <;> simp_all [uniqueFrom]
  | cons x xs ih =>
    cases qs with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hx,ht⟩ := List.cons.inj h
      rw [uniqueFrom,uniqueFrom,alpha_beq e,alpha_beq f b,ha,hx]
      split
      · exact ih ha ht
      · rw [List.map_cons,List.map_cons,ha,ih hx ht]

private theorem unique_compat (h : ps.map (indexed e) = qs.map (indexed f)) :
    (unique ps).map (indexed e) = (unique qs).map (indexed f) := by
  cases ps <;> cases qs <;> try contradiction
  · rfl
  exact uniqueFrom_compat (List.cons.inj h).1 (List.cons.inj h).2

private theorem indexed_fold (e : List Var) (op : Binary) (s : KSort) (ps : List Pat) (a : Pat) :
    indexed e (ps.foldl (.bin op s) a) = (ps.map (indexed e)).foldl (.bin op s) (indexed e a) := by
  induction ps generalizing a <;> simp_all [indexed]

private theorem redundant_compat (op : Binary) (s : KSort) (ha : indexed e a = indexed f b)
    (h : ps.map (indexed e) = qs.map (indexed f)) :
    redundant op s a ps = redundant op s b qs := by
  cases ps <;> cases qs <;> try contradiction
  · rfl
  obtain ⟨hx,ht⟩ := List.cons.inj h
  cases op <;> first | rfl | rw [redundant,redundant,indexed_subsumes e,indexed_subsumes f,
    indexed_fold,indexed_fold,ha,hx,ht]

private theorem prune_compat (op : Binary) (s : KSort) {xs ys : List Pat}
    (acc : xs.map (indexed e) = ys.map (indexed f)) (h : ps.map (indexed e) = qs.map (indexed f)) :
    (prune op s xs ps).map (indexed e) = (prune op s ys qs).map (indexed f) := by
  induction ps generalizing xs ys qs with
  | nil => cases qs <;> simp_all [prune]
  | cons x rest ih =>
    cases qs with
    | nil => contradiction
    | cons y tail =>
      obtain ⟨hx,ht⟩ := List.cons.inj h
      rw [prune,prune,redundant_compat op s hx (qs := ys.reverse ++ tail)
        (by rw [List.map_append,List.map_append,List.map_reverse,List.map_reverse,acc,ht])]
      split
      · exact ih acc ht
      · exact ih (by rw [List.map_cons,List.map_cons,hx,acc]) ht

private theorem join_compat (absorb : Bool) (op : Binary) (s : KSort)
    (ha : indexed e a = indexed f b) (hc : indexed e c = indexed f d) :
    indexed e (join e absorb op s a c) = indexed f (join f absorb op s b d) := by
  rw [join,join,indexed_nest,indexed_nest]
  congr 1
  unfold joinParts
  dsimp only
  split
  · refine prune_compat _ _ rfl ?_
    apply unique_compat
    apply sort_indexed
    simp only [List.map_append,indexed_parts,ha,hc]
  · apply unique_compat
    apply sort_indexed
    simp only [List.map_append,indexed_parts,ha,hc]

private theorem indexed_top (e : List Var) (s : KSort) (a : Pat) :
    (a == .top s) = (indexed e a == .top s) := by
  rw [Bool.eq_iff_iff]
  cases a <;> simp [indexed]

private theorem indexed_bot (e : List Var) (s : KSort) (a : Pat) :
    (a == .bot s) = (indexed e a == .bot s) := by
  rw [Bool.eq_iff_iff]
  cases a <;> simp [indexed]

private theorem indexed_flip (isBool : KSort → Bool) (e : List Var) (s : KSort) (a : Pat) :
    boolFlip? isBool s (indexed e a) = boolFlip? isBool s a := by
  cases a <;> simp [boolFlip?,indexed]

private theorem indexed_neg (isBool : KSort → Bool) (e : List Var) (s : KSort) (a : Pat) :
    indexed e (neg isBool s a) = neg isBool s (indexed e a) := by
  unfold neg
  rw [indexed_flip,indexed_top e s a,indexed_bot e s a]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  cases a <;> try rfl
  rename_i op _ _ _ _ _
  cases op <;> rfl

private theorem indexed_fnApp (fn : String → Bool) (e : List Var) (a : Pat) :
    fnApp fn (indexed e a) = fnApp fn a := by cases a <;> rfl

private theorem indexed_impKeyed (fn : String → Bool) (e : List Var) (a : Pat) :
    impKeyed fn (indexed e a) = impKeyed fn a := by
  cases a <;> try rfl
  case bin i _ _ _ => cases i <;> rfl
  case cmp i _ _ _ _ => cases i <;> simp [indexed,impKeyed,indexed_fnApp]

private theorem binary_compat (isBool : KSort → Bool) (fn : String → Bool)
    (absorb : Bool) (op : Binary) (s : KSort)
    (ha : indexed e a = indexed f b) (hc : indexed e c = indexed f d) :
    indexed e (binary e isBool fn absorb op s a c) =
      indexed f (binary f isBool fn absorb op s b d) := by
  have top (x y : Pat) (h : indexed e x = indexed f y) : (x == .top s) = (y == .top s) := by
    rw [indexed_top e s x,indexed_top f s y,h]
  have bot (x y : Pat) (h : indexed e x = indexed f y) : (x == .bot s) = (y == .bot s) := by
    rw [indexed_bot e s x,indexed_bot f s y,h]
  have keyed : impKeyed fn c = impKeyed fn d := by
    rw [← indexed_impKeyed fn e c,← indexed_impKeyed fn f d,hc]
  cases op <;> simp only [binary,finishChain,top a b ha,top c d hc,bot a b ha,bot c d hc,keyed,
    alpha_beq e a,alpha_beq f b,ha,hc] <;> repeat' split
  all_goals first
    | exact join_compat _ _ _ ha hc
    | exact join_compat _ _ _ ha ha
    | exact join_compat _ _ _ hc hc
    | simp only [indexed_neg,indexed,ha,hc]

end

theorem normalizeIn_alpha_compat (isBool : KSort → Bool) (fn : String → Bool)
    (mode : Mode) {e f : List Var} {p q : Pat} (h : indexed e p = indexed f q) :
    indexed e (normalizeIn e isBool fn mode p) = indexed f (normalizeIn f isBool fn mode q) := by
  induction p using Pat.rec (motive_2 := fun ps => ∀ (mode : Mode) {e f : List Var} {qs : List Pat},
      indexedArgs e ps = indexedArgs f qs →
      indexedArgs e (normalizeArgs e isBool fn mode ps) =
        indexedArgs f (normalizeArgs f isBool fn mode qs))
      generalizing mode e f q with
  | nil => rename_i qs h; cases qs <;> first | rfl | contradiction
  | cons _ _ ih rest =>
    rename_i qs h
    cases qs with
    | nil => contradiction
    | cons =>
      obtain ⟨hx,ht⟩ := List.cons.inj h
      rw [normalizeArgs,normalizeArgs,indexedArgs,indexedArgs,ih _ hx,rest _ ht]
  | app _ _ ih =>
    cases q <;> simp [indexed] at h
    obtain ⟨rfl,h⟩ := h
    rw [normalizeIn,normalizeIn,indexed,indexed,ih _ h]
  | un op _ _ ih =>
    cases q <;> simp [indexed] at h
    obtain ⟨rfl,rfl,h⟩ := h
    cases op <;> simp only [normalizeIn,indexed,indexed_neg,ih _ h]
  | bin _ _ _ _ ih jh =>
    cases q <;> simp [indexed] at h
    obtain ⟨rfl,rfl,h,k⟩ := h
    exact binary_compat _ _ _ _ _ (ih _ h) (jh _ k)
  | bind _ _ _ _ ih =>
    cases q <;> simp only [indexed,Pat.bind.injEq] at h <;> try contradiction
    obtain ⟨rfl,rfl,eq,h⟩ := h
    rw [normalizeIn,normalizeIn,indexed,indexed,eq,ih _ h]
  | test _ _ _ _ ih =>
    cases q <;> simp [indexed] at h
    obtain ⟨rfl,rfl,rfl,h⟩ := h
    rw [normalizeIn,normalizeIn,indexed,indexed,ih _ h]
  | cmp _ _ _ _ _ ih jh =>
    cases q <;> simp [indexed] at h
    obtain ⟨rfl,rfl,rfl,h,k⟩ := h
    simp only [normalizeIn,indexed,ih _ h,jh _ k]
  | _ => cases q <;> first | exact h | contradiction

theorem normalize_alpha_compat (isBool : KSort → Bool) (fn : String → Bool)
    (mode : Mode) {p q : Pat} (h : alpha (· == ·) p q = true) :
    alpha (· == ·) (normalize isBool fn mode p) (normalize isBool fn mode q) = true := by
  rw [alpha_indexed (matches_self [])] at h ⊢
  exact normalizeIn_alpha_compat _ _ _ h

private theorem conjunction_compat (s : KSort) {ps qs : List Pat}
    (h : ps.map (indexed []) = qs.map (indexed [])) :
    indexed [] (conjunction s ps) = indexed [] (conjunction s qs) := by
  have prep : ps.contains (.bot s) = qs.contains (.bot s) ∧
      ((ps.filter (· != .top s)).flatMap (parts .conj s)).map (indexed []) =
      ((qs.filter (· != .top s)).flatMap (parts .conj s)).map (indexed []) := by
    induction ps generalizing qs with
    | nil => cases qs <;> first | exact ⟨rfl,rfl⟩ | contradiction
    | cons x xs ih =>
      cases qs with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨hx,ht⟩ := List.cons.inj h
        obtain ⟨hb,hp⟩ := ih ht
        constructor
        · simp only [List.contains_cons,hb,BEq.comm (a := Pat.bot s)]
          rw [indexed_bot [] s x,indexed_bot [] s y,hx]
        · have top : (x != .top s) = (y != .top s) := by
            simp only [bne_eq]
            rw [indexed_top [] s x,indexed_top [] s y,hx]
          rw [List.filter_cons,List.filter_cons,top]
          split <;> simp only [List.flatMap_cons,List.map_append,indexed_parts,hx,hp]
  unfold conjunction
  rw [prep.1]
  split
  · rfl
  have same := unique_compat (sort_indexed prep.2)
  dsimp only [le]
  generalize unique _ = xs at same ⊢
  generalize unique _ = ys at same ⊢
  cases xs <;> cases ys <;> try contradiction
  · rfl
  dsimp only
  rw [indexed_nest,indexed_nest,same]

end Plain

open PatternOrder in
theorem plainWith_alpha_compat (isBool : KSort → Bool) (fn : String → Bool)
    {p q : Pat} (h : Plain.alpha (· == ·) p q = true) :
    Plain.alpha (· == ·) (plainWith isBool fn p) (plainWith isBool fn q) = true := by
  rw [Plain.alpha_indexed (Plain.matches_self [])] at h ⊢
  have chain (s : KSort) :
      indexed [] (Plain.conjunction s ((Plain.parts .conj s p).map (Plain.normalize isBool fn .condition))) =
      indexed [] (Plain.conjunction s ((Plain.parts .conj s q).map (Plain.normalize isBool fn .condition))) := by
    apply Plain.conjunction_compat
    have same : (Plain.parts .conj s p).map (indexed []) = (Plain.parts .conj s q).map (indexed []) := by
      rw [Plain.indexed_parts,Plain.indexed_parts,h]
    generalize Plain.parts .conj s p = xs, Plain.parts .conj s q = ys at same ⊢
    induction xs generalizing ys with
    | nil => cases ys <;> first | rfl | contradiction
    | cons x xs ih =>
      cases ys with
      | nil => contradiction
      | cons =>
        obtain ⟨hx,ht⟩ := List.cons.inj same
        rw [List.map_cons,List.map_cons,List.map_cons,List.map_cons,ih _ ht]
        exact congrArg (· :: _) (Plain.normalizeIn_alpha_compat _ _ _ hx)
  have normal := Plain.normalizeIn_alpha_compat isBool fn .condition h
  cases p <;> cases q <;> try contradiction
  all_goals try exact normal
  simp only [indexed,Pat.bin.injEq] at h
  obtain ⟨rfl,rfl,_⟩ := h
  rename_i op t _ _ _ _ _
  cases op <;> first | exact normal | exact chain t

theorem plain_alpha_compat {p q : Pat} (h : Plain.alpha (· == ·) p q = true) :
    Plain.alpha (· == ·) (plain p) (plain q) = true :=
  Plain.normalize_alpha_compat _ _ _ h

theorem Signature.condition_alpha_compat (sig : Signature) {p q : Pat}
    (h : Plain.alpha (· == ·) p q = true) :
    Plain.alpha (· == ·) (sig.condition p) (sig.condition q) = true :=
  plainWith_alpha_compat _ _ h

open PatternOrder

private theorem indexed_predicate (e : List Var) (p : Pat) :
    predicateCondition (indexed e p) = predicateCondition p := by
  induction p using Pat.rec (motive_2 := fun _ => True) generalizing e with
  | un op _ _ ih | bind op _ _ _ ih => cases op <;> simp [indexed,predicateCondition,ih]
  | bin op _ _ _ ih jh => cases op <;> simp [indexed,predicateCondition,ih,jh]
  | _ => first | rfl | trivial

private theorem indexed_true (e : List Var) (s : KSort) (p : Pat) :
    (indexed e p == .dv s "true") = (p == .dv s "true") := by
  rw [Bool.eq_iff_iff]
  cases p <;> simp [indexed]

private theorem indexed_atBool (sig : Signature) (e : List Var) (p : Pat) :
    sig.atBool (indexed e p) = sig.atBool p := by
  cases p <;> try rfl
  case cmp op _ _ _ _ =>
    cases op <;> simp [indexed,Signature.atBool,atBoolWith,truthForm,indexed_predicate,indexed_true]

private theorem indexed_truthTests (sig : Signature) (e : List Var) (p : Pat) :
    sig.truthTests (indexed e p) = sig.truthTests p := by
  let step := fun (p : Pat) (xs : List Nat) => xs.sum + if sig.atBool p then 1 else 0
  change Pat.fold step (indexed e p) = Pat.fold step p
  induction p using Pat.rec (motive_2 := fun ps => ∀ e,
      Pat.foldList step (indexedArgs e ps) = Pat.foldList step ps) generalizing e with
  | nil => rfl
  | cons p ps ih jh =>
    rename_i e
    rw [indexedArgs,Pat.foldList,Pat.foldList,ih,jh]
  | cmp op _ _ _ _ ih jh =>
    cases op <;> simp [indexed,Pat.fold,step,Signature.atBool,atBoolWith,truthForm,
      indexed_predicate,indexed_true] at *
    all_goals simp_all
  | _ => simp_all [indexed,Pat.fold,step,Signature.atBool,atBoolWith]

private theorem indexed_conjuncts (e : List Var) (p : Pat) :
    conjuncts (indexed e p) = (conjuncts p).map (indexed e) := by
  induction p using Pat.rec (motive_2 := fun _ => True) with
  | bin op _ _ _ ih jh => cases op <;> simp [indexed,conjuncts,ih,jh]
  | _ => first | rfl | trivial

private theorem indexed_guard (sig : Signature) (p : Pat) :
    sig.guardOfCondition (indexed [] p) = sig.guardOfCondition p := by
  simp only [Signature.guardOfCondition,indexed_truthTests,indexed_conjuncts,List.any_map,
    Function.comp_def,indexed_predicate,indexed_atBool]

private theorem condition_indexed (sig : Signature) {p q : Pat} (h : Plain.alpha (· == ·) p q = true) :
    indexed [] (sig.condition p) = indexed [] (sig.condition q) :=
  key_injective ((Plain.alphaKey_eq_iff_alpha _ _).mp (sig.condition_alpha_compat h))

theorem Signature.guard_alpha_compat (sig : Signature) {p q : Pat} (h : Plain.alpha (· == ·) p q = true) :
    sig.guard p = sig.guard q := by
  have same : indexed [] p = indexed [] q :=
    key_injective ((Plain.alphaKey_eq_iff_alpha _ _).mp h)
  have raw : sig.guardOfCondition p = sig.guardOfCondition q := by
    rw [← indexed_guard sig p,same,indexed_guard]
  have normalized : sig.guardOfCondition (sig.condition p) = sig.guardOfCondition (sig.condition q) := by
    rw [← indexed_guard sig (sig.condition p),condition_indexed sig h,indexed_guard]
  simp only [guard,raw,normalized]

theorem ensuresForm_alpha_compat (sig : Signature) {p q : Pat} (h : Plain.alpha (· == ·) p q = true) :
    ensuresForm sig p = ensuresForm sig q := by
  have same := condition_indexed sig h
  unfold ensuresForm
  generalize sig.condition p = a, sig.condition q = b at same ⊢
  cases a <;> cases b <;> try first | rfl | contradiction
  simp only [indexed,Pat.cmp.injEq] at same
  obtain ⟨rfl,rfl,rfl,hx,hy⟩ := same
  rename_i op s _ x y u v
  cases op
  · dsimp only
    rw [← indexed_predicate [] x,← indexed_predicate [] y,← indexed_true [] s x,
      ← indexed_true [] s y,hx,hy,indexed_predicate,indexed_predicate,indexed_true,indexed_true]
  · rfl

theorem isEnsures_alpha_compat (sig : Signature) {p q a b : Pat}
    (h : Plain.alpha (· == ·) p q = true) (k : Plain.alpha (· == ·) a b = true) :
    isEnsures sig p a = isEnsures sig q b := by
  have pred : predicateCondition (sig.condition a) = predicateCondition (sig.condition b) := by
    rw [← indexed_predicate [] (sig.condition a),condition_indexed sig k,indexed_predicate]
  rw [isEnsures,isEnsures,pred,ensuresForm_alpha_compat sig h]
  have same := condition_indexed sig h
  generalize sig.condition p = x, sig.condition q = y at same ⊢
  cases x <;> cases y <;> first | rfl | contradiction

private theorem Plain.conjunction_perm {ps qs : List Pat} (h : ps.Perm qs) :
    Plain.conjunction s ps = Plain.conjunction s qs := by
  have same : ps.contains (.bot s) = qs.contains (.bot s) := by
    simp [h.mem_iff]
  unfold Plain.conjunction
  rw [same,PatternOrder.sort_perm ((h.filter _).flatMap_right _)]

theorem Signature.condition_conj_assoc (sig : Signature) (s : KSort) (a b c : Pat) :
    sig.condition (.bin .conj s (.bin .conj s a b) c) =
      sig.condition (.bin .conj s a (.bin .conj s b c)) := by
  simp only [condition,plainWith,Plain.parts,beq_self_eq_true,Bool.and_self,ite_true,List.append_assoc]

theorem Signature.condition_conj_comm (sig : Signature) (s : KSort) (a b : Pat) :
    sig.condition (.bin .conj s a b) = sig.condition (.bin .conj s b a) := by
  simp only [condition,plainWith,Plain.parts,beq_self_eq_true,Bool.and_self,ite_true]
  exact Plain.conjunction_perm (List.perm_append_comm.map _)

theorem Signature.guard_conj_assoc (sig : Signature) (s : KSort) (a b c : Pat) :
    sig.guard (.bin .conj s (.bin .conj s a b) c) =
      sig.guard (.bin .conj s a (.bin .conj s b c)) := by
  have h1 : sig.truthTests (.bin .conj s (.bin .conj s a b) c) =
      sig.truthTests (.bin .conj s a (.bin .conj s b c)) := by
    simp only [truthTests,Pat.fold,Signature.atBool,atBoolWith,List.sum_cons,List.sum_nil,
      Bool.false_eq_true,ite_false,Nat.add_zero,Nat.add_assoc]
  simp only [guard,condition_conj_assoc,guardOfCondition,h1,conjuncts,List.any_append,Bool.or_assoc]

theorem Signature.guard_conj_comm (sig : Signature) (s : KSort) (a b : Pat) :
    sig.guard (.bin .conj s a b) = sig.guard (.bin .conj s b a) := by
  have h1 : sig.truthTests (.bin .conj s a b) = sig.truthTests (.bin .conj s b a) := by
    simp only [truthTests,Pat.fold,Signature.atBool,atBoolWith,List.sum_cons,List.sum_nil,
      Bool.false_eq_true,ite_false,Nat.add_zero]
    exact Nat.add_comm _ _
  unfold guard
  rw [sig.condition_conj_comm s a b]
  simp only [guardOfCondition,h1,conjuncts,List.any_append]
  rw [Bool.or_comm ((conjuncts a).any _) ((conjuncts b).any _),
    Bool.or_comm ((conjuncts a).any sig.atBool) ((conjuncts b).any sig.atBool)]

theorem requirement_conj_assoc (sig : Signature) (s : KSort) (a b c : Pat) :
    requirement sig (.bin .conj s (.bin .conj s a b) c) =
      requirement sig (.bin .conj s a (.bin .conj s b c)) := by
  unfold requirement
  rw [sig.guard_conj_assoc s a b c, sig.condition_conj_assoc s a b c]

theorem requirement_conj_comm (sig : Signature) (s : KSort) (a b : Pat) :
    requirement sig (.bin .conj s a b) = requirement sig (.bin .conj s b a) := by
  unfold requirement
  rw [sig.guard_conj_comm s a b, sig.condition_conj_comm s a b]

theorem plain_typed (h : Typed V params left s) : Typed V params (plain left) s := by
  have a : Plain.AtSort V params [] s (plain left) :=
    Plain.normalize_typed (mode := .operand) (isBool := fun _ => false) (fn := fun _ => false)
      h.2.1 h.1 s h.2.2
  exact ⟨a.bound,a.nodes,a.out⟩

theorem Signature.condition_typed (sig : Signature) (h : Typed V params left s) :
    Typed V params (sig.condition left) s := by
  have a : Plain.AtSort V params [] s (sig.condition left) := Plain.plainWith_typed ⟨h.1,h.2.1,h.2.2⟩
  exact ⟨a.bound,a.nodes,a.out⟩

theorem Rule.requires_origin {sig : Signature} {r : Rule} (mem : r ∈ sig.rules) :
    r.requiresLeft = readRequirement sig r.writtenLeft := by
  obtain ⟨⟨ps,body,attrs⟩,_,hit⟩ := List.mem_filterMap.mp mem
  unfold ruleOf? at hit
  split at hit
  · split at hit
    · contradiction
    cases Option.some.inj hit
    rfl
  · contradiction

theorem Rule.lhs_of_guard {sig : Signature} {r : Rule} (mem : r ∈ sig.rules)
    (selected : sig.predicateRequires = some true) (guard : sig.guard r.writtenLeft = .conjunct) :
    r.lhs = meetTrue sig (sig.condition r.writtenLeft) := by
  simp [lhs,requires_origin mem,readRequirement,selected,guard,requirement]

theorem Rule.lhs_typed {sig : Signature} {r : Rule} (mem : r ∈ sig.rules)
    (h : Typed V r.params r.writtenLeft r.ty) : Typed V r.params r.lhs r.ty := by
  rw [lhs,requires_origin mem,readRequirement,requirement]
  split
  · exact meetTrue_typed (sig.condition_typed h)
  · exact h

end KoreLean
