import KoreLean.Proofs.Alternatives
import KoreLean.Rulings.Residual
import KoreLean.Proofs.Structural.Stationary
import KoreLean.Proofs.Results

namespace KoreLean.Rulings.Residual
open Builtin BinaryFloat Exec

variable {x : Request} {std : Standard} {w : Frame} {ρ : Valuation w.M} {z : w.M.Val}
  {p q : Pat} {s : KSort} {t : String}

private abbrev context (x : Request) := Context.make x (Backend.runtime.host x)

theorem different_sound (support : Backend.runtime.Supports std) (hw : w.Realizes std x)
    (ok : different (context x) p s t = true) (l : w.M.denotes ρ p z)
    (r : w.M.denotes ρ (.dv s t) z) : False := by
  simp only [different,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨out,ty⟩,dom⟩,see⟩,ok⟩ := ok
  split at ok
  next ds a read lit =>
    have laws := Backend.runtime_sound.floats (support.laws hw)
    obtain ⟨m,real⟩ := laws.models
    have ext : ExtendsReadings w.choice (context x).readings := hw.2.2.1
    obtain ⟨v,val,d,mem,rep⟩ := operand_sound m real laws.index ext ρ out ty read
    obtain ⟨u,desc,token⟩ := m.token s ty dom t a (parse_sound ext lit)
    rw [Model.denotes,Model.denote,KSort.subst_id] at r
    have eq := ((token z).mp r).trans ((val z).mp l)
    subst u
    have apart := List.all_eq_true.mp ok d mem
    have obs := m.classes see s dom
    cases d with
    | fp y =>
      simp only [incompatible,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,beq_iff_eq] at apart
      have h := rep.2
      have no := apart.1
      rcases apart.2 with pos|neg
      · rw [pos] at h
        exact Bool.false_ne_true (no.symm.trans (obs.2 _ _ a v h desc))
      · rw [neg] at h
        exact Bool.false_ne_true (no.symm.trans (obs.2 _ _ a v h desc))
    | spread k =>
      cases k with
      | anyNaN f => exact of_decide_eq_true apart (obs.1 f a v rep.2 desc)
      | _ => contradiction
    | _ => contradiction
  next => contradiction

theorem excludes_sound (support : Backend.runtime.Supports std) (valid : P1.Answerable x)
    (hw : w.Realizes std x) (hρ : ρ.Sorted w.sig KSort.var)
    (ok : excludes (context x) p q = true) (l : w.M.denotes ρ p z)
    (r : w.M.denotes ρ q z) : False := by
  unfold excludes at ok
  split at ok
  next =>
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨rfl,inj⟩,tp⟩,tq⟩,apart⟩ := ok
    have sig : w.sig = (context x).sig := hw.2.1
    rw [← sig] at tp tq
    obtain ⟨_,left,right⟩ := Stationary.sameArgs (host := Backend.runtime.host x)
      valid hw hρ hρ inj tp tq l r
    rw [Model.denoteArgs] at left right
    obtain ⟨a,_,rfl,ha,_⟩ := left
    obtain ⟨_,_,eq,hb,_⟩ := right
    cases eq
    exact different_sound support hw apart ha hb
  next => contradiction

theorem pair_sound (support : Backend.runtime.Supports std) (valid : P1.Answerable x)
    (hw : w.Realizes std x) (hρ : ρ.Sorted w.sig KSort.var)
    {out : Pat} (ok : pair (context x) p q = some out) :
    w.M.denotes ρ out z ↔ w.M.denotes ρ p z ∨ w.M.denotes ρ q z := by
  unfold pair at ok
  split at ok
  next =>
    split at ok
    next good =>
      cases Option.some.inj ok
      obtain ⟨shape,apart,sort,checked⟩ := good
      have b := Backend.runtime_sound.basis support valid w hw
      have sorted : ρ.Sorted (context x).sig KSort.var := by rw [hw.2.1] at hρ; exact hρ
      have same := ((Normalize.respell b).bottomUp _ _ ⟨sort,checked⟩).meaning ρ sorted
      rw [← same]
      have no := fun {y} => excludes_sound (z := y) support valid hw hρ apart
      constructor
      · intro h
        left
        refine ⟨h,?_,?_⟩
        · rw [KSort.subst_id]
          exact b.model.of_every _ _ checked sort ρ sorted z h
        · rcases shape with rfl | ⟨rfl,rfl⟩
          · rintro ⟨_,y,u,v⟩
            exact no u v
          · exact no h
      · rintro (⟨h,_⟩|⟨_,_,y,u,v⟩)
        · exact h
        · exact False.elim (no u v)
    next => contradiction
  next => contradiction

theorem preimage_sound (support : Backend.runtime.Supports std) (valid : P1.Answerable x)
    (hw : w.Realizes std x) (hρ : ρ.Sorted x.signature KSort.var)
    {v : Var} {t : KSort} (ok : preimage (context x) s p v q = true) :
    ∃ y, w.M.denotes ρ p y ∧ w.M.denotes ρ (.bind .ex t v q) y := by
  simp only [preimage,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨elem,kind⟩,subject⟩,live⟩,term,_,⟨⟨⟨⟨closed,checked⟩,single⟩,inst⟩,same⟩⟩ := ok
  have b := Backend.runtime_sound.basis support valid w hw
  have norm := Normalize.of_basis valid hw b
  have hp := Refute.checkedAt_sound subject
  have ht := Refute.checkedAt_sound checked
  obtain ⟨y,hy⟩ := b.inhabited ρ hρ p hp.2 live
  obtain ⟨u,unique⟩ := b.single ρ hρ term ht.2 single
  have inside := (b.sorted hρ ht).inside u ((unique u).mpr rfl)
  have constant : ∀ ξ : Valuation w.M, w.M.denotes ξ term = (fun z => z = u) :=
    fun ξ => (Model.denote_closed KSort.var ξ ρ (P1.binderKinds_of_nodes ht.2) closed).trans
      (funext fun z => propext (unique z))
  refine ⟨y,hy,u,inside,?_⟩
  let instancePat := q.subst KSort.var (Witness.assign v term)
  have hit : w.M.denotes ρ p = w.M.denotes ρ ((context x).normalize p) :=
    (norm s p hp).meaning ρ hρ
  have instHit : w.M.denotes ρ instancePat = w.M.denotes ρ ((context x).normalize instancePat) :=
    (norm s instancePat (Refute.checkedAt_sound inst)).meaning ρ hρ
  rw [hit, same, ← instHit,
    (Witness.assigned (ρ := ρ) elem constant).denotes kind] at hy
  exact hy

theorem positive_sound (support : Backend.runtime.Supports std) (valid : P1.Answerable x)
    (hw : w.Realizes std x) (hρ : ρ.Sorted w.sig KSort.var)
    {out : Pat} (ok : positive (context x) p q = some out) :
    w.M.denotes ρ out z ↔ w.M.denotes ρ p z ∨ w.M.denotes ρ q z := by
  unfold positive at ok
  split at ok
  next _ _ _ _ _ _ t _ _ _ _ _ _ =>
    split at ok
    next good =>
      cases Option.some.inj ok
      obtain ⟨rfl,rfl,ty,proof⟩ := good
      rw [hw.2.1] at hρ
      have b := Backend.runtime_sound.basis support valid w hw
      have live := preimage_sound (t := t) support valid hw hρ proof
      constructor
      · intro h
        exact .inl ⟨h,(b.sorted hρ (Refute.checkedAt_sound ty)).inside z h,live⟩
      · rintro (⟨h,_⟩|⟨_,inside,no⟩)
        · exact h
        · exact False.elim (no ⟨inside,live⟩)
    next => contradiction
  next => contradiction

end KoreLean.Rulings.Residual
