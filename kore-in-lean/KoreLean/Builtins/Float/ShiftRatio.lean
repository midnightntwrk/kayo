import KoreLean.Builtins.Float
import KoreLean.Builtins.Arithmetic

namespace KoreLean.Builtin.BinaryFloat

open Collections (Value)
open Arithmetic (Direction)

/-- Cancel equal nonzero left shifts before constructing either integer or
    printing its decimal expansion. The shift magnitude occurs only in proofs. -/
def shiftRatio (sig : Signature) (rs : Readings) (c : Call) : Result :=
  match c.args with
  | [.app h [.dv s a,.dv t b],den,.dv u prec,.dv v exp] =>
    match intToken? a, intToken? b, intToken? prec, intToken? exp with
    | some x, some i, some p, some e =>
      if c.key = "FLOAT.rat2float" ∧ c.op.args = [s,s,s,s] ∧
          t = s ∧ u = s ∧ v = s ∧ den = .app h [.dv s a,.dv s b] ∧
          Collections.named sig h [s,s] s "INT.shl" = true ∧
          domainName? sig s = some integers.hook ∧ x ≠ 0 ∧ 0 ≤ i ∧ Sized p e then
        match fromRat rs ⟨p.toNat,e.toNat⟩ 1 with
        | some y => emit sig rs c.op.result (.fp y.val)
        | none => .unknown
      else .unknown
    | _, _, _, _ => .unknown
  | _ => .unknown

variable {sig : Signature} {choice : Choice} {M : Model} {ρ : Valuation M}

private theorem shift_value (laws : Arithmetic.Laws sig choice M)
    {s : KSort} {h : Head} {a b : String} {x i : Int}
    (named : Collections.Named sig h [s,s] s "INT.shl")
    (dom : domainName? sig s = some integers.hook) (ri : Representation integers M s)
    (ax : intToken? a = some x) (bi : intToken? b = some i) (hi : 0 ≤ i) :
    Value M ρ (.app h [.dv s a,.dv s b]) (ri.encode (Direction.left.spec x i.toNat)) := by
  have rel := laws.shifts .left h [s,s] s named dom ri (x,i,()) [ri.encode x,ri.encode i]
    ⟨s,[s],ri,[ri.encode i],rfl,dom,rfl,s,[],ri,[],rfl,dom,rfl,rfl,rfl⟩
    (some (Direction.left.spec x i.toNat)) (.inl ⟨hi,rfl⟩)
  have left := (Scalar.Spells.int ax).denotes ri ρ
  have right := (Scalar.Spells.int bi).denotes ri ρ
  intro z
  exact (Value.binary left right h z).trans ((rel z).trans (by simp))

private theorem cons_values {p : Pat} {ps : List Pat} {x : M.Val} {xs : List M.Val}
    (first : Value M ρ p x) (tail : ∀ ys, M.denoteArgs KSort.var ρ ps ys ↔ xs = ys) :
    ∀ ys, M.denoteArgs KSort.var ρ (p :: ps) ys ↔ x :: xs = ys := by
  intro ys
  rw [Model.denoteArgs]
  constructor
  · rintro ⟨v,vs,rfl,hv,hvs⟩
    rw [(first v).mp hv,(tail vs).mp hvs]
  · rintro rfl
    exact ⟨x,xs,rfl,(first _).mpr rfl,(tail _).mpr rfl⟩

theorem shiftRatio_sound {rs : Readings} {c : Call}
    (ext : ExtendsReadings choice rs) (laws : Laws sig choice M)
    (ints : Arithmetic.Laws sig choice M) (checked : CheckedCall sig c) :
    CorrectResult M ρ c (shiftRatio sig rs c) := by
  unfold shiftRatio
  split
  next h s a t b den u prec v exp args =>
    split
    next x i p e ax bi pp ee =>
      split
      next ok =>
        obtain ⟨key,types,rfl,rfl,rfl,rfl,decl,dom,hx,hi,fmt⟩ := ok
        split
        next y _ =>
          simp only [emit]
          split
          next valid =>
            obtain ⟨r,model⟩ := laws.models
            obtain ⟨result,rep,value⟩ := read_sound (ρ := ρ) r ext checked.output valid.2
            have sorted := checked.operands
            rw [types] at sorted
            obtain ⟨ri⟩ := ints.ints _ (List.all_eq_true.mp sorted _ (.head _)) dom
            let n := Direction.left.spec x i.toNat
            have nz : n ≠ 0 := Int.mul_ne_zero hx (by
              exact Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide))))
            have ratio : (n : Rat) / (n : Rat) = 1 := by
              rw [Rat.div_def, Rat.mul_inv_cancel _ (by simpa using nz)]
            have graph : Graph choice "FLOAT.rat2float" [.int n,.int n,.int p,.int e] (.fp y.val) :=
              .conversionOf (.rational n n p e nz fmt.1 fmt.2.1 (by rw [ratio]; exact y.property choice ext))
            have rel := model _ _ _ _ (Collections.named_for checked types rfl key) _ _ graph
              [ri.encode n,ri.encode n,ri.encode p,ri.encode e]
              (.cons ⟨dom,ri,rfl⟩ (.cons ⟨dom,ri,rfl⟩ (.cons ⟨dom,ri,rfl⟩ (.cons ⟨dom,ri,rfl⟩ .nil))))
              result rep
            have sh := shift_value (ρ := ρ) ints (Collections.named_sound decl) dom ri ax bi hi
            have values := cons_values sh (cons_values sh
              (cons_values ((Scalar.Spells.int pp).denotes ri ρ)
                (cons_values ((Scalar.Spells.int ee).denotes ri ρ)
                  (ps := []) (xs := []) (fun _ => eq_comm))))
            intro z
            refine Iff.trans ?_ (value z).symm
            rw [args,Model.denotes,Model.denote,Head.subst_id]
            constructor
            · rintro ⟨ys,hy,hz⟩
              rw [← (values ys).mp hy] at hz
              exact (rel z).mp hz
            · exact fun eq => ⟨_,(values _).mpr rfl,(rel z).mpr eq⟩
          next => exact True.intro
        next => exact True.intro
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

def shiftPlugin : Plugin :=
  ⟨fun sig c M => Laws sig c M ∧ Arithmetic.Laws sig c M,
    fun sig rs c => if c.key == "FLOAT.rat2float" then shiftRatio sig rs c else .unknown⟩

theorem shiftPlugin_sound : shiftPlugin.Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change Laws sig choice M ∧ Arithmetic.Laws sig choice M at spec
  unfold shiftPlugin
  dsimp only
  split
  · exact shiftRatio_sound ext spec.1 spec.2 (CheckedCall.of_call spec.1.index ok)
  · exact True.intro

end KoreLean.Builtin.BinaryFloat
