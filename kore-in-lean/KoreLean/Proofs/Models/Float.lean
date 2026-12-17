import KoreLean.Proofs.Models.Base
import Init.Data.Rat.Lemmas

namespace KoreLean.Models.Float
open Builtin BinaryFloat LibraryModel

private theorem monotone {i j : Int} (h : i ≤ j) : (2:Rat)^i ≤ 2^j := by
  obtain ⟨n,eq⟩ : ∃ n : Nat, j = i + (n:Int) := ⟨(j-i).toNat,by omega⟩
  subst j
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.natCast_succ,← Int.add_assoc,Rat.zpow_add_one (by decide : (2:Rat) ≠ 0)]
    have : 0 < (2:Rat)^i := Rat.zpow_pos (by decide)
    grind

private theorem times {a b : Nat} {x : Rat} (h : a ≤ b) (p : 0 < x) :
    (a:Rat)*x ≤ b*x := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) (Rat.le_of_lt p)

private theorem bounds {f : Format} {q : Rat} {a : Magnitude} (ha : Nearest f q a) :
    BinaryFloat.lower f a ≤ q ∧ q ≤ upper a ∧ (a.m % 2 ≠ 0 → BinaryFloat.lower f a < q ∧ q < upper a) := by
  have p : 0 < (2:Rat)^a.k := Rat.zpow_pos (by decide)
  have r : 0 < previousGap f a := by
    unfold previousGap
    split <;> exact Rat.zpow_pos (by decide)
  have lt : BinaryFloat.lower f a < upper a := by unfold BinaryFloat.lower upper; grind
  rcases ha.2.2 with h|⟨_,h⟩ <;> grind

private theorem sameExponent {f : Format} {q : Rat} {a b : Magnitude}
    (ha : Nearest f q a) (hb : Nearest f q b) (eq : a.k = b.k) (lt : a.m < b.m) : False := by
  have normal := ha.1.2.2.2.2.2.2
  have gap : previousGap f b = (2:Rat)^b.k := by unfold previousGap; split <;> first | rfl | omega
  have p : 0 < (2:Rat)^b.k := Rat.zpow_pos (by decide)
  obtain ⟨_,u,ua⟩ := bounds ha
  obtain ⟨l,_,lb⟩ := bounds hb
  have h := times (show a.m + 1 ≤ b.m by omega) p
  simp [upper,BinaryFloat.lower,Magnitude.value,gap,eq,Rat.add_mul] at u ua l lb h
  have ea : a.m % 2 = 0 := by grind
  have eb : b.m % 2 = 0 := by grind
  have h' := times (show a.m + 2 ≤ b.m by omega) p
  simp [Rat.add_mul] at h'
  grind

private theorem nextExponent {f : Format} {q : Rat} {a b : Magnitude}
    (ha : Nearest f q a) (hb : Nearest f q b) (lt : a.k < b.k) : False := by
  have p : 0 < (2:Rat)^a.k := Rat.zpow_pos (by decide)
  have ord := monotone (show a.k ≤ b.k-1 by omega)
  have pos : 0 < (2:Rat)^(b.k-1) := Rat.zpow_pos (by decide)
  have step : (2:Rat)^b.k = (2:Rat)^(b.k-1)*2 := by
    rw [← Rat.zpow_add_one (by decide : (2:Rat) ≠ 0),Int.sub_add_cancel]
  have move := Rat.mul_le_mul_of_nonneg_left ord (Rat.natCast_le_natCast.mpr (Nat.zero_le a.m))
  have lim := ha.1.2.2.2.1
  have fp := ha.1.1
  rw [show f.p = f.p-1+1 by omega,Nat.pow_succ] at lim
  have above : f.base < b.k := Int.lt_of_le_of_lt ha.1.2.2.2.2.1 lt
  have norm := hb.1.2.2.2.2.2.2
  obtain ⟨_,u,ua⟩ := bounds ha
  have l := (bounds hb).1
  simp only [BinaryFloat.lower,upper,Magnitude.value,previousGap] at l u ua
  split at l
  · have h := times (show a.m + 1 ≤ 2*b.m by omega) pos
    simp [Rat.add_mul,step] at h l
    have even : a.m % 2 = 0 := by grind
    have h' := times (show a.m + 2 ≤ 2*b.m by omega) pos
    simp [Rat.add_mul] at h'
    grind
  · have h := times (show a.m + 3 ≤ 2*b.m by omega) pos
    simp [Rat.add_mul,step] at h l
    grind

theorem nearestUnique {f : Format} {q : Rat} {a b : Magnitude}
    (ha : Nearest f q a) (hb : Nearest f q b) : a = b := by
  have k : a.k = b.k := by
    have h : ¬a.k < b.k := nextExponent ha hb
    have g : ¬b.k < a.k := nextExponent hb ha
    omega
  have m : a.m = b.m := by
    have h : ¬a.m < b.m := sameExponent ha hb k
    have g : ¬b.m < a.m := sameExponent hb ha k.symm
    omega
  cases a; cases b; congr

private theorem notTiny {f : Format} {q : Rat} {a : Magnitude} (ha : Nearest f q a)
    (tiny : q ≤ (2:Rat)^f.base / 2) : False := by
  have ord := monotone ha.1.2.2.2.2.1
  have p : 0 < (2:Rat)^a.k := Rat.zpow_pos (by decide)
  have pos := ha.1.2.2.1
  have h := times (show 1 ≤ a.m by omega) p
  have gap : previousGap f a ≤ (2:Rat)^a.k := by
    unfold previousGap
    split <;> exact monotone (by omega)
  obtain ⟨l,_,odd⟩ := bounds ha
  simp [BinaryFloat.lower,Magnitude.value] at l odd h
  have even : a.m % 2 = 0 := by grind
  have h' := times (show 2 ≤ a.m by omega) p
  grind

def rs : Readings := [(thinData.key,"rest"),(aboveLiteral.key,"rest"),(zeroSign.key,"written-sign"),
  (nanSign.key,"one-positive-nan"),(infinityOrder.key,"ends"),
  (Point.constructorMeaning.key,"constructors-unless-equated")]

variable {c : Choice}

theorem readsUnique (ext : ExtendsReadings c rs) {t x y} (a : Reads c t x) (b : Reads c t y) :
    x = y := by
  obtain ⟨f,r,e,h⟩ := a
  obtain ⟨g,s,d,l⟩ := b
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans d))
  have thin := ext thinData.key "rest" (by decide)
  have above := ext aboveLiteral.key "rest" (by decide)
  cases r with
  | nan => exact h.trans l.symm
  | infinity => exact h.2.trans l.2.symm
  | scaled =>
    rcases h.2.2.2 with ⟨_,rfl⟩|⟨_,_,bad,_⟩ <;>
      rcases l.2.2.2 with ⟨_,rfl⟩|⟨_,_,bad,_⟩ <;> grind
  | decimal =>
    rcases h.2 with ⟨_,rfl⟩|⟨a,ha,rfl⟩|⟨_,_,_,t,rfl⟩|⟨_,_,bad,_⟩|⟨bad,_⟩ <;>
      rcases l.2 with ⟨_,rfl⟩|⟨b,hb,rfl⟩|⟨_,_,_,u,rfl⟩|⟨_,_,bad,_⟩|⟨bad,_⟩
    all_goals first
      | rfl
      | rw [nearestUnique ha hb]
      | exact False.elim (notTiny ha u)
      | exact False.elim (notTiny hb t)
      | grind

def fp := Collections.item
def x := request [.sortDecl ⟨"SortKItem",[],true,[CellCollection.hook "FLOAT.Float"]⟩]
  (.dv fp "NaN") rs
abbrev sig := x.signature

theorem sentences : sig.sentences = [.sortDecl ⟨"SortKItem",[],true,[CellCollection.hook "FLOAT.Float"]⟩] := by
  simp [sig,x,request,Request.signature,Signature.ofModule,Signature.sentences_ofSentences,
    Definition.scope,KModule.imports]
theorem src : Source sig := Source.of_request (by rw [sentences]; rfl)

theorem only {s k} (hit : domainName? sig s = some k) : k = "FLOAT.Float" := by
  match s with
  | .app _ [] =>
    rw [domainName?] at hit
    obtain ⟨_,found,rest⟩ := CheckedCall.bind_some hit
    obtain ⟨_,attr⟩ := CheckedCall.guard_some rest
    have mem := (src.declaredSort found).1
    simp [sentences] at mem
    subst_vars
    exact (Option.some.inj attr).symm
  | .app _ (_::_) | .var _ => contradiction

def model (c : Choice) : Model where
  Val := FPNumber
  carrier _ _ := True
  rel _ _ _ := False
  token s t v := domainName? sig s = some "FLOAT.Float" ∧ Reads c t v
  step _ _ _ := False

theorem noDecl : sig.declarations = [] := by rw [Signature.declarations,sentences]; rfl

def interpretation (ext : ExtendsReadings c rs) : Interpretation sig c (model c) where
  describes _ x v := x = v
  token _ _ dom _ x read := ⟨x,rfl,fun _ => ⟨fun h => readsUnique ext read h.2,
    fun e => ⟨dom,e ▸ read⟩⟩⟩
  ints := (src.profile _).ints
  bools := (src.profile _).interprets _ (by decide)
  texts := (src.profile _).texts
  nans _ f v := f.make .nan = v
  identity := by
    intro _ _ _ _ _ _ _ a b _ _ _ _ p q
    rw [readsUnique ext a p.2,readsUnique ext b q.2]; rfl

  classes := by
    intro _ _ _
    constructor
    · rintro f x v rfl rfl
      exact ⟨rfl,rfl⟩
    · rintro f sign x v rfl rfl
      rfl

theorem observes : observesLiterals sig = true := by
  rw [observesLiterals,src.source,sentences]
  simp only [domainName?,Signature.lookup_sort]
  rfl

private theorem nan : lexical "NaN" = some (⟨53,11⟩,.nan) := by
  have eq : "NaN".splitOn "p" = ["NaN"] := by
    rw [String.splitOn,ite_eq_right (by decide)]
    iterate 3 rw [String.splitOnAux,ite_eq_right (by decide),ite_eq_right (by decide)]
    rw [String.splitOnAux,ite_eq_left (by decide)]
    rfl
  unfold lexical suffix? splitSuffix?
  dsimp only
  rw [show "NaN".map (fun c => if c = 'P' then 'p' else if c = 'X' then 'x' else c) = "NaN" by rw [String.map_eq_internal]; decide,eq]
  dsimp only
  simp only [String.endsWith_char_eq_getLast?]
  rw [ite_eq_right (by decide),ite_eq_right (by decide)]
  rfl

set_option maxHeartbeats 800000 in
private theorem inf : lexical "Infinity" = some (⟨53,11⟩,.infinity false) := by
  have eq : "Infinity".splitOn "p" = ["Infinity"] := by
    rw [String.splitOn,ite_eq_right (by decide)]
    iterate 8 rw [String.splitOnAux,ite_eq_right (by decide),ite_eq_right (by decide)]
    rw [String.splitOnAux,ite_eq_left (by decide)]
    rfl
  unfold lexical suffix? splitSuffix?
  dsimp only
  rw [show "Infinity".map (fun c => if c = 'P' then 'p' else if c = 'X' then 'x' else c) = "Infinity" by rw [String.map_eq_internal]; decide,eq]
  dsimp only
  simp only [String.endsWith_char_eq_getLast?]
  rw [ite_eq_right (by decide),ite_eq_right (by decide)]
  rfl

theorem distinct (ext : ExtendsReadings c rs) :
    ∃ v w, (model c).token fp "NaN" v ∧ (model c).token fp "Infinity" w ∧ v ≠ w := by
  have dom : domainName? sig fp = some "FLOAT.Float" := by
    rw [src.source,sentences,fp,Collections.item,domainName?,Signature.lookup_sort]; rfl
  have l : Reads c "NaN" ⟨53,11,.nan⟩ := ⟨⟨53,11⟩,.nan,nan,rfl⟩
  have r : Reads c "Infinity" ⟨53,11,.infinity false⟩ :=
    ⟨⟨53,11⟩,.infinity false,inf,ext _ _ (by decide),rfl⟩
  refine ⟨_,_,⟨dom,l⟩,⟨dom,r⟩,fun eq => ?_⟩
  have bad := ((interpretation ext).identity observes fp dom l r
    (identified_sound ext rfl) (identified_sound ext rfl) _ _ ⟨dom,l⟩ ⟨dom,r⟩).mp eq
  contradiction

set_option maxRecDepth 4096 in
theorem realizes : P3 standard x := by
  have ok : Registry.accepts Registry.parameters rs = true := by decide +kernel
  obtain ⟨c,ext,admissible⟩ := (Registry.accepts_iff.mp ok).has_assignment
  have no : sig.axioms = [] := by rw [Signature.axioms,sentences]; rfl
  have inj := src.flat no (model c)
  have absent {h ts s k} : ¬ Collections.Named sig h ts s k := by
    rintro ⟨_,⟨mem,_⟩,_⟩
    rw [noDecl] at mem
    contradiction
  have nc {f} : ¬ isConstructor sig f := by
    rintro ⟨_,⟨mem,_⟩,_⟩
    rw [noDecl] at mem
    contradiction
  refine src.realizes (x := x) ext admissible ?_ ?_ inj ?_ (by simp [no]) (fun _ _ _ h => h)
  · exact ⟨fun _ _ => ⟨(default : FPNumber),trivial⟩,fun _ _ _ _ _ _ _ _ _ => trivial,
      fun _ _ _ _ _ => trivial,fun _ _ _ h => False.elim h⟩
  · exact src.attributes (by rw [ext _ "constructors-unless-equated" (by decide)]; decide)
      (fun _ h => False.elim (nc h)) (fun _ _ _ _ l => False.elim l)
      (fun _ h => False.elim (nc h)) (fun _ _ h => False.elim (nc h)) (fun _ _ h => False.elim (nc h))
  · exact src.hooks inj ⟨Substitution.Laws.absent (fun _ h => nomatch only h),
      World.Laws.absent (fun n => False.elim (absent n)),fun _ _ _ n => False.elim (absent n)⟩
      ⟨(src.profile (model c)).index,interpretation ext,fun _ _ _ _ n => False.elim (absent n)⟩
      (fun _ h => nomatch only h) (fun _ h => nomatch only h)

end KoreLean.Models.Float
