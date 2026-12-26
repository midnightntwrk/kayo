module

import Std.Data.HashSet.Lemmas

@[expose] public section
namespace KayoLRAT

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Cnf := List Clause
abbrev Step := Clause × List Nat
abbrev Proof := List Step

def negLit (l : Lit) : Lit := (l.1, !l.2)

def evalLit (asgn : Nat → Bool) (l : Lit) : Bool :=
  if l.2 then asgn l.1 else !asgn l.1

def evalClause (asgn : Nat → Bool) : Clause → Bool
  | [] => false
  | l :: ls => evalLit asgn l || evalClause asgn ls

def evalCnf (asgn : Nat → Bool) : Cnf → Bool
  | [] => true
  | c :: cs => evalClause asgn c && evalCnf asgn cs

def Unsat (db : Cnf) : Prop := ∀ asgn, evalCnf asgn db = false

def nthClause : Cnf → Nat → Option Clause
  | [], _ => none
  | c :: _, 0 => some c
  | _ :: cs, n + 1 => nthClause cs n

def litEq (a b : Lit) : Bool := Nat.beq a.1 b.1 && (a.2 == b.2)

def memLit (x : Lit) : List Lit → Bool
  | [] => false
  | y :: ys => litEq x y || memLit x ys

def reduceClause (falsified : List Lit) : Clause → Option (Option Lit)
  | [] => none
  | l :: ls =>
    if memLit l falsified then
      reduceClause falsified ls
    else
      match reduceClause falsified ls with
      | none => some (some l)
      | some (some u) => if litEq l u then some (some u) else some none
      | some none => some none

def checkRupHints (db : Cnf) (falsified : List Lit) : List Nat → Bool
  | [] => false
  | idx :: rest =>
    match nthClause db idx with
    | none => false
    | some c =>
      match reduceClause falsified c with
      | none => true
      | some (some u) => checkRupHints db (negLit u :: falsified) rest
      | some none => false

def checkProof (db : Cnf) : Proof → Bool
  | [] => false
  | ([], hints) :: _ => checkRupHints db [] hints
  | (c, hints) :: rest =>
    if checkRupHints db c hints then
      checkProof (db ++ [c]) rest
    else
      false

private theorem nthClause_eq_getElem? (db : Cnf) (i : Nat) :
    nthClause db i = db[i]? := by
  induction db generalizing i with
  | nil => simp [nthClause]
  | cons c db ih => cases i <;> simp [nthClause, ih]

theorem nthClause_toList (db : Array Clause) (i : Nat) :
    nthClause db.toList i = db[i]? := by
  rw [nthClause_eq_getElem?, Array.getElem?_toList]

private def reduceIndexed (falsified : @& Std.HashSet Lit) : Clause → Option (Option Lit)
  | [] => none
  | l :: ls =>
    if falsified.contains l then
      reduceIndexed falsified ls
    else
      match reduceIndexed falsified ls with
      | none => some (some l)
      | some (some u) => if litEq l u then some (some u) else some none
      | some none => some none

private theorem reduceIndexed_eq (fs : List Lit) (s : Std.HashSet Lit)
    (h : ∀ l, s.contains l = memLit l fs) (c : Clause) :
    reduceIndexed s c = reduceClause fs c := by
  induction c with
  | nil => rfl
  | cons l ls ih => simp only [reduceIndexed, reduceClause, h, ih]

private def checkHintsIndexed (db : @& Array Clause) (falsified : Std.HashSet Lit) : List Nat → Bool
  | [] => false
  | idx :: rest =>
    match db[idx]? with
    | none => false
    | some c =>
      match reduceIndexed falsified c with
      | none => true
      | some (some u) => checkHintsIndexed db (falsified.insert (negLit u)) rest
      | some none => false

private theorem checkHintsIndexed_eq (db : Array Clause) (fs : List Lit) (s : Std.HashSet Lit)
    (h : ∀ l, s.contains l = memLit l fs) (hints : List Nat) :
    checkHintsIndexed db s hints = checkRupHints db.toList fs hints := by
  induction hints generalizing fs s with
  | nil => rfl
  | cons i rest ih =>
    simp only [checkHintsIndexed, checkRupHints, nthClause_toList, reduceIndexed_eq fs s h]
    split
    · rfl
    split
    · rfl
    · apply ih
      intro l
      rw [Std.HashSet.contains_insert, h, memLit, BEq.comm]
      rfl
    · rfl

private theorem checkRupHintsArray_eq (db : Array Clause) (fs : List Lit) (hints : List Nat) :
    checkHintsIndexed db (.ofList fs) hints = checkRupHints db.toList fs hints := by
  apply checkHintsIndexed_eq
  intro l
  rw [Std.HashSet.contains_ofList]
  induction fs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.contains_cons, ih, memLit]
    rfl

private def checkProofArray (db : Array Clause) : Proof → Bool
  | [] => false
  | ([], hints) :: _ => checkHintsIndexed db (.ofList []) hints
  | (c, hints) :: rest =>
    if checkHintsIndexed db (.ofList c) hints then
      checkProofArray (db.push c) rest
    else
      false

private theorem checkProofArray_eq (db : Array Clause) (prf : Proof) :
    checkProofArray db prf = checkProof db.toList prf := by
  induction prf generalizing db with
  | nil => rfl
  | cons step rest ih =>
    rcases step with ⟨c, hints⟩
    cases c <;> simp only [checkProofArray, checkProof, checkRupHintsArray_eq, ih, Array.toList_push]

@[no_expose] def checkProofFast (db : Cnf) (prf : Proof) : Bool :=
  checkProofArray db.toArray prf

@[csimp] theorem checkProof_eq_fast : checkProof = checkProofFast := by
  funext db prf
  simp [checkProofFast, checkProofArray_eq]

theorem litEq_sound {a b : Lit} (h : litEq a b = true) : a = b := by
  rcases a with ⟨va, pa⟩
  rcases b with ⟨vb, pb⟩
  simp only [litEq, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
  cases h.1; cases h.2; rfl

theorem evalLit_neg (asgn : Nat → Bool) (l : Lit) :
    evalLit asgn (negLit l) = !evalLit asgn l := by
  rcases l with ⟨v, p⟩
  cases p <;> simp [negLit, evalLit]

theorem nthClause_true {db : Cnf} {idx : Nat} {c : Clause} {asgn : Nat → Bool}
    (hdb : evalCnf asgn db = true) (hnth : nthClause db idx = some c) :
    evalClause asgn c = true := by
  induction db generalizing idx with
  | nil => cases hnth
  | cons d ds ih =>
    simp only [evalCnf, Bool.and_eq_true] at hdb
    cases idx with
    | zero => cases hnth; exact hdb.1
    | succ n => exact ih hdb.2 hnth

theorem memLit_false_of_evalClause_false {asgn : Nat → Bool} {cs : Clause} {x : Lit}
    (hcs : evalClause asgn cs = false) (hm : memLit x cs = true) : evalLit asgn x = false := by
  induction cs with
  | nil => simp [memLit] at hm
  | cons y ys ih =>
    simp only [evalClause, Bool.or_eq_false_iff] at hcs
    simp only [memLit, Bool.or_eq_true] at hm
    rcases hm with heq | hrest
    · rw [litEq_sound heq]; exact hcs.1
    · exact ih hcs.2 hrest

theorem reduceClause_sound {falsified : List Lit} {c : Clause} {asgn : Nat → Bool}
    (hf : ∀ l, memLit l falsified = true → evalLit asgn l = false)
    (hc : evalClause asgn c = true) :
    (reduceClause falsified c ≠ none) ∧
    (∀ u, reduceClause falsified c = some (some u) → evalLit asgn u = true) := by
  induction c with
  | nil => simp [evalClause] at hc
  | cons l ls ih =>
    simp only [evalClause, Bool.or_eq_true] at hc
    simp only [reduceClause]
    by_cases hm : memLit l falsified = true
    · rw [hm]; simp only [↓reduceIte]
      have hl : evalLit asgn l = false := hf l hm
      rcases hc with hlt | hls
      · rw [hl] at hlt; cases hlt
      · exact ih hls
    · have hmf : memLit l falsified = false := Bool.eq_false_iff.mpr hm
      rw [hmf]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases hred : reduceClause falsified ls with
      | none =>
        constructor
        · intro h; cases h
        · intro u hu; cases hu
          rcases hc with hlt | hls
          · exact hlt
          · exact False.elim ((ih hls).1 hred)
      | some opt =>
        cases opt with
        | none =>
          constructor
          · intro h; cases h
          · intro u hu; cases hu
        | some v =>
          simp only
          by_cases hlv : litEq l v = true
          · rw [hlv]; simp only [↓reduceIte]
            constructor
            · intro h; cases h
            · intro u hu
              cases hu
              rcases hc with hlt | hls
              · rw [← litEq_sound hlv]; exact hlt
              · exact (ih hls).2 _ hred
          · have hlf : litEq l v = false := Bool.eq_false_iff.mpr hlv
            rw [hlf]; simp only [Bool.false_eq_true, ↓reduceIte]
            constructor
            · intro h; cases h
            · intro u hu; cases hu

theorem checkRupHints_sound {db : Cnf} {falsified : List Lit} {hints : List Nat} {asgn : Nat → Bool}
    (hdb : evalCnf asgn db = true)
    (hf : ∀ l, memLit l falsified = true → evalLit asgn l = false)
    (hok : checkRupHints db falsified hints = true) : False := by
  induction hints generalizing falsified with
  | nil => simp [checkRupHints] at hok
  | cons idx rest ih =>
    simp only [checkRupHints] at hok
    cases hnth : nthClause db idx with
    | none => simp [hnth] at hok
    | some c =>
      simp only [hnth] at hok
      have hc : evalClause asgn c = true := nthClause_true hdb hnth
      have ⟨hne, hunit⟩ := reduceClause_sound hf hc
      cases hred : reduceClause falsified c with
      | none => exact hne hred
      | some opt =>
        cases opt with
        | none => simp [hred] at hok
        | some u =>
          simp only [hred] at hok
          have hu : evalLit asgn u = true := hunit u hred
          have hneg : evalLit asgn (negLit u) = false := by
            rw [evalLit_neg, hu]; rfl
          refine ih (falsified := negLit u :: falsified) ?_ hok
          intro l hl
          simp only [memLit, Bool.or_eq_true] at hl
          rcases hl with heq | hl'
          · rw [litEq_sound heq]; exact hneg
          · exact hf l hl'

theorem evalCnf_append {asgn : Nat → Bool} {db : Cnf} {c : Clause}
    (hdb : evalCnf asgn db = true) (hc : evalClause asgn c = true) :
    evalCnf asgn (db ++ [c]) = true := by
  induction db with
  | nil => simp [evalCnf, hc]
  | cons d ds ih =>
    simp only [List.cons_append, evalCnf, Bool.and_eq_true] at hdb ⊢
    exact ⟨hdb.1, ih hdb.2⟩

theorem rup_entails {db : Cnf} {c : Clause} {hints : List Nat} {asgn : Nat → Bool}
    (hdb : evalCnf asgn db = true) (hrup : checkRupHints db c hints = true) :
    evalClause asgn c = true := by
  cases hec : evalClause asgn c with
  | true => rfl
  | false =>
    exact False.elim
      (checkRupHints_sound hdb (fun _ hx => memLit_false_of_evalClause_false hec hx) hrup)

theorem sound {db : Cnf} {prf : Proof} (hok : checkProof db prf = true) : Unsat db := by
  intro asgn
  cases hdb : evalCnf asgn db with
  | false => rfl
  | true =>
    exfalso
    induction prf generalizing db with
    | nil => simp [checkProof] at hok
    | cons step rest ih =>
      rcases step with ⟨c, hints⟩
      cases c with
      | nil =>
        simp only [checkProof] at hok
        exact checkRupHints_sound hdb (by intro l hl; simp [memLit] at hl) hok
      | cons l ls =>
        simp only [checkProof] at hok
        split at hok
        · rename_i hrup
          exact ih hok (evalCnf_append hdb (rup_entails hdb hrup))
        · cases hok

theorem sound_not_sat {db : Cnf} {prf : Proof} (hok : checkProof db prf = true)
    (asgn : Nat → Bool) : ¬ (evalCnf asgn db = true) := by
  intro h
  rw [sound hok asgn] at h
  cases h

end KayoLRAT
