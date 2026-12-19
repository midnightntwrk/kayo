import KayoBridge.EqDispatch

namespace KayoBridge.GeneralSimExamples.Utxo
open KoreLean EqTerm KoreModel

set_option maxHeartbeats 1000000

def r_utxo_0_0 : EmittedEq :=
  ⟨some 20, [field "paid" (v "Varp2") (field "unspent" (v "Varp1") nilF), variant "Utxo" "Available" nilL, v "Varh", i "Vard"],
    app "LblWr'5" [app "LblBGt" [v "Varp1", litInt "0"], v "Varp2", v "Varp1", v "Varp1", v "Varp2", app "LblVNone" [], field "paid" (v "Varp2") (field "unspent" (v "Varp1") nilF), variant "Utxo" "Available" nilL, v "Varh", i "Vard"]⟩

def r_utxo_0_1 : EmittedEq :=
  ⟨none, [field "paid" (v "Varo0") (field "unspent" (v "Varo1") nilF), v "Vars1", v "Varh", i "Vard"],
    stuck⟩

def r_utxo_0 : EqGroup := ⟨"LblR'Utxo'0", sortVal, [r_utxo_0_0, r_utxo_0_1]⟩

def wr_5_0 : EmittedEq :=
  ⟨some 20, [bool "true", v "Varu'paid", v "Varu'unspent", v "Varu'a", v "Varu'b", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    app "LblWr'4" [app "LblBEq" [v "Varu'b", litInt "0"], v "Varu'paid", v "Varu'unspent", v "Varu'a", v "Varu'b", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"]⟩

def wr_5_1 : EmittedEq :=
  ⟨some 20, [bool "false", v "Varu'paid", v "Varu'unspent", v "Varu'a", v "Varu'b", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    stuck⟩

def wr_5 : EqGroup := ⟨"LblWr'5", sortVal, [wr_5_0, wr_5_1]⟩

def wr_4_0 : EmittedEq :=
  ⟨some 20, [bool "true", v "Varu'paid", v "Varu'unspent", v "Varu'a", v "Varu'b", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    app "LblRf'3" [variant "Utxo" "Spent" nilL, co "3" (litInt "0"), co "3" (app "LblBAdd" [v "Varu'b", v "Varu'a"]), v "Varu'-23-ev", v "Varu'-23-tc"]⟩

def wr_4_1 : EmittedEq :=
  ⟨some 20, [bool "false", v "Varu'paid", v "Varu'unspent", v "Varu'a", v "Varu'b", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    stuck⟩

def wr_4 : EqGroup := ⟨"LblWr'4", sortVal, [wr_4_0, wr_4_1]⟩

def rf_3_0 : EmittedEq :=
  ⟨some 60, [v "Vara0", v "Vara1", v "Vara2", v "Varev", field "paid" (v "Varo0") (field "unspent" (v "Varo1") nilF)],
    ok (field "paid" (v "Vara2") (field "unspent" (v "Vara1") nilF)) (v "Vara0") (v "Varev")⟩

def rf_3 : EqGroup := ⟨"LblRf'3", sortVal, [rf_3_0]⟩

def emittedEqs : EmittedEqSet := [mstep "LblMStep'Utxo", r_utxo_0, wr_5, wr_4, rf_3, pickstep]

theorem r_utxo_0_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (p2 p1 h d : Pat) :
    M.op "LblR'Utxo'0" [fieldCons "paid" p2 (fieldCons "unspent" p1 fieldNil), valCtor "Utxo" "Available" listNil, h, d] =
      M.op "LblWr'5" [valBool (decide (number p1 > number (valInt 6 0))), p2, p1, p1, p2, ctor "LblVNone" [], fieldCons "paid" p2 (fieldCons "unspent" p1 fieldNil), valCtor "Utxo" "Available" listNil, h, d] := by
  exact sound.primary r_utxo_0 (by right; left) r_utxo_0_0 (by left)
    [fieldCons "paid" p2 (fieldCons "unspent" p1 fieldNil), valCtor "Utxo" "Available" listNil, h, d] rfl rfl

theorem r_utxo_0_1_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (o0 o1 s1 h d : Pat)
    (miss : ∀ old_p2 old_p1 old_h old_d : Pat, [fieldCons "paid" old_p2 (fieldCons "unspent" old_p1 fieldNil), valCtor "Utxo" "Available" listNil, old_h, old_d] ≠ [fieldCons "paid" o0 (fieldCons "unspent" o1 fieldNil), s1, h, d]) :
    M.op "LblR'Utxo'0" [fieldCons "paid" o0 (fieldCons "unspent" o1 fieldNil), s1, h, d] =
      stepStuck := by
  refine sound.use r_utxo_0 (by right; left) r_utxo_0_1 (by right; left)
    [fieldCons "paid" o0 (fieldCons "unspent" o1 fieldNil), s1, h, d] rfl ?_
  intro a ha lt
  simp only [r_utxo_0, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · intro η; exact miss (η (key "Varp2" "SortVal")) (η (key "Varp1" "SortVal")) (η (key "Varh" "SortVal")) (η (key "Vard" "SortInt"))
  · exact False.elim ((by decide : ¬ 200 < 200) lt)

theorem wr_5_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_paid u_unspent u_a u_b ev tc sc h d : Pat) :
    M.op "LblWr'5" [valBool true, u_paid, u_unspent, u_a, u_b, ev, tc, sc, h, d] =
      M.op "LblWr'4" [valBool (decide (number u_b = number (valInt 6 0))), u_paid, u_unspent, u_a, u_b, ev, tc, sc, h, d] := by
  exact sound.primary wr_5 (by right; right; left) wr_5_0 (by left)
    [valBool true, u_paid, u_unspent, u_a, u_b, ev, tc, sc, h, d] rfl rfl

theorem wr_5_1_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_paid u_unspent u_a u_b ev tc sc h d : Pat) :
    M.op "LblWr'5" [valBool false, u_paid, u_unspent, u_a, u_b, ev, tc, sc, h, d] =
      stepStuck := by
  exact sound.primary wr_5 (by right; right; left) wr_5_1 (by right; left)
    [valBool false, u_paid, u_unspent, u_a, u_b, ev, tc, sc, h, d] rfl rfl

theorem wr_4_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_paid u_unspent u_a u_b ev tc sc h d : Pat) :
    M.op "LblWr'4" [valBool true, u_paid, u_unspent, u_a, u_b, ev, tc, sc, h, d] =
      M.op "LblRf'3" [valCtor "Utxo" "Spent" listNil, coerceInt (valInt 6 0), coerceInt (add u_b u_a), ev, tc] := by
  exact sound.primary wr_4 (by right; right; right; left) wr_4_0 (by left)
    [valBool true, u_paid, u_unspent, u_a, u_b, ev, tc, sc, h, d] rfl rfl

theorem wr_4_1_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_paid u_unspent u_a u_b ev tc sc h d : Pat) :
    M.op "LblWr'4" [valBool false, u_paid, u_unspent, u_a, u_b, ev, tc, sc, h, d] =
      stepStuck := by
  exact sound.primary wr_4 (by right; right; right; left) wr_4_1 (by right; left)
    [valBool false, u_paid, u_unspent, u_a, u_b, ev, tc, sc, h, d] rfl rfl

theorem rf_3_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (a0 a1 a2 ev o0 o1 : Pat) :
    M.op "LblRf'3" [a0, a1, a2, ev, fieldCons "paid" o0 (fieldCons "unspent" o1 fieldNil)] =
      stepOk (fieldCons "paid" a2 (fieldCons "unspent" a1 fieldNil)) a0 ev := by
  exact sound.primary rf_3 (by right; right; right; right; left) rf_3_0 (by left)
    [a0, a1, a2, ev, fieldCons "paid" o0 (fieldCons "unspent" o1 fieldNil)] rfl rfl

theorem model_sound (ev : Evaluator) : EqSound (ev.model emittedEqs) emittedEqs := by
  intro g hg
  simp only [emittedEqs, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mstep_sound ev (ev.model [r_utxo_0, wr_5, wr_4, rf_3, pickstep]) rfl
  · intro e he
    simp only [r_utxo_0, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [wr_5, wr_4, rf_3, pickstep]) (r_utxo_0_0.inputs (ev.model emittedEqs) ρ) r_utxo_0.clauses = _
      unfold r_utxo_0
      exact (ev.hit rfl).trans rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [wr_5, wr_4, rf_3, pickstep]) (r_utxo_0_1.inputs (ev.model emittedEqs) ρ) r_utxo_0.clauses = _
      unfold r_utxo_0
      refine (ev.miss ?_).trans ?_
      · exact active r_utxo_0_0 (by left) (by decide)
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [wr_5, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [wr_4, rf_3, pickstep]) (wr_5_0.inputs (ev.model emittedEqs) ρ) wr_5.clauses = _
      unfold wr_5
      exact (ev.hit rfl).trans rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [wr_4, rf_3, pickstep]) (wr_5_1.inputs (ev.model emittedEqs) ρ) wr_5.clauses = _
      unfold wr_5
      refine (ev.miss ?_).trans ?_
      · intro η h
        exact bool_clash (List.cons.inj h).1
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [wr_4, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [rf_3, pickstep]) (wr_4_0.inputs (ev.model emittedEqs) ρ) wr_4.clauses = _
      unfold wr_4
      exact (ev.hit rfl).trans rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [rf_3, pickstep]) (wr_4_1.inputs (ev.model emittedEqs) ρ) wr_4.clauses = _
      unfold wr_4
      refine (ev.miss ?_).trans ?_
      · intro η h
        exact bool_clash (List.cons.inj h).1
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [rf_3, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [pickstep]) (rf_3_0.inputs (ev.model emittedEqs) ρ) rf_3.clauses = _
      unfold rf_3
      exact (ev.hit rfl).trans rfl
  · exact pickstep_sound ev (ev.model []) rfl

theorem term_sound : EqSound (termModel emittedEqs) emittedEqs := model_sound _

end KayoBridge.GeneralSimExamples.Utxo
