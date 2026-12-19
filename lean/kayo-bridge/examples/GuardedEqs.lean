import KayoBridge.EqDispatch

namespace KayoBridge.GeneralSimExamples.Guarded
open KoreLean EqTerm KoreModel

set_option maxHeartbeats 1000000

def r_guarded_1_0 : EmittedEq :=
  ⟨some 20, [field "done" (bool "false") (field "x" (v "Varp8") nilF), v "Varp7", v "Varh", i "Vard"],
    app "LblWr'11" [app "LblBLe" [v "Varp8", litInt "50"], bool "false", v "Varp8", v "Varp8", app "LblVNone" [], field "done" (bool "false") (field "x" (v "Varp8") nilF), v "Varp7", v "Varh", i "Vard"]⟩

def r_guarded_1_1 : EmittedEq :=
  ⟨none, [field "done" (v "Varo0") (field "x" (v "Varo1") nilF), v "Vars1", v "Varh", i "Vard"],
    stuck⟩

def r_guarded_1 : EqGroup := ⟨"LblR'Guarded'1", sortVal, [r_guarded_1_0, r_guarded_1_1]⟩

def wr_11_0 : EmittedEq :=
  ⟨some 20, [bool "true", v "Varu'done", v "Varu'x", v "Varu'v", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    app "LblWe'10" [variant "Ev" "Committed" nilL, v "Varu'done", v "Varu'x", v "Varu'v", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"]⟩

def wr_11_1 : EmittedEq :=
  ⟨some 20, [bool "false", v "Varu'done", v "Varu'x", v "Varu'v", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    stuck⟩

def wr_11 : EqGroup := ⟨"LblWr'11", sortVal, [wr_11_0, wr_11_1]⟩

def we_10_0 : EmittedEq :=
  ⟨some 20, [v "Varv", v "Varu'done", v "Varu'x", v "Varu'v", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    app "LblRf'9" [v "Varu'-23-sc", co "3" (app "LblBAdd" [v "Varu'v", litInt "1"]), bool "true", app "LblVSome" [v "Varv"], v "Varu'-23-tc"]⟩

def we_10 : EqGroup := ⟨"LblWe'10", sortVal, [we_10_0]⟩

def rf_9_0 : EmittedEq :=
  ⟨some 60, [v "Vara0", v "Vara1", v "Vara2", v "Varev", field "done" (v "Varo0") (field "x" (v "Varo1") nilF)],
    ok (field "done" (v "Vara2") (field "x" (v "Vara1") nilF)) (v "Vara0") (v "Varev")⟩

def rf_9 : EqGroup := ⟨"LblRf'9", sortVal, [rf_9_0]⟩

def r_guarded_0_0 : EmittedEq :=
  ⟨some 20, [field "done" (bool "false") (field "x" (v "Varp2") nilF), v "Varp1", v "Varh", i "Vard"],
    app "LblWe'5" [variant "Ev" "Leaked" nilL, bool "false", v "Varp2", v "Varp2", app "LblVNone" [], field "done" (bool "false") (field "x" (v "Varp2") nilF), v "Varp1", v "Varh", i "Vard"]⟩

def r_guarded_0_1 : EmittedEq :=
  ⟨none, [field "done" (v "Varo0") (field "x" (v "Varo1") nilF), v "Vars1", v "Varh", i "Vard"],
    stuck⟩

def r_guarded_0 : EqGroup := ⟨"LblR'Guarded'0", sortVal, [r_guarded_0_0, r_guarded_0_1]⟩

def we_5_0 : EmittedEq :=
  ⟨some 20, [v "Varv", v "Varu'done", v "Varu'x", v "Varu'v", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    app "LblWr'4" [app "LblBGt" [v "Varu'v", litInt "50"], v "Varu'done", v "Varu'x", v "Varu'v", app "LblVSome" [v "Varv"], v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"]⟩

def we_5 : EqGroup := ⟨"LblWe'5", sortVal, [we_5_0]⟩

def wr_4_0 : EmittedEq :=
  ⟨some 20, [bool "true", v "Varu'done", v "Varu'x", v "Varu'v", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    app "LblRf'3" [v "Varu'-23-sc", co "3" (app "LblBAdd" [v "Varu'v", litInt "100"]), bool "true", v "Varu'-23-ev", v "Varu'-23-tc"]⟩

def wr_4_1 : EmittedEq :=
  ⟨some 20, [bool "false", v "Varu'done", v "Varu'x", v "Varu'v", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    stuck⟩

def wr_4 : EqGroup := ⟨"LblWr'4", sortVal, [wr_4_0, wr_4_1]⟩

def rf_3_0 : EmittedEq :=
  ⟨some 14, [v "Vara0", abr (app "LblRefused" [sVar "Varc"]), v "Vara2", v "Varev", v "Vartc"],
    abr (app "LblRefused" [sVar "Varc"])⟩

def rf_3_1 : EmittedEq :=
  ⟨some 60, [v "Vara0", v "Vara1", v "Vara2", v "Varev", field "done" (v "Varo0") (field "x" (v "Varo1") nilF)],
    ok (field "done" (v "Vara2") (field "x" (v "Vara1") nilF)) (v "Vara0") (v "Varev")⟩

def rf_3 : EqGroup := ⟨"LblRf'3", sortVal, [rf_3_0, rf_3_1]⟩

def emittedEqs : EmittedEqSet := [mstep "LblMStep'Guarded", r_guarded_1, wr_11, we_10, rf_9, r_guarded_0, we_5, wr_4, rf_3, pickstep]

theorem r_guarded_1_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (p8 p7 h d : Pat) :
    M.op "LblR'Guarded'1" [fieldCons "done" (valBool false) (fieldCons "x" p8 fieldNil), p7, h, d] =
      M.op "LblWr'11" [valBool (decide (number p8 ≤ number (valInt 6 50))), valBool false, p8, p8, ctor "LblVNone" [], fieldCons "done" (valBool false) (fieldCons "x" p8 fieldNil), p7, h, d] := by
  exact sound.primary r_guarded_1 (by right; left) r_guarded_1_0 (by left)
    [fieldCons "done" (valBool false) (fieldCons "x" p8 fieldNil), p7, h, d] rfl rfl

theorem r_guarded_1_1_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (o0 o1 s1 h d : Pat)
    (miss : ∀ old_p8 old_p7 old_h old_d : Pat, [fieldCons "done" (valBool false) (fieldCons "x" old_p8 fieldNil), old_p7, old_h, old_d] ≠ [fieldCons "done" o0 (fieldCons "x" o1 fieldNil), s1, h, d]) :
    M.op "LblR'Guarded'1" [fieldCons "done" o0 (fieldCons "x" o1 fieldNil), s1, h, d] =
      stepStuck := by
  refine sound.use r_guarded_1 (by right; left) r_guarded_1_1 (by right; left)
    [fieldCons "done" o0 (fieldCons "x" o1 fieldNil), s1, h, d] rfl ?_
  intro a ha lt
  simp only [r_guarded_1, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · intro η; exact miss (η (key "Varp8" "SortVal")) (η (key "Varp7" "SortVal")) (η (key "Varh" "SortVal")) (η (key "Vard" "SortInt"))
  · exact False.elim ((by decide : ¬ 200 < 200) lt)

theorem wr_11_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_done u_x u_v ev tc sc h d : Pat) :
    M.op "LblWr'11" [valBool true, u_done, u_x, u_v, ev, tc, sc, h, d] =
      M.op "LblWe'10" [valCtor "Ev" "Committed" listNil, u_done, u_x, u_v, ev, tc, sc, h, d] := by
  exact sound.primary wr_11 (by right; right; left) wr_11_0 (by left)
    [valBool true, u_done, u_x, u_v, ev, tc, sc, h, d] rfl rfl

theorem wr_11_1_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_done u_x u_v ev tc sc h d : Pat) :
    M.op "LblWr'11" [valBool false, u_done, u_x, u_v, ev, tc, sc, h, d] =
      stepStuck := by
  exact sound.primary wr_11 (by right; right; left) wr_11_1 (by right; left)
    [valBool false, u_done, u_x, u_v, ev, tc, sc, h, d] rfl rfl

theorem we_10_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (v u_done u_x u_v ev tc sc h d : Pat) :
    M.op "LblWe'10" [v, u_done, u_x, u_v, ev, tc, sc, h, d] =
      M.op "LblRf'9" [sc, coerceInt (add u_v (valInt 6 1)), valBool true, ctor "LblVSome" [v], tc] := by
  exact sound.primary we_10 (by right; right; right; left) we_10_0 (by left)
    [v, u_done, u_x, u_v, ev, tc, sc, h, d] rfl rfl

theorem rf_9_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (a0 a1 a2 ev o0 o1 : Pat) :
    M.op "LblRf'9" [a0, a1, a2, ev, fieldCons "done" o0 (fieldCons "x" o1 fieldNil)] =
      stepOk (fieldCons "done" a2 (fieldCons "x" a1 fieldNil)) a0 ev := by
  exact sound.primary rf_9 (by right; right; right; right; left) rf_9_0 (by left)
    [a0, a1, a2, ev, fieldCons "done" o0 (fieldCons "x" o1 fieldNil)] rfl rfl

theorem r_guarded_0_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (p2 p1 h d : Pat) :
    M.op "LblR'Guarded'0" [fieldCons "done" (valBool false) (fieldCons "x" p2 fieldNil), p1, h, d] =
      M.op "LblWe'5" [valCtor "Ev" "Leaked" listNil, valBool false, p2, p2, ctor "LblVNone" [], fieldCons "done" (valBool false) (fieldCons "x" p2 fieldNil), p1, h, d] := by
  exact sound.primary r_guarded_0 (by right; right; right; right; right; left) r_guarded_0_0 (by left)
    [fieldCons "done" (valBool false) (fieldCons "x" p2 fieldNil), p1, h, d] rfl rfl

theorem r_guarded_0_1_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (o0 o1 s1 h d : Pat)
    (miss : ∀ old_p2 old_p1 old_h old_d : Pat, [fieldCons "done" (valBool false) (fieldCons "x" old_p2 fieldNil), old_p1, old_h, old_d] ≠ [fieldCons "done" o0 (fieldCons "x" o1 fieldNil), s1, h, d]) :
    M.op "LblR'Guarded'0" [fieldCons "done" o0 (fieldCons "x" o1 fieldNil), s1, h, d] =
      stepStuck := by
  refine sound.use r_guarded_0 (by right; right; right; right; right; left) r_guarded_0_1 (by right; left)
    [fieldCons "done" o0 (fieldCons "x" o1 fieldNil), s1, h, d] rfl ?_
  intro a ha lt
  simp only [r_guarded_0, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · intro η; exact miss (η (key "Varp2" "SortVal")) (η (key "Varp1" "SortVal")) (η (key "Varh" "SortVal")) (η (key "Vard" "SortInt"))
  · exact False.elim ((by decide : ¬ 200 < 200) lt)

theorem we_5_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (v u_done u_x u_v ev tc sc h d : Pat) :
    M.op "LblWe'5" [v, u_done, u_x, u_v, ev, tc, sc, h, d] =
      M.op "LblWr'4" [valBool (decide (number u_v > number (valInt 6 50))), u_done, u_x, u_v, ctor "LblVSome" [v], tc, sc, h, d] := by
  exact sound.primary we_5 (by right; right; right; right; right; right; left) we_5_0 (by left)
    [v, u_done, u_x, u_v, ev, tc, sc, h, d] rfl rfl

theorem wr_4_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_done u_x u_v ev tc sc h d : Pat) :
    M.op "LblWr'4" [valBool true, u_done, u_x, u_v, ev, tc, sc, h, d] =
      M.op "LblRf'3" [sc, coerceInt (add u_v (valInt 6 100)), valBool true, ev, tc] := by
  exact sound.primary wr_4 (by right; right; right; right; right; right; right; left) wr_4_0 (by left)
    [valBool true, u_done, u_x, u_v, ev, tc, sc, h, d] rfl rfl

theorem wr_4_1_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_done u_x u_v ev tc sc h d : Pat) :
    M.op "LblWr'4" [valBool false, u_done, u_x, u_v, ev, tc, sc, h, d] =
      stepStuck := by
  exact sound.primary wr_4 (by right; right; right; right; right; right; right; left) wr_4_1 (by right; left)
    [valBool false, u_done, u_x, u_v, ev, tc, sc, h, d] rfl rfl

theorem rf_3_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (a0 c a2 ev tc : Pat) :
    M.op "LblRf'3" [a0, abort (ctor "LblRefused" [c]), a2, ev, tc] =
      abort (ctor "LblRefused" [c]) := by
  exact sound.primary rf_3 (by right; right; right; right; right; right; right; right; left) rf_3_0 (by left)
    [a0, abort (ctor "LblRefused" [c]), a2, ev, tc] rfl rfl

theorem rf_3_1_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (a0 a1 a2 ev o0 o1 : Pat)
    (miss : ∀ old_a0 old_c old_a2 old_ev old_tc : Pat, [old_a0, abort (ctor "LblRefused" [old_c]), old_a2, old_ev, old_tc] ≠ [a0, a1, a2, ev, fieldCons "done" o0 (fieldCons "x" o1 fieldNil)]) :
    M.op "LblRf'3" [a0, a1, a2, ev, fieldCons "done" o0 (fieldCons "x" o1 fieldNil)] =
      stepOk (fieldCons "done" a2 (fieldCons "x" a1 fieldNil)) a0 ev := by
  refine sound.use rf_3 (by right; right; right; right; right; right; right; right; left) rf_3_1 (by right; left)
    [a0, a1, a2, ev, fieldCons "done" o0 (fieldCons "x" o1 fieldNil)] rfl ?_
  intro a ha lt
  simp only [rf_3, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · intro η; exact miss (η (key "Vara0" "SortVal")) (η (key "Varc" "SortString")) (η (key "Vara2" "SortVal")) (η (key "Varev" "SortVal")) (η (key "Vartc" "SortVal"))
  · exact False.elim ((by decide : ¬ 60 < 60) lt)

theorem model_sound (ev : Evaluator) : EqSound (ev.model emittedEqs) emittedEqs := by
  intro g hg
  simp only [emittedEqs, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mstep_sound ev (ev.model [r_guarded_1, wr_11, we_10, rf_9, r_guarded_0, we_5, wr_4, rf_3, pickstep]) rfl
  · intro e he
    simp only [r_guarded_1, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [wr_11, we_10, rf_9, r_guarded_0, we_5, wr_4, rf_3, pickstep]) (r_guarded_1_0.inputs (ev.model emittedEqs) ρ) r_guarded_1.clauses = _
      unfold r_guarded_1
      exact (ev.hit rfl).trans rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [wr_11, we_10, rf_9, r_guarded_0, we_5, wr_4, rf_3, pickstep]) (r_guarded_1_1.inputs (ev.model emittedEqs) ρ) r_guarded_1.clauses = _
      unfold r_guarded_1
      refine (ev.miss ?_).trans ?_
      · exact active r_guarded_1_0 (by left) (by decide)
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [wr_11, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [we_10, rf_9, r_guarded_0, we_5, wr_4, rf_3, pickstep]) (wr_11_0.inputs (ev.model emittedEqs) ρ) wr_11.clauses = _
      unfold wr_11
      exact (ev.hit rfl).trans rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [we_10, rf_9, r_guarded_0, we_5, wr_4, rf_3, pickstep]) (wr_11_1.inputs (ev.model emittedEqs) ρ) wr_11.clauses = _
      unfold wr_11
      refine (ev.miss ?_).trans ?_
      · intro η h
        exact bool_clash (List.cons.inj h).1
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [we_10, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [rf_9, r_guarded_0, we_5, wr_4, rf_3, pickstep]) (we_10_0.inputs (ev.model emittedEqs) ρ) we_10.clauses = _
      unfold we_10
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [rf_9, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [r_guarded_0, we_5, wr_4, rf_3, pickstep]) (rf_9_0.inputs (ev.model emittedEqs) ρ) rf_9.clauses = _
      unfold rf_9
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [r_guarded_0, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [we_5, wr_4, rf_3, pickstep]) (r_guarded_0_0.inputs (ev.model emittedEqs) ρ) r_guarded_0.clauses = _
      unfold r_guarded_0
      exact (ev.hit rfl).trans rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [we_5, wr_4, rf_3, pickstep]) (r_guarded_0_1.inputs (ev.model emittedEqs) ρ) r_guarded_0.clauses = _
      unfold r_guarded_0
      refine (ev.miss ?_).trans ?_
      · exact active r_guarded_0_0 (by left) (by decide)
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [we_5, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [wr_4, rf_3, pickstep]) (we_5_0.inputs (ev.model emittedEqs) ρ) we_5.clauses = _
      unfold we_5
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
    rcases he with rfl | rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [pickstep]) (rf_3_0.inputs (ev.model emittedEqs) ρ) rf_3.clauses = _
      unfold rf_3
      exact (ev.hit rfl).trans rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [pickstep]) (rf_3_1.inputs (ev.model emittedEqs) ρ) rf_3.clauses = _
      unfold rf_3
      refine (ev.miss ?_).trans ?_
      · exact active rf_3_0 (by left) (by decide)
      exact (ev.hit rfl).trans rfl
  · exact pickstep_sound ev (ev.model []) rfl

theorem term_sound : EqSound (termModel emittedEqs) emittedEqs := model_sound _

end KayoBridge.GeneralSimExamples.Guarded
