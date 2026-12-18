import KayoBridge.EqDispatch

namespace KayoBridge.GeneralSimExamples.DisjointStepper
open KoreLean EqTerm KoreModel

set_option maxHeartbeats 1000000

def r_disjointstepper_1_0 : EmittedEq :=
  ⟨some 20, [field "fuel" (v "Varp12") (field "x" (v "Varp10") (field "y" (v "Varp11") nilF)), v "Varp9", v "Varh", i "Vard"],
    app "LblWr'15" [app "LblBGt" [v "Varp12", litInt "0"], v "Varp12", v "Varp10", v "Varp11", v "Varp10", v "Varp11", v "Varp12", app "LblVNone" [], field "fuel" (v "Varp12") (field "x" (v "Varp10") (field "y" (v "Varp11") nilF)), v "Varp9", v "Varh", i "Vard"]⟩

def r_disjointstepper_1 : EqGroup := ⟨"LblR'DisjointStepper'1", sortVal, [r_disjointstepper_1_0]⟩

def wr_15_0 : EmittedEq :=
  ⟨some 20, [bool "true", v "Varu'fuel", v "Varu'x", v "Varu'y", v "Varu'a", v "Varu'b", v "Varu'f", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    app "LblWr'14" [app "LblBLt" [v "Varu'a", v "Varu'b"], v "Varu'fuel", v "Varu'x", v "Varu'y", v "Varu'a", v "Varu'b", v "Varu'f", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"]⟩

def wr_15_1 : EmittedEq :=
  ⟨some 20, [bool "false", v "Varu'fuel", v "Varu'x", v "Varu'y", v "Varu'a", v "Varu'b", v "Varu'f", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    stuck⟩

def wr_15 : EqGroup := ⟨"LblWr'15", sortVal, [wr_15_0, wr_15_1]⟩

def wr_14_0 : EmittedEq :=
  ⟨some 20, [bool "true", v "Varu'fuel", v "Varu'x", v "Varu'y", v "Varu'a", v "Varu'b", v "Varu'f", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    app "LblRf'13" [v "Varu'-23-sc", co "3" (app "LblBAdd" [v "Varu'a", litInt "1"]), co "3" (app "LblBSub" [v "Varu'b", litInt "1"]), co "3" (app "LblBSub" [v "Varu'f", litInt "1"]), v "Varu'-23-ev", v "Varu'-23-tc"]⟩

def wr_14_1 : EmittedEq :=
  ⟨some 20, [bool "false", v "Varu'fuel", v "Varu'x", v "Varu'y", v "Varu'a", v "Varu'b", v "Varu'f", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    stuck⟩

def wr_14 : EqGroup := ⟨"LblWr'14", sortVal, [wr_14_0, wr_14_1]⟩

def rf_13_0 : EmittedEq :=
  ⟨some 60, [v "Vara0", v "Vara1", v "Vara2", v "Vara3", v "Varev", field "fuel" (v "Varo0") (field "x" (v "Varo1") (field "y" (v "Varo2") nilF))],
    ok (field "fuel" (v "Vara3") (field "x" (v "Vara1") (field "y" (v "Vara2") nilF))) (v "Vara0") (v "Varev")⟩

def rf_13 : EqGroup := ⟨"LblRf'13", sortVal, [rf_13_0]⟩

def r_disjointstepper_0_0 : EmittedEq :=
  ⟨some 20, [field "fuel" (v "Varp4") (field "x" (v "Varp2") (field "y" (v "Varp3") nilF)), v "Varp1", v "Varh", i "Vard"],
    app "LblWr'7" [app "LblBGt" [v "Varp4", litInt "0"], v "Varp4", v "Varp2", v "Varp3", v "Varp2", v "Varp3", v "Varp4", app "LblVNone" [], field "fuel" (v "Varp4") (field "x" (v "Varp2") (field "y" (v "Varp3") nilF)), v "Varp1", v "Varh", i "Vard"]⟩

def r_disjointstepper_0 : EqGroup := ⟨"LblR'DisjointStepper'0", sortVal, [r_disjointstepper_0_0]⟩

def wr_7_0 : EmittedEq :=
  ⟨some 20, [bool "true", v "Varu'fuel", v "Varu'x", v "Varu'y", v "Varu'a", v "Varu'b", v "Varu'f", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    app "LblWr'6" [app "LblBGt" [v "Varu'a", v "Varu'b"], v "Varu'fuel", v "Varu'x", v "Varu'y", v "Varu'a", v "Varu'b", v "Varu'f", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"]⟩

def wr_7_1 : EmittedEq :=
  ⟨some 20, [bool "false", v "Varu'fuel", v "Varu'x", v "Varu'y", v "Varu'a", v "Varu'b", v "Varu'f", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    stuck⟩

def wr_7 : EqGroup := ⟨"LblWr'7", sortVal, [wr_7_0, wr_7_1]⟩

def wr_6_0 : EmittedEq :=
  ⟨some 20, [bool "true", v "Varu'fuel", v "Varu'x", v "Varu'y", v "Varu'a", v "Varu'b", v "Varu'f", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    app "LblRf'5" [v "Varu'-23-sc", co "3" (app "LblBSub" [v "Varu'a", litInt "1"]), co "3" (app "LblBAdd" [v "Varu'b", litInt "1"]), co "3" (app "LblBSub" [v "Varu'f", litInt "1"]), v "Varu'-23-ev", v "Varu'-23-tc"]⟩

def wr_6_1 : EmittedEq :=
  ⟨some 20, [bool "false", v "Varu'fuel", v "Varu'x", v "Varu'y", v "Varu'a", v "Varu'b", v "Varu'f", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    stuck⟩

def wr_6 : EqGroup := ⟨"LblWr'6", sortVal, [wr_6_0, wr_6_1]⟩

def rf_5_0 : EmittedEq :=
  ⟨some 60, [v "Vara0", v "Vara1", v "Vara2", v "Vara3", v "Varev", field "fuel" (v "Varo0") (field "x" (v "Varo1") (field "y" (v "Varo2") nilF))],
    ok (field "fuel" (v "Vara3") (field "x" (v "Vara1") (field "y" (v "Vara2") nilF))) (v "Vara0") (v "Varev")⟩

def rf_5 : EqGroup := ⟨"LblRf'5", sortVal, [rf_5_0]⟩

def emittedEqs : EmittedEqSet := [mstep "LblMStep'DisjointStepper", r_disjointstepper_1, wr_15, wr_14, rf_13, r_disjointstepper_0, wr_7, wr_6, rf_5, pickstep]

theorem r_disjointstepper_1_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (p12 p10 p11 p9 h d : Pat) :
    M.op "LblR'DisjointStepper'1" [fieldCons "fuel" p12 (fieldCons "x" p10 (fieldCons "y" p11 fieldNil)), p9, h, d] =
      M.op "LblWr'15" [valBool (decide (number p12 > number (valInt 6 0))), p12, p10, p11, p10, p11, p12, ctor "LblVNone" [], fieldCons "fuel" p12 (fieldCons "x" p10 (fieldCons "y" p11 fieldNil)), p9, h, d] := by
  exact sound.primary r_disjointstepper_1 (by right; left) r_disjointstepper_1_0 (by left)
    [fieldCons "fuel" p12 (fieldCons "x" p10 (fieldCons "y" p11 fieldNil)), p9, h, d] rfl rfl

theorem wr_15_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_fuel u_x u_y u_a u_b u_f ev tc sc h d : Pat) :
    M.op "LblWr'15" [valBool true, u_fuel, u_x, u_y, u_a, u_b, u_f, ev, tc, sc, h, d] =
      M.op "LblWr'14" [valBool (decide (number u_a < number u_b)), u_fuel, u_x, u_y, u_a, u_b, u_f, ev, tc, sc, h, d] := by
  exact sound.primary wr_15 (by right; right; left) wr_15_0 (by left)
    [valBool true, u_fuel, u_x, u_y, u_a, u_b, u_f, ev, tc, sc, h, d] rfl rfl

theorem wr_15_1_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_fuel u_x u_y u_a u_b u_f ev tc sc h d : Pat) :
    M.op "LblWr'15" [valBool false, u_fuel, u_x, u_y, u_a, u_b, u_f, ev, tc, sc, h, d] =
      stepStuck := by
  exact sound.primary wr_15 (by right; right; left) wr_15_1 (by right; left)
    [valBool false, u_fuel, u_x, u_y, u_a, u_b, u_f, ev, tc, sc, h, d] rfl rfl

theorem wr_14_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_fuel u_x u_y u_a u_b u_f ev tc sc h d : Pat) :
    M.op "LblWr'14" [valBool true, u_fuel, u_x, u_y, u_a, u_b, u_f, ev, tc, sc, h, d] =
      M.op "LblRf'13" [sc, coerceInt (add u_a (valInt 6 1)), coerceInt (valInt 3 (number u_b - number (valInt 6 1) : Nat)), coerceInt (valInt 3 (number u_f - number (valInt 6 1) : Nat)), ev, tc] := by
  exact sound.primary wr_14 (by right; right; right; left) wr_14_0 (by left)
    [valBool true, u_fuel, u_x, u_y, u_a, u_b, u_f, ev, tc, sc, h, d] rfl rfl

theorem wr_14_1_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_fuel u_x u_y u_a u_b u_f ev tc sc h d : Pat) :
    M.op "LblWr'14" [valBool false, u_fuel, u_x, u_y, u_a, u_b, u_f, ev, tc, sc, h, d] =
      stepStuck := by
  exact sound.primary wr_14 (by right; right; right; left) wr_14_1 (by right; left)
    [valBool false, u_fuel, u_x, u_y, u_a, u_b, u_f, ev, tc, sc, h, d] rfl rfl

theorem rf_13_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (a0 a1 a2 a3 ev o0 o1 o2 : Pat) :
    M.op "LblRf'13" [a0, a1, a2, a3, ev, fieldCons "fuel" o0 (fieldCons "x" o1 (fieldCons "y" o2 fieldNil))] =
      stepOk (fieldCons "fuel" a3 (fieldCons "x" a1 (fieldCons "y" a2 fieldNil))) a0 ev := by
  exact sound.primary rf_13 (by right; right; right; right; left) rf_13_0 (by left)
    [a0, a1, a2, a3, ev, fieldCons "fuel" o0 (fieldCons "x" o1 (fieldCons "y" o2 fieldNil))] rfl rfl

theorem r_disjointstepper_0_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (p4 p2 p3 p1 h d : Pat) :
    M.op "LblR'DisjointStepper'0" [fieldCons "fuel" p4 (fieldCons "x" p2 (fieldCons "y" p3 fieldNil)), p1, h, d] =
      M.op "LblWr'7" [valBool (decide (number p4 > number (valInt 6 0))), p4, p2, p3, p2, p3, p4, ctor "LblVNone" [], fieldCons "fuel" p4 (fieldCons "x" p2 (fieldCons "y" p3 fieldNil)), p1, h, d] := by
  exact sound.primary r_disjointstepper_0 (by right; right; right; right; right; left) r_disjointstepper_0_0 (by left)
    [fieldCons "fuel" p4 (fieldCons "x" p2 (fieldCons "y" p3 fieldNil)), p1, h, d] rfl rfl

theorem wr_7_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_fuel u_x u_y u_a u_b u_f ev tc sc h d : Pat) :
    M.op "LblWr'7" [valBool true, u_fuel, u_x, u_y, u_a, u_b, u_f, ev, tc, sc, h, d] =
      M.op "LblWr'6" [valBool (decide (number u_a > number u_b)), u_fuel, u_x, u_y, u_a, u_b, u_f, ev, tc, sc, h, d] := by
  exact sound.primary wr_7 (by right; right; right; right; right; right; left) wr_7_0 (by left)
    [valBool true, u_fuel, u_x, u_y, u_a, u_b, u_f, ev, tc, sc, h, d] rfl rfl

theorem wr_7_1_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_fuel u_x u_y u_a u_b u_f ev tc sc h d : Pat) :
    M.op "LblWr'7" [valBool false, u_fuel, u_x, u_y, u_a, u_b, u_f, ev, tc, sc, h, d] =
      stepStuck := by
  exact sound.primary wr_7 (by right; right; right; right; right; right; left) wr_7_1 (by right; left)
    [valBool false, u_fuel, u_x, u_y, u_a, u_b, u_f, ev, tc, sc, h, d] rfl rfl

theorem wr_6_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_fuel u_x u_y u_a u_b u_f ev tc sc h d : Pat) :
    M.op "LblWr'6" [valBool true, u_fuel, u_x, u_y, u_a, u_b, u_f, ev, tc, sc, h, d] =
      M.op "LblRf'5" [sc, coerceInt (valInt 3 (number u_a - number (valInt 6 1) : Nat)), coerceInt (add u_b (valInt 6 1)), coerceInt (valInt 3 (number u_f - number (valInt 6 1) : Nat)), ev, tc] := by
  exact sound.primary wr_6 (by right; right; right; right; right; right; right; left) wr_6_0 (by left)
    [valBool true, u_fuel, u_x, u_y, u_a, u_b, u_f, ev, tc, sc, h, d] rfl rfl

theorem wr_6_1_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_fuel u_x u_y u_a u_b u_f ev tc sc h d : Pat) :
    M.op "LblWr'6" [valBool false, u_fuel, u_x, u_y, u_a, u_b, u_f, ev, tc, sc, h, d] =
      stepStuck := by
  exact sound.primary wr_6 (by right; right; right; right; right; right; right; left) wr_6_1 (by right; left)
    [valBool false, u_fuel, u_x, u_y, u_a, u_b, u_f, ev, tc, sc, h, d] rfl rfl

theorem rf_5_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (a0 a1 a2 a3 ev o0 o1 o2 : Pat) :
    M.op "LblRf'5" [a0, a1, a2, a3, ev, fieldCons "fuel" o0 (fieldCons "x" o1 (fieldCons "y" o2 fieldNil))] =
      stepOk (fieldCons "fuel" a3 (fieldCons "x" a1 (fieldCons "y" a2 fieldNil))) a0 ev := by
  exact sound.primary rf_5 (by right; right; right; right; right; right; right; right; left) rf_5_0 (by left)
    [a0, a1, a2, a3, ev, fieldCons "fuel" o0 (fieldCons "x" o1 (fieldCons "y" o2 fieldNil))] rfl rfl

theorem model_sound (ev : Evaluator) : EqSound (ev.model emittedEqs) emittedEqs := by
  intro g hg
  simp only [emittedEqs, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mstep_sound ev (ev.model [r_disjointstepper_1, wr_15, wr_14, rf_13, r_disjointstepper_0, wr_7, wr_6, rf_5, pickstep]) rfl
  · intro e he
    simp only [r_disjointstepper_1, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [wr_15, wr_14, rf_13, r_disjointstepper_0, wr_7, wr_6, rf_5, pickstep]) (r_disjointstepper_1_0.inputs (ev.model emittedEqs) ρ) r_disjointstepper_1.clauses = _
      unfold r_disjointstepper_1
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [wr_15, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [wr_14, rf_13, r_disjointstepper_0, wr_7, wr_6, rf_5, pickstep]) (wr_15_0.inputs (ev.model emittedEqs) ρ) wr_15.clauses = _
      unfold wr_15
      exact (ev.hit rfl).trans rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [wr_14, rf_13, r_disjointstepper_0, wr_7, wr_6, rf_5, pickstep]) (wr_15_1.inputs (ev.model emittedEqs) ρ) wr_15.clauses = _
      unfold wr_15
      refine (ev.miss ?_).trans ?_
      · intro η h
        exact bool_clash (List.cons.inj h).1
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [wr_14, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [rf_13, r_disjointstepper_0, wr_7, wr_6, rf_5, pickstep]) (wr_14_0.inputs (ev.model emittedEqs) ρ) wr_14.clauses = _
      unfold wr_14
      exact (ev.hit rfl).trans rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [rf_13, r_disjointstepper_0, wr_7, wr_6, rf_5, pickstep]) (wr_14_1.inputs (ev.model emittedEqs) ρ) wr_14.clauses = _
      unfold wr_14
      refine (ev.miss ?_).trans ?_
      · intro η h
        exact bool_clash (List.cons.inj h).1
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [rf_13, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [r_disjointstepper_0, wr_7, wr_6, rf_5, pickstep]) (rf_13_0.inputs (ev.model emittedEqs) ρ) rf_13.clauses = _
      unfold rf_13
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [r_disjointstepper_0, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [wr_7, wr_6, rf_5, pickstep]) (r_disjointstepper_0_0.inputs (ev.model emittedEqs) ρ) r_disjointstepper_0.clauses = _
      unfold r_disjointstepper_0
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [wr_7, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [wr_6, rf_5, pickstep]) (wr_7_0.inputs (ev.model emittedEqs) ρ) wr_7.clauses = _
      unfold wr_7
      exact (ev.hit rfl).trans rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [wr_6, rf_5, pickstep]) (wr_7_1.inputs (ev.model emittedEqs) ρ) wr_7.clauses = _
      unfold wr_7
      refine (ev.miss ?_).trans ?_
      · intro η h
        exact bool_clash (List.cons.inj h).1
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [wr_6, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [rf_5, pickstep]) (wr_6_0.inputs (ev.model emittedEqs) ρ) wr_6.clauses = _
      unfold wr_6
      exact (ev.hit rfl).trans rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [rf_5, pickstep]) (wr_6_1.inputs (ev.model emittedEqs) ρ) wr_6.clauses = _
      unfold wr_6
      refine (ev.miss ?_).trans ?_
      · intro η h
        exact bool_clash (List.cons.inj h).1
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [rf_5, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [pickstep]) (rf_5_0.inputs (ev.model emittedEqs) ρ) rf_5.clauses = _
      unfold rf_5
      exact (ev.hit rfl).trans rfl
  · exact pickstep_sound ev (ev.model []) rfl

theorem term_sound : EqSound (termModel emittedEqs) emittedEqs := model_sound _

end KayoBridge.GeneralSimExamples.DisjointStepper
