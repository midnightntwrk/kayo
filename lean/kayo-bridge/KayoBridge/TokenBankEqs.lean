import KayoBridge.EqDispatch

namespace KayoBridge.GeneralSimExamples.TokenBank
open KoreLean EqTerm KoreModel

set_option maxHeartbeats 1000000

def r_tokenbank_0_0 : EmittedEq :=
  ⟨some 20, [field "alice" (v "Varp2") (field "bob" (v "Varp3") (field "gas" (v "Varp4") nilF)), v "Varp1", v "Varh", i "Vard"],
    app "LblWr'7" [app "LblBGt" [v "Varp2", litInt "0"], v "Varp2", v "Varp3", v "Varp4", v "Varp2", v "Varp3", v "Varp4", app "LblVNone" [], field "alice" (v "Varp2") (field "bob" (v "Varp3") (field "gas" (v "Varp4") nilF)), v "Varp1", v "Varh", i "Vard"]⟩

def r_tokenbank_0 : EqGroup := ⟨"LblR'TokenBank'0", sortVal, [r_tokenbank_0_0]⟩

def wr_7_0 : EmittedEq :=
  ⟨some 20, [bool "true", v "Varu'alice", v "Varu'bob", v "Varu'gas", v "Varu'a", v "Varu'b", v "Varu'g", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    app "LblWr'6" [app "LblBGe" [v "Varu'g", litInt "2"], v "Varu'alice", v "Varu'bob", v "Varu'gas", v "Varu'a", v "Varu'b", v "Varu'g", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"]⟩

def wr_7_1 : EmittedEq :=
  ⟨some 20, [bool "false", v "Varu'alice", v "Varu'bob", v "Varu'gas", v "Varu'a", v "Varu'b", v "Varu'g", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    stuck⟩

def wr_7 : EqGroup := ⟨"LblWr'7", sortVal, [wr_7_0, wr_7_1]⟩

def wr_6_0 : EmittedEq :=
  ⟨some 20, [bool "true", v "Varu'alice", v "Varu'bob", v "Varu'gas", v "Varu'a", v "Varu'b", v "Varu'g", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    app "LblRf'5" [v "Varu'-23-sc", co "3" (app "LblBSub" [v "Varu'a", litInt "1"]), co "3" (app "LblBAdd" [v "Varu'b", litInt "1"]), co "3" (app "LblBSub" [v "Varu'g", litInt "2"]), v "Varu'-23-ev", v "Varu'-23-tc"]⟩

def wr_6_1 : EmittedEq :=
  ⟨some 20, [bool "false", v "Varu'alice", v "Varu'bob", v "Varu'gas", v "Varu'a", v "Varu'b", v "Varu'g", v "Varu'-23-ev", v "Varu'-23-tc", v "Varu'-23-sc", v "Varh", i "Vard"],
    stuck⟩

def wr_6 : EqGroup := ⟨"LblWr'6", sortVal, [wr_6_0, wr_6_1]⟩

def rf_5_0 : EmittedEq :=
  ⟨some 17, [v "Vara0", v "Vara1", abr (app "LblRefused" [sVar "Varc"]), v "Vara3", v "Varev", v "Vartc"],
    abr (app "LblRefused" [sVar "Varc"])⟩

def rf_5_1 : EmittedEq :=
  ⟨some 60, [v "Vara0", v "Vara1", v "Vara2", v "Vara3", v "Varev", field "alice" (v "Varo0") (field "bob" (v "Varo1") (field "gas" (v "Varo2") nilF))],
    ok (field "alice" (v "Vara1") (field "bob" (v "Vara2") (field "gas" (v "Vara3") nilF))) (v "Vara0") (v "Varev")⟩

def rf_5 : EqGroup := ⟨"LblRf'5", sortVal, [rf_5_0, rf_5_1]⟩

def emittedEqs : EmittedEqSet := [mstep "LblMStep'TokenBank", r_tokenbank_0, wr_7, wr_6, rf_5, pickstep]

theorem r_tokenbank_0_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (p2 p3 p4 p1 h d : Pat) :
    M.op "LblR'TokenBank'0" [fieldCons "alice" p2 (fieldCons "bob" p3 (fieldCons "gas" p4 fieldNil)), p1, h, d] =
      M.op "LblWr'7" [valBool (decide (number p2 > number (valInt 6 0))), p2, p3, p4, p2, p3, p4, ctor "LblVNone" [], fieldCons "alice" p2 (fieldCons "bob" p3 (fieldCons "gas" p4 fieldNil)), p1, h, d] := by
  exact sound.primary r_tokenbank_0 (by right; left) r_tokenbank_0_0 (by left)
    [fieldCons "alice" p2 (fieldCons "bob" p3 (fieldCons "gas" p4 fieldNil)), p1, h, d] rfl rfl

theorem wr_7_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_alice u_bob u_gas u_a u_b u_g ev tc sc h d : Pat) :
    M.op "LblWr'7" [valBool true, u_alice, u_bob, u_gas, u_a, u_b, u_g, ev, tc, sc, h, d] =
      M.op "LblWr'6" [valBool (decide (number u_g ≥ number (valInt 6 2))), u_alice, u_bob, u_gas, u_a, u_b, u_g, ev, tc, sc, h, d] := by
  exact sound.primary wr_7 (by right; right; left) wr_7_0 (by left)
    [valBool true, u_alice, u_bob, u_gas, u_a, u_b, u_g, ev, tc, sc, h, d] rfl rfl

theorem wr_7_1_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_alice u_bob u_gas u_a u_b u_g ev tc sc h d : Pat) :
    M.op "LblWr'7" [valBool false, u_alice, u_bob, u_gas, u_a, u_b, u_g, ev, tc, sc, h, d] =
      stepStuck := by
  exact sound.primary wr_7 (by right; right; left) wr_7_1 (by right; left)
    [valBool false, u_alice, u_bob, u_gas, u_a, u_b, u_g, ev, tc, sc, h, d] rfl rfl

theorem wr_6_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_alice u_bob u_gas u_a u_b u_g ev tc sc h d : Pat) :
    M.op "LblWr'6" [valBool true, u_alice, u_bob, u_gas, u_a, u_b, u_g, ev, tc, sc, h, d] =
      M.op "LblRf'5" [sc, coerceInt (valInt 3 (number u_a - number (valInt 6 1) : Nat)), coerceInt (add u_b (valInt 6 1)), coerceInt (valInt 3 (number u_g - number (valInt 6 2) : Nat)), ev, tc] := by
  exact sound.primary wr_6 (by right; right; right; left) wr_6_0 (by left)
    [valBool true, u_alice, u_bob, u_gas, u_a, u_b, u_g, ev, tc, sc, h, d] rfl rfl

theorem wr_6_1_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_alice u_bob u_gas u_a u_b u_g ev tc sc h d : Pat) :
    M.op "LblWr'6" [valBool false, u_alice, u_bob, u_gas, u_a, u_b, u_g, ev, tc, sc, h, d] =
      stepStuck := by
  exact sound.primary wr_6 (by right; right; right; left) wr_6_1 (by right; left)
    [valBool false, u_alice, u_bob, u_gas, u_a, u_b, u_g, ev, tc, sc, h, d] rfl rfl

theorem rf_5_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (a0 a1 c a3 ev tc : Pat) :
    M.op "LblRf'5" [a0, a1, abort (ctor "LblRefused" [c]), a3, ev, tc] =
      abort (ctor "LblRefused" [c]) := by
  exact sound.primary rf_5 (by right; right; right; right; left) rf_5_0 (by left)
    [a0, a1, abort (ctor "LblRefused" [c]), a3, ev, tc] rfl rfl

theorem rf_5_1_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (a0 a1 a2 a3 ev o0 o1 o2 : Pat)
    (miss : ∀ old_a0 old_a1 old_c old_a3 old_ev old_tc : Pat, [old_a0, old_a1, abort (ctor "LblRefused" [old_c]), old_a3, old_ev, old_tc] ≠ [a0, a1, a2, a3, ev, fieldCons "alice" o0 (fieldCons "bob" o1 (fieldCons "gas" o2 fieldNil))]) :
    M.op "LblRf'5" [a0, a1, a2, a3, ev, fieldCons "alice" o0 (fieldCons "bob" o1 (fieldCons "gas" o2 fieldNil))] =
      stepOk (fieldCons "alice" a1 (fieldCons "bob" a2 (fieldCons "gas" a3 fieldNil))) a0 ev := by
  refine sound.use rf_5 (by right; right; right; right; left) rf_5_1 (by right; left)
    [a0, a1, a2, a3, ev, fieldCons "alice" o0 (fieldCons "bob" o1 (fieldCons "gas" o2 fieldNil))] rfl ?_
  intro a ha lt
  simp only [rf_5, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · intro η; exact miss (η (key "Vara0" "SortVal")) (η (key "Vara1" "SortVal")) (η (key "Varc" "SortString")) (η (key "Vara3" "SortVal")) (η (key "Varev" "SortVal")) (η (key "Vartc" "SortVal"))
  · exact False.elim ((by decide : ¬ 60 < 60) lt)

theorem model_sound (ev : Evaluator) : EqSound (ev.model emittedEqs) emittedEqs := by
  intro g hg
  simp only [emittedEqs, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mstep_sound ev (ev.model [r_tokenbank_0, wr_7, wr_6, rf_5, pickstep]) rfl
  · intro e he
    simp only [r_tokenbank_0, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [wr_7, wr_6, rf_5, pickstep]) (r_tokenbank_0_0.inputs (ev.model emittedEqs) ρ) r_tokenbank_0.clauses = _
      unfold r_tokenbank_0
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
    rcases he with rfl | rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [pickstep]) (rf_5_0.inputs (ev.model emittedEqs) ρ) rf_5.clauses = _
      unfold rf_5
      exact (ev.hit rfl).trans rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [pickstep]) (rf_5_1.inputs (ev.model emittedEqs) ρ) rf_5.clauses = _
      unfold rf_5
      refine (ev.miss ?_).trans ?_
      · exact active rf_5_0 (by left) (by decide)
      exact (ev.hit rfl).trans rfl
  · exact pickstep_sound ev (ev.model []) rfl

theorem term_sound : EqSound (termModel emittedEqs) emittedEqs := model_sound _

end KayoBridge.GeneralSimExamples.TokenBank
