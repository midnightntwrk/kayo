import KayoBridge.EqDispatch

namespace KayoBridge.GeneralSimExamples.Sm83Coroutine
open KoreLean EqTerm KoreModel

set_option maxHeartbeats 1000000

def r_sm83coroutine_3_0 : EmittedEq :=
  ⟨some 20, [field "a" (v "Varu'a") (field "b" (v "Varu'b") (field "ops" (app "LblVList" [consL (variant "Op" "Halt" nilL) (v "Varr17")]) nilF)), variant "Sm83Coroutine" "Running" nilL, v "Varh", i "Vard"],
    app "LblRf'18" [variant "Sm83Coroutine" "Halted" nilL, app "LblVList" [v "Varr17"], app "LblVNone" [], field "a" (v "Varu'a") (field "b" (v "Varu'b") (field "ops" (app "LblVList" [consL (variant "Op" "Halt" nilL) (v "Varr17")]) nilF))]⟩

def r_sm83coroutine_3_1 : EmittedEq :=
  ⟨none, [field "a" (v "Varo0") (field "b" (v "Varo1") (field "ops" (v "Varo2") nilF)), v "Vars1", v "Varh", i "Vard"],
    stuck⟩

def r_sm83coroutine_3 : EqGroup := ⟨"LblR'Sm83Coroutine'3", sortVal, [r_sm83coroutine_3_0, r_sm83coroutine_3_1]⟩

def rf_18_0 : EmittedEq :=
  ⟨some 60, [v "Vara0", v "Vara1", v "Varev", field "a" (v "Varo0") (field "b" (v "Varo1") (field "ops" (v "Varo2") nilF))],
    ok (field "a" (v "Varo0") (field "b" (v "Varo1") (field "ops" (v "Vara1") nilF))) (v "Vara0") (v "Varev")⟩

def rf_18 : EqGroup := ⟨"LblRf'18", sortVal, [rf_18_0]⟩

def r_sm83coroutine_2_0 : EmittedEq :=
  ⟨some 20, [field "a" (v "Varp14") (field "b" (v "Varu'b") (field "ops" (app "LblVList" [consL (variant "Op" "IncA" nilL) (v "Varr13")]) nilF)), variant "Sm83Coroutine" "Running" nilL, v "Varh", i "Vard"],
    app "LblRf'15" [variant "Sm83Coroutine" "Running" nilL, app "LblVList" [v "Varr13"], co "0" (app "LblQC'U8'wrapping-5f-add" [app "LblWL" [v "Varp14", app "LblWL" [litInt "1", nilL]], v "Varh"]), app "LblVNone" [], field "a" (v "Varp14") (field "b" (v "Varu'b") (field "ops" (app "LblVList" [consL (variant "Op" "IncA" nilL) (v "Varr13")]) nilF))]⟩

def r_sm83coroutine_2_1 : EmittedEq :=
  ⟨none, [field "a" (v "Varo0") (field "b" (v "Varo1") (field "ops" (v "Varo2") nilF)), v "Vars1", v "Varh", i "Vard"],
    stuck⟩

def r_sm83coroutine_2 : EqGroup := ⟨"LblR'Sm83Coroutine'2", sortVal, [r_sm83coroutine_2_0, r_sm83coroutine_2_1]⟩

def rf_15_0 : EmittedEq :=
  ⟨some 60, [v "Vara0", v "Vara1", v "Vara2", v "Varev", field "a" (v "Varo0") (field "b" (v "Varo1") (field "ops" (v "Varo2") nilF))],
    ok (field "a" (v "Vara2") (field "b" (v "Varo1") (field "ops" (v "Vara1") nilF))) (v "Vara0") (v "Varev")⟩

def rf_15 : EqGroup := ⟨"LblRf'15", sortVal, [rf_15_0]⟩

def r_sm83coroutine_0_0 : EmittedEq :=
  ⟨some 20, [field "a" (v "Varu'a") (field "b" (v "Varu'b") (field "ops" (app "LblVList" [consL (variant "Op" "ReadJoy" (consL (v "Varp1") nilL)) (v "Varr2")]) nilF)), variant "Sm83Coroutine" "Running" nilL, v "Varh", i "Vard"],
    app "LblRf'4" [app "LblSS'3" [v "Varp1"], app "LblVList" [v "Varr2"], app "LblVNone" [], field "a" (v "Varu'a") (field "b" (v "Varu'b") (field "ops" (app "LblVList" [consL (variant "Op" "ReadJoy" (consL (v "Varp1") nilL)) (v "Varr2")]) nilF))]⟩

def r_sm83coroutine_0_1 : EmittedEq :=
  ⟨none, [field "a" (v "Varo0") (field "b" (v "Varo1") (field "ops" (v "Varo2") nilF)), v "Vars1", v "Varh", i "Vard"],
    stuck⟩

def r_sm83coroutine_0 : EqGroup := ⟨"LblR'Sm83Coroutine'0", sortVal, [r_sm83coroutine_0_0, r_sm83coroutine_0_1]⟩

def rf_4_0 : EmittedEq :=
  ⟨some 60, [v "Vara0", v "Vara1", v "Varev", field "a" (v "Varo0") (field "b" (v "Varo1") (field "ops" (v "Varo2") nilF))],
    ok (field "a" (v "Varo0") (field "b" (v "Varo1") (field "ops" (v "Vara1") nilF))) (v "Vara0") (v "Varev")⟩

def rf_4 : EqGroup := ⟨"LblRf'4", sortVal, [rf_4_0]⟩

def ss_3_0 : EmittedEq :=
  ⟨some 20, [v "Vara0"],
    app "LblVCtorS" [str "Sm83Coroutine", str "WaitingJoypad", field "dst_reg" (v "Vara0") nilF]⟩

def ss_3 : EqGroup := ⟨"LblSS'3", sortVal, [ss_3_0]⟩

def emittedEqs : EmittedEqSet := [mstep "LblMStep'Sm83Coroutine", r_sm83coroutine_3, rf_18, r_sm83coroutine_2, rf_15, r_sm83coroutine_0, rf_4, ss_3, pickstep]

theorem r_sm83coroutine_3_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_a u_b r17 h d : Pat) :
    M.op "LblR'Sm83Coroutine'3" [fieldCons "a" u_a (fieldCons "b" u_b (fieldCons "ops" (ctor "LblVList" [listCons (valCtor "Op" "Halt" listNil) r17]) fieldNil)), valCtor "Sm83Coroutine" "Running" listNil, h, d] =
      M.op "LblRf'18" [valCtor "Sm83Coroutine" "Halted" listNil, ctor "LblVList" [r17], ctor "LblVNone" [], fieldCons "a" u_a (fieldCons "b" u_b (fieldCons "ops" (ctor "LblVList" [listCons (valCtor "Op" "Halt" listNil) r17]) fieldNil))] := by
  exact sound.primary r_sm83coroutine_3 (by right; left) r_sm83coroutine_3_0 (by left)
    [fieldCons "a" u_a (fieldCons "b" u_b (fieldCons "ops" (ctor "LblVList" [listCons (valCtor "Op" "Halt" listNil) r17]) fieldNil)), valCtor "Sm83Coroutine" "Running" listNil, h, d] rfl rfl

theorem r_sm83coroutine_3_1_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (o0 o1 o2 s1 h d : Pat)
    (miss : ∀ old_u_a old_u_b old_r17 old_h old_d : Pat, [fieldCons "a" old_u_a (fieldCons "b" old_u_b (fieldCons "ops" (ctor "LblVList" [listCons (valCtor "Op" "Halt" listNil) old_r17]) fieldNil)), valCtor "Sm83Coroutine" "Running" listNil, old_h, old_d] ≠ [fieldCons "a" o0 (fieldCons "b" o1 (fieldCons "ops" o2 fieldNil)), s1, h, d]) :
    M.op "LblR'Sm83Coroutine'3" [fieldCons "a" o0 (fieldCons "b" o1 (fieldCons "ops" o2 fieldNil)), s1, h, d] =
      stepStuck := by
  refine sound.use r_sm83coroutine_3 (by right; left) r_sm83coroutine_3_1 (by right; left)
    [fieldCons "a" o0 (fieldCons "b" o1 (fieldCons "ops" o2 fieldNil)), s1, h, d] rfl ?_
  intro a ha lt
  simp only [r_sm83coroutine_3, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · intro η; exact miss (η (key "Varu'a" "SortVal")) (η (key "Varu'b" "SortVal")) (η (key "Varr17" "SortVal")) (η (key "Varh" "SortVal")) (η (key "Vard" "SortInt"))
  · exact False.elim ((by decide : ¬ 200 < 200) lt)

theorem rf_18_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (a0 a1 ev o0 o1 o2 : Pat) :
    M.op "LblRf'18" [a0, a1, ev, fieldCons "a" o0 (fieldCons "b" o1 (fieldCons "ops" o2 fieldNil))] =
      stepOk (fieldCons "a" o0 (fieldCons "b" o1 (fieldCons "ops" a1 fieldNil))) a0 ev := by
  exact sound.primary rf_18 (by right; right; left) rf_18_0 (by left)
    [a0, a1, ev, fieldCons "a" o0 (fieldCons "b" o1 (fieldCons "ops" o2 fieldNil))] rfl rfl

theorem r_sm83coroutine_2_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (p14 u_b r13 h d : Pat) :
    M.op "LblR'Sm83Coroutine'2" [fieldCons "a" p14 (fieldCons "b" u_b (fieldCons "ops" (ctor "LblVList" [listCons (valCtor "Op" "IncA" listNil) r13]) fieldNil)), valCtor "Sm83Coroutine" "Running" listNil, h, d] =
      M.op "LblRf'15" [valCtor "Sm83Coroutine" "Running" listNil, ctor "LblVList" [r13], coerceInt (wrap [ctor "LblLCons" [p14, ctor "LblLCons" [valInt 6 1, listNil]], h]), ctor "LblVNone" [], fieldCons "a" p14 (fieldCons "b" u_b (fieldCons "ops" (ctor "LblVList" [listCons (valCtor "Op" "IncA" listNil) r13]) fieldNil))] := by
  exact sound.primary r_sm83coroutine_2 (by right; right; right; left) r_sm83coroutine_2_0 (by left)
    [fieldCons "a" p14 (fieldCons "b" u_b (fieldCons "ops" (ctor "LblVList" [listCons (valCtor "Op" "IncA" listNil) r13]) fieldNil)), valCtor "Sm83Coroutine" "Running" listNil, h, d] rfl rfl

theorem r_sm83coroutine_2_1_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (o0 o1 o2 s1 h d : Pat)
    (miss : ∀ old_p14 old_u_b old_r13 old_h old_d : Pat, [fieldCons "a" old_p14 (fieldCons "b" old_u_b (fieldCons "ops" (ctor "LblVList" [listCons (valCtor "Op" "IncA" listNil) old_r13]) fieldNil)), valCtor "Sm83Coroutine" "Running" listNil, old_h, old_d] ≠ [fieldCons "a" o0 (fieldCons "b" o1 (fieldCons "ops" o2 fieldNil)), s1, h, d]) :
    M.op "LblR'Sm83Coroutine'2" [fieldCons "a" o0 (fieldCons "b" o1 (fieldCons "ops" o2 fieldNil)), s1, h, d] =
      stepStuck := by
  refine sound.use r_sm83coroutine_2 (by right; right; right; left) r_sm83coroutine_2_1 (by right; left)
    [fieldCons "a" o0 (fieldCons "b" o1 (fieldCons "ops" o2 fieldNil)), s1, h, d] rfl ?_
  intro a ha lt
  simp only [r_sm83coroutine_2, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · intro η; exact miss (η (key "Varp14" "SortVal")) (η (key "Varu'b" "SortVal")) (η (key "Varr13" "SortVal")) (η (key "Varh" "SortVal")) (η (key "Vard" "SortInt"))
  · exact False.elim ((by decide : ¬ 200 < 200) lt)

theorem rf_15_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (a0 a1 a2 ev o0 o1 o2 : Pat) :
    M.op "LblRf'15" [a0, a1, a2, ev, fieldCons "a" o0 (fieldCons "b" o1 (fieldCons "ops" o2 fieldNil))] =
      stepOk (fieldCons "a" a2 (fieldCons "b" o1 (fieldCons "ops" a1 fieldNil))) a0 ev := by
  exact sound.primary rf_15 (by right; right; right; right; left) rf_15_0 (by left)
    [a0, a1, a2, ev, fieldCons "a" o0 (fieldCons "b" o1 (fieldCons "ops" o2 fieldNil))] rfl rfl

theorem r_sm83coroutine_0_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (u_a u_b p1 r2 h d : Pat) :
    M.op "LblR'Sm83Coroutine'0" [fieldCons "a" u_a (fieldCons "b" u_b (fieldCons "ops" (ctor "LblVList" [listCons (valCtor "Op" "ReadJoy" (listCons p1 listNil)) r2]) fieldNil)), valCtor "Sm83Coroutine" "Running" listNil, h, d] =
      M.op "LblRf'4" [M.op "LblSS'3" [p1], ctor "LblVList" [r2], ctor "LblVNone" [], fieldCons "a" u_a (fieldCons "b" u_b (fieldCons "ops" (ctor "LblVList" [listCons (valCtor "Op" "ReadJoy" (listCons p1 listNil)) r2]) fieldNil))] := by
  exact sound.primary r_sm83coroutine_0 (by right; right; right; right; right; left) r_sm83coroutine_0_0 (by left)
    [fieldCons "a" u_a (fieldCons "b" u_b (fieldCons "ops" (ctor "LblVList" [listCons (valCtor "Op" "ReadJoy" (listCons p1 listNil)) r2]) fieldNil)), valCtor "Sm83Coroutine" "Running" listNil, h, d] rfl rfl

theorem r_sm83coroutine_0_1_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (o0 o1 o2 s1 h d : Pat)
    (miss : ∀ old_u_a old_u_b old_p1 old_r2 old_h old_d : Pat, [fieldCons "a" old_u_a (fieldCons "b" old_u_b (fieldCons "ops" (ctor "LblVList" [listCons (valCtor "Op" "ReadJoy" (listCons old_p1 listNil)) old_r2]) fieldNil)), valCtor "Sm83Coroutine" "Running" listNil, old_h, old_d] ≠ [fieldCons "a" o0 (fieldCons "b" o1 (fieldCons "ops" o2 fieldNil)), s1, h, d]) :
    M.op "LblR'Sm83Coroutine'0" [fieldCons "a" o0 (fieldCons "b" o1 (fieldCons "ops" o2 fieldNil)), s1, h, d] =
      stepStuck := by
  refine sound.use r_sm83coroutine_0 (by right; right; right; right; right; left) r_sm83coroutine_0_1 (by right; left)
    [fieldCons "a" o0 (fieldCons "b" o1 (fieldCons "ops" o2 fieldNil)), s1, h, d] rfl ?_
  intro a ha lt
  simp only [r_sm83coroutine_0, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · intro η; exact miss (η (key "Varu'a" "SortVal")) (η (key "Varu'b" "SortVal")) (η (key "Varp1" "SortVal")) (η (key "Varr2" "SortVal")) (η (key "Varh" "SortVal")) (η (key "Vard" "SortInt"))
  · exact False.elim ((by decide : ¬ 200 < 200) lt)

theorem rf_4_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (a0 a1 ev o0 o1 o2 : Pat) :
    M.op "LblRf'4" [a0, a1, ev, fieldCons "a" o0 (fieldCons "b" o1 (fieldCons "ops" o2 fieldNil))] =
      stepOk (fieldCons "a" o0 (fieldCons "b" o1 (fieldCons "ops" a1 fieldNil))) a0 ev := by
  exact sound.primary rf_4 (by right; right; right; right; right; right; left) rf_4_0 (by left)
    [a0, a1, ev, fieldCons "a" o0 (fieldCons "b" o1 (fieldCons "ops" o2 fieldNil))] rfl rfl

theorem ss_3_0_eq {M : KoreModel} (sound : EqSound M emittedEqs)
    (a0 : Pat) :
    M.op "LblSS'3" [a0] =
      ctor "LblVCtorS" [strDV "Sm83Coroutine", strDV "WaitingJoypad", fieldCons "dst_reg" a0 fieldNil] := by
  exact sound.primary ss_3 (by right; right; right; right; right; right; right; left) ss_3_0 (by left)
    [a0] rfl rfl

theorem model_sound (ev : Evaluator) : EqSound (ev.model emittedEqs) emittedEqs := by
  intro g hg
  simp only [emittedEqs, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mstep_sound ev (ev.model [r_sm83coroutine_3, rf_18, r_sm83coroutine_2, rf_15, r_sm83coroutine_0, rf_4, ss_3, pickstep]) rfl
  · intro e he
    simp only [r_sm83coroutine_3, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [rf_18, r_sm83coroutine_2, rf_15, r_sm83coroutine_0, rf_4, ss_3, pickstep]) (r_sm83coroutine_3_0.inputs (ev.model emittedEqs) ρ) r_sm83coroutine_3.clauses = _
      unfold r_sm83coroutine_3
      exact (ev.hit rfl).trans rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [rf_18, r_sm83coroutine_2, rf_15, r_sm83coroutine_0, rf_4, ss_3, pickstep]) (r_sm83coroutine_3_1.inputs (ev.model emittedEqs) ρ) r_sm83coroutine_3.clauses = _
      unfold r_sm83coroutine_3
      refine (ev.miss ?_).trans ?_
      · exact active r_sm83coroutine_3_0 (by left) (by decide)
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [rf_18, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [r_sm83coroutine_2, rf_15, r_sm83coroutine_0, rf_4, ss_3, pickstep]) (rf_18_0.inputs (ev.model emittedEqs) ρ) rf_18.clauses = _
      unfold rf_18
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [r_sm83coroutine_2, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [rf_15, r_sm83coroutine_0, rf_4, ss_3, pickstep]) (r_sm83coroutine_2_0.inputs (ev.model emittedEqs) ρ) r_sm83coroutine_2.clauses = _
      unfold r_sm83coroutine_2
      exact (ev.hit rfl).trans rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [rf_15, r_sm83coroutine_0, rf_4, ss_3, pickstep]) (r_sm83coroutine_2_1.inputs (ev.model emittedEqs) ρ) r_sm83coroutine_2.clauses = _
      unfold r_sm83coroutine_2
      refine (ev.miss ?_).trans ?_
      · exact active r_sm83coroutine_2_0 (by left) (by decide)
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [rf_15, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [r_sm83coroutine_0, rf_4, ss_3, pickstep]) (rf_15_0.inputs (ev.model emittedEqs) ρ) rf_15.clauses = _
      unfold rf_15
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [r_sm83coroutine_0, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [rf_4, ss_3, pickstep]) (r_sm83coroutine_0_0.inputs (ev.model emittedEqs) ρ) r_sm83coroutine_0.clauses = _
      unfold r_sm83coroutine_0
      exact (ev.hit rfl).trans rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [rf_4, ss_3, pickstep]) (r_sm83coroutine_0_1.inputs (ev.model emittedEqs) ρ) r_sm83coroutine_0.clauses = _
      unfold r_sm83coroutine_0
      refine (ev.miss ?_).trans ?_
      · exact active r_sm83coroutine_0_0 (by left) (by decide)
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [rf_4, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [ss_3, pickstep]) (rf_4_0.inputs (ev.model emittedEqs) ρ) rf_4.clauses = _
      unfold rf_4
      exact (ev.hit rfl).trans rfl
  · intro e he
    simp only [ss_3, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [pickstep]) (ss_3_0.inputs (ev.model emittedEqs) ρ) ss_3.clauses = _
      unfold ss_3
      exact (ev.hit rfl).trans rfl
  · exact pickstep_sound ev (ev.model []) rfl

theorem term_sound : EqSound (termModel emittedEqs) emittedEqs := model_sound _

end KayoBridge.GeneralSimExamples.Sm83Coroutine
