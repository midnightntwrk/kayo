import KayoBridge.EqModel

namespace KayoBridge
open KoreLean EqTerm

def mstep_0 : EmittedEq :=
  ⟨some 20, [ok (v "Vart2") (v "Vars2") (v "Vare2"), sVar "Varmn", v "Vart", v "Vars", v "Varh"],
    app "LblMCfg" [sVar "Varmn", v "Vart2", v "Vars2", v "Varh"]⟩

def mstep_1 : EmittedEq :=
  ⟨some 20, [stuck, sVar "Varmn", v "Vart", v "Vars", v "Varh"],
    app "LblMHalt" [sVar "Varmn", v "Vart", v "Vars", v "Varh"]⟩

def mstep_2 : EmittedEq :=
  ⟨some 20, [abr (v "Varx"), sVar "Varmn", v "Vart", v "Vars", v "Varh"],
    app "LblMErr" [abr (v "Varx")]⟩

def mstep (f : String) : EqGroup := ⟨f, sortCfg, [mstep_0, mstep_1, mstep_2]⟩

def pickstep_0 : EmittedEq :=
  ⟨some 20, [stuck, v "Varrest"],
    v "Varrest"⟩

def pickstep_1 : EmittedEq :=
  ⟨some 20, [ok (v "Vart") (v "Vars") (v "Vare"), v "Varrest"],
    ok (v "Vart") (v "Vars") (v "Vare")⟩

def pickstep_2 : EmittedEq :=
  ⟨some 20, [abr (v "Varx"), v "Varrest"],
    abr (v "Varx")⟩

def pickstep : EqGroup := ⟨"LblPickStep", sortVal, [pickstep_0, pickstep_1, pickstep_2]⟩

variable {M : KoreModel} {eqs : EmittedEqSet} {f : String}

theorem mstep_0_eq {M : KoreModel} (sound : EqSound M eqs) (mem : mstep f ∈ eqs)
    (t2 s2 e2 mn t s h : Pat) :
    M.apply f [stepOk t2 s2 e2, mn, t, s, h] =
      ctor "LblMCfg" [mn, t2, s2, h] := by
  exact sound.primary (mstep f) mem mstep_0 (by left)
    [stepOk t2 s2 e2, mn, t, s, h] rfl rfl

theorem mstep_1_eq {M : KoreModel} (sound : EqSound M eqs) (mem : mstep f ∈ eqs)
    (mn t s h : Pat) :
    M.apply f [stepStuck, mn, t, s, h] =
      ctor "LblMHalt" [mn, t, s, h] := by
  exact sound.primary (mstep f) mem mstep_1 (by right; left)
    [stepStuck, mn, t, s, h] rfl rfl

theorem mstep_2_eq {M : KoreModel} (sound : EqSound M eqs) (mem : mstep f ∈ eqs)
    (x mn t s h : Pat) :
    M.apply f [abort x, mn, t, s, h] =
      ctor "LblMErr" [abort x] := by
  exact sound.primary (mstep f) mem mstep_2 (by right; right; left)
    [abort x, mn, t, s, h] rfl rfl

theorem pickstep_0_eq {M : KoreModel} (sound : EqSound M eqs) (mem : pickstep ∈ eqs)
    (rest : Pat) :
    M.op "LblPickStep" [stepStuck, rest] =
      rest := by
  exact sound.primary pickstep mem pickstep_0 (by left)
    [stepStuck, rest] rfl rfl

theorem pickstep_1_eq {M : KoreModel} (sound : EqSound M eqs) (mem : pickstep ∈ eqs)
    (t s e rest : Pat) :
    M.op "LblPickStep" [stepOk t s e, rest] =
      stepOk t s e := by
  exact sound.primary pickstep mem pickstep_1 (by right; left)
    [stepOk t s e, rest] rfl rfl

theorem pickstep_2_eq {M : KoreModel} (sound : EqSound M eqs) (mem : pickstep ∈ eqs)
    (x rest : Pat) :
    M.op "LblPickStep" [abort x, rest] =
      abort x := by
  exact sound.primary pickstep mem pickstep_2 (by right; right; left)
    [abort x, rest] rfl rfl

theorem mstep_sound (ev : Evaluator) (N : KoreModel)
    (op : M.apply f = fun xs => ev.run N xs (mstep f).clauses) :
    ModelsTheory M (mstep f) := by
  intro e he
  simp only [mstep, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · apply models_iff.mpr
    intro ρ active
    rw [show (mstep f).name = f from rfl, op]
    change ev.run N (mstep_0.inputs M ρ) (mstep f).clauses = _
    unfold mstep
    exact (ev.hit rfl).trans rfl
  · apply models_iff.mpr
    intro ρ active
    rw [show (mstep f).name = f from rfl, op]
    change ev.run N (mstep_1.inputs M ρ) (mstep f).clauses = _
    unfold mstep
    refine (ev.miss ?_).trans ?_
    · intro η h
      exact (by decide : "LblStepOk" ≠ "LblStepStuck") (ctor_inj.mp (List.cons.inj h).1).1
    exact (ev.hit rfl).trans rfl
  · apply models_iff.mpr
    intro ρ active
    rw [show (mstep f).name = f from rfl, op]
    change ev.run N (mstep_2.inputs M ρ) (mstep f).clauses = _
    unfold mstep
    refine (ev.miss ?_).trans ?_
    · intro η h
      exact (by decide : "LblStepOk" ≠ "LblAbr") (ctor_inj.mp (List.cons.inj h).1).1
    refine (ev.miss ?_).trans ?_
    · intro η h
      exact (by decide : "LblStepStuck" ≠ "LblAbr") (ctor_inj.mp (List.cons.inj h).1).1
    exact (ev.hit rfl).trans rfl

theorem pickstep_sound (ev : Evaluator) (N : KoreModel)
    (op : M.apply "LblPickStep" = fun xs => ev.run N xs pickstep.clauses) :
    ModelsTheory M pickstep := by
  intro e he
  simp only [pickstep, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · apply models_iff.mpr
    intro ρ active
    rw [show pickstep.name = "LblPickStep" from rfl, op]
    change ev.run N (pickstep_0.inputs M ρ) pickstep.clauses = _
    unfold pickstep
    exact (ev.hit rfl).trans rfl
  · apply models_iff.mpr
    intro ρ active
    rw [show pickstep.name = "LblPickStep" from rfl, op]
    change ev.run N (pickstep_1.inputs M ρ) pickstep.clauses = _
    unfold pickstep
    refine (ev.miss ?_).trans ?_
    · intro η h
      exact (by decide : "LblStepStuck" ≠ "LblStepOk") (ctor_inj.mp (List.cons.inj h).1).1
    exact (ev.hit rfl).trans rfl
  · apply models_iff.mpr
    intro ρ active
    rw [show pickstep.name = "LblPickStep" from rfl, op]
    change ev.run N (pickstep_2.inputs M ρ) pickstep.clauses = _
    unfold pickstep
    refine (ev.miss ?_).trans ?_
    · intro η h
      exact (by decide : "LblStepStuck" ≠ "LblAbr") (ctor_inj.mp (List.cons.inj h).1).1
    refine (ev.miss ?_).trans ?_
    · intro η h
      exact (by decide : "LblStepOk" ≠ "LblAbr") (ctor_inj.mp (List.cons.inj h).1).1
    exact (ev.hit rfl).trans rfl

end KayoBridge
