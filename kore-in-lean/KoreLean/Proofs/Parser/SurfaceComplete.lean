import KoreLean.Proofs.Parser.Source

namespace KoreLean.Parser.Surface

variable {α β : Type}

private theorem after_ok (x : α) (f : α → Except String β) :
    ((Except.ok x) >>= f) = f x := rfl

theorem views_complete {p q : Nat → P α} (same : ∀ n, Agrees (p n) (q n))
    {text : String} {a b : α} (normal : parseAll p text = .ok a)
    (retained : parseAll q text = .ok b) : views p q text = .ok ⟨b, .ok a⟩ := by
  unfold parseAll at normal retained
  cases scanned : lex text with
  | error _ => rw [scanned] at normal; contradiction
  | ok ts =>
    rw [scanned, after_ok] at normal retained
    rw [views, scanned, after_ok]
    cases assoc : ts.any isAssoc with
    | true => simp only [ite_true, normal, retained, after_ok] <;> rfl
    | false =>
      have plain : Plain ts := fun t ht => Bool.eq_false_iff.mpr (List.any_eq_false.mp assoc t ht)
      have eq := Except.ok.inj ((Agrees.parseTokens same plain normal).symm.trans retained)
      subst b
      simp only [Bool.false_eq_true, ite_false, normal, after_ok] <;> rfl

theorem beforeStart_complete {written : Definition} {x : Request}
    (valid : P1.Answerable x)
    (aliasOK : ∀ m ∈ written.modules, ∀ s ∈ m.sentences, aliasArgs s = true) :
    beforeStart written x.definition x.root = none := by
  have decl := (P1.firstFailure_none _).mpr ((P1.definitionChecks_iff _).mpr valid.1)
  have vars : written.modules.all (fun m => m.sentences.all aliasArgs) = true :=
    List.all_eq_true.mpr fun m hm => List.all_eq_true.mpr (aliasOK m hm)
  have checks := valid.2
  simp only [P1.Passes, P1.requestChecks, List.forall_mem_cons] at checks
  have root : x.definition.modules.any (fun m => m.name == x.root) = true := checks.1
  have ax : ((Signature.ofModule x.definition x.root).axioms.filter P1.theoryBody).all
      (fun f => ((Signature.ofModule x.definition x.root).result? f.body).isSome) = true :=
    checks.2.1
  simp only [beforeStart, decl, vars, root, ax, ite_true] <;> rfl

theorem complete {text root start : String} {r : Readings} {x : Request}
    (grammar : SourceRequest text root start r x) (valid : P1.Answerable x)
    (surface : Checked text start x) :
    surfaceRequest text root start r = .ok (.accepted x) := by
  obtain ⟨d, selected, p, rs, census, mode⟩ := x
  obtain ⟨key, hypotheses, empty, defaultMode, body, initial⟩ := grammar
  change mode = .auto at defaultMode
  subst mode
  change census = [] at empty
  subst census
  change selected = root at key
  change rs = r at hypotheses
  subst selected
  subst rs
  obtain ⟨⟨written, readD, aliasOK, chainsD⟩, source, readP, chainsP⟩ := surface
  have defView : definitionViews text = .ok ⟨written, .ok d⟩ :=
    views_complete Agrees.definition ((definition_source_iff _ _).mpr body) readD
  have startView : startViews start = .ok ⟨source, .ok p⟩ :=
    views_complete Agrees.pattern ((pattern_source_iff _ _).mpr initial) readP
  have defCheck := (checkDefinition_across_iff _).mpr chainsD
  have header : beforeStart written d root = none := beforeStart_complete valid aliasOK
  have startCheck := (checkStart_iff (Signature.ofModule d root) source).mpr chainsP
  have done : finish ⟨d, root, p, r, [], .auto⟩ = .accepted ⟨d, root, p, r, [], .auto⟩ := by
    rw [finish, (P1.firstFailure_none _).mpr valid.2] <;> rfl
  rw [surfaceRequest_accepts]
  simp only [surfaceCore, defView, startView, after_ok, defCheck, header, startCheck, done] <;>
    rfl

end KoreLean.Parser.Surface

namespace KoreLean.Parser

/-- Exact success criterion. Raw character grammar and validity of the
    decoded AST are supplemented by checks on the preserved written tree. -/
theorem surfaceRequest_iff (text root start : String) (r : Readings) (x : Request) :
    surfaceRequest text root start r = .ok (.accepted x) ↔
      SourceRequest text root start r x ∧ P1.Answerable x ∧ Surface.Checked text start x :=
  ⟨surfaceRequest_source, fun ⟨g, v, s⟩ => Surface.complete g v s⟩

end KoreLean.Parser
