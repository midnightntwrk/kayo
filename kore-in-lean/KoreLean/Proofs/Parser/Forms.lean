import KoreLean.Proofs.Parser.Pattern

namespace KoreLean.Parser

/-- The productions of the matching-logic application grammar, annotated
    with the syntax obtained by desugaring. Associative chains have at
    least one operand. The selected signature supplies their arity check. -/
inductive Form : String → List KSort → List Pat → Pat → Prop where
  | symbol (n ss args) (ordinary : logicalNames.contains n = false) :
      Form n ss args (.app ⟨n,ss⟩ args)
  | top (s) : Form "\\top" [s] [] (.top s)
  | bot (s) : Form "\\bottom" [s] [] (.bot s)
  | neg (s p) : Form "\\not" [s] [p] (.un .neg s p)
  | next (s p) : Form "\\next" [s] [p] (.un .next s p)
  | conj (s ps) : Form "\\and" [s] ps (junction .conj s (.top s) ps)
  | disj (s ps) : Form "\\or" [s] ps (junction .disj s (.bot s) ps)
  | imp (s p q) : Form "\\implies" [s] [p,q] (.bin .imp s p q)
  | iff (s p q) : Form "\\iff" [s] [p,q] (.bin .iff s p q)
  | rewrites (s p q) : Form "\\rewrites" [s] [p,q] (.bin .rewrites s p q)
  | ex (s : KSort) (x : Var) (p : Pat) (kind : x.isSet = false) : Form "\\exists" [s] [.var x,p] (.bind .ex s x p)
  | all (s : KSort) (x : Var) (p : Pat) (kind : x.isSet = false) : Form "\\forall" [s] [.var x,p] (.bind .all s x p)
  | mu (x : Var) (p : Pat) (kind : x.isSet = true) : Form "\\mu" [] [.var x,p] (.bind .mu x.ty x p)
  | nu (x : Var) (p : Pat) (kind : x.isSet = true) : Form "\\nu" [] [.var x,p] (.bind .nu x.ty x p)
  | ceil (a s p) : Form "\\ceil" [a,s] [p] (.test .ceil a s p)
  | floor (a s p) : Form "\\floor" [a,s] [p] (.test .floor a s p)
  | eq (a s p q) : Form "\\equals" [a,s] [p,q] (.cmp .eq a s p q)
  | mem (a s p q) : Form "\\in" [a,s] [p,q] (.cmp .mem a s p q)
  | dv (s t) : Form "\\dv" [s] [.lit t] (.dv s t)
  | left (h : Head) (p : Pat) (ps : List Pat) : Form "\\left-assoc" [] [.app h (p :: ps)]
      (ps.foldl (fun a b => Pat.app h [a,b]) p)
  | right (h : Head) (p : Pat) (ps : List Pat) : Form "\\right-assoc" [] [.app h (p :: ps)]
      (chain (fun a b => Pat.app h [a,b]) p (p :: ps))

variable {name : String} {ss : List KSort} {args : List Pat} {p : Pat} {ts tail : List Token}

theorem Form.run (h : Form name ss args p) (ts : List Token) :
    (application name ss args).run ts = .ok (p, ts) := by
  cases h with
  | symbol n ss args ordinary => rw [application_symbol ordinary] <;> rfl
  | ex _ _ _ kind | all _ _ _ kind | mu _ _ kind | nu _ _ kind =>
    simp only [application, kind] <;> rfl
  | _ => rfl

private theorem exact_return {v : Pat} (ok : (pure v : P Pat).run ts = .ok (p, tail)) :
    v = p ∧ ts = tail :=
  Prod.mk.inj (Except.ok.inj ok)

theorem application_sound (ok : (application name ss args).run ts = .ok (p, tail)) :
    Form name ss args p ∧ ts = tail := by
  unfold application at ok
  split at ok <;> subst_vars
  · obtain ⟨rfl, rfl⟩ := exact_return ok
    exact ⟨.top _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := exact_return ok
    exact ⟨.bot _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := exact_return ok
    exact ⟨.neg _ _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := exact_return ok
    exact ⟨.next _ _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := exact_return ok
    exact ⟨.conj _ _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := exact_return ok
    exact ⟨.disj _ _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := exact_return ok
    exact ⟨.imp _ _ _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := exact_return ok
    exact ⟨.iff _ _ _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := exact_return ok
    exact ⟨.rewrites _ _ _, rfl⟩
  · split at ok
    · contradiction
    next kind =>
      obtain ⟨rfl, rfl⟩ := exact_return ok
      exact ⟨.ex _ _ _ (Bool.eq_false_iff.mpr kind), rfl⟩
  · split at ok
    · contradiction
    next kind =>
      obtain ⟨rfl, rfl⟩ := exact_return ok
      exact ⟨.all _ _ _ (Bool.eq_false_iff.mpr kind), rfl⟩
  · rename_i x _
    cases kind : x.isSet with
    | false => rw [kind] at ok; contradiction
    | true =>
      rw [kind] at ok
      obtain ⟨rfl, rfl⟩ := exact_return ok
      exact ⟨.mu _ _ kind, rfl⟩
  · rename_i x _
    cases kind : x.isSet with
    | false => rw [kind] at ok; contradiction
    | true =>
      rw [kind] at ok
      obtain ⟨rfl, rfl⟩ := exact_return ok
      exact ⟨.nu _ _ kind, rfl⟩
  · obtain ⟨rfl, rfl⟩ := exact_return ok
    exact ⟨.ceil _ _ _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := exact_return ok
    exact ⟨.floor _ _ _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := exact_return ok
    exact ⟨.eq _ _ _ _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := exact_return ok
    exact ⟨.mem _ _ _ _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := exact_return ok
    exact ⟨.dv _ _, rfl⟩
  · rename_i h ps
    cases ps with
    | nil => contradiction
    | cons q qs =>
      rw [assoc] at ok
      obtain ⟨rfl, rfl⟩ := exact_return ok
      exact ⟨.left h q qs, rfl⟩
  · rename_i h ps
    cases ps with
    | nil => contradiction
    | cons q qs =>
      rw [assoc] at ok
      obtain ⟨rfl, rfl⟩ := exact_return ok
      exact ⟨.right h q qs, rfl⟩
  · split at ok
    · contradiction
    next ordinary =>
      obtain ⟨rfl, rfl⟩ := exact_return ok
      exact ⟨.symbol _ _ _ (Bool.eq_false_iff.mpr ordinary), rfl⟩

end KoreLean.Parser
