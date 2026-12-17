import KoreLean.Builtins.Guard
import KoreLean.Builtins.Collections.Order

namespace KoreLean.Builtin.Collections.GuardedChoice

/-- A singleton map chooses its only key. The value can be partial or
    multivalued, so the image still requires at least one payload. -/
def run (u : Equality.Runtime) (c : Call) : Result :=
  match c.op.args, c.args with
  | [s], [.app e [p,q]] =>
    match roles? u.sig .map s with
    | some r =>
      if c.op.result = item ∧ e = r.elem ∧ u.accept item p = true ∧
          u.sig.result? q = some item ∧ q.every (P1.nodeOK u.sig []) = true ∧
          Guard.writtenResult u.sig c = true then .value (Guard.guarded item p item q)
      else .unknown
    | none => .unknown
  | _,_ => .unknown

theorem run_sound {u : Equality.Runtime} {choice : Choice} {M : Model} {ρ : Valuation M}
    {c : Call} (b : Equality.Basis u choice M ρ) (laws : Order.Laws u.sig choice M)
    (checked : CheckedCall u.sig c) (key : c.key = "MAP.choice") :
    CorrectResult M ρ c (run u c) := by
  unfold run
  split
  next s e p q types args =>
    split
    next r role =>
      split
      next yes =>
        obtain ⟨out,rfl,k,sortQ,good,_⟩ := yes
        obtain ⟨known,sort⟩ := roles_sound role
        obtain ⟨g⟩ := laws.basic.ops role
        obtain ⟨i,ti,vi⟩ := b.accepted k
        rw [← sort] at types
        have select (j) (tj : M.carrier item j) (z) :
            M.rel c.op.head [g.pack [(i,j)]] z ↔ i = z := by
          have usable : Usable M .map [(i,j)] := by simp [Usable,Ready,Valid,ti,tj]
          obtain ⟨x,hx,graph⟩ := (laws.selection .map).present r ⟨g.toAlgebra,known⟩ _
            (named_for checked types out key) _ usable (by simp)
          obtain rfl : x = i := List.mem_singleton.mp hx
          exact graph z
        have tq := b.sorted.of_every q item good sortQ ρ b.typed
        have tp : Included (M.denotes ρ p) (M.carrier item) := fun y hy => (vi y).mp hy ▸ ti
        intro z
        rw [args,Guard.guarded_iff tp,vi,Model.denotes,Model.app_unary,Head.subst_id]
        constructor
        · rintro ⟨m,hm,rel⟩
          rw [Model.app_binary,Head.subst_id] at hm
          obtain ⟨a,j,ha,hj,bind⟩ := hm
          obtain rfl := (vi a).mp ha
          rw [← (g.binding rfl _ j ti (tq _ hj) m).mp bind] at rel
          exact ⟨(select _ (tq _ hj) _).mp rel,j,hj⟩
        · rintro ⟨eq,j,hj⟩
          refine ⟨_,?_,(select _ (tq _ hj) _).mpr eq⟩
          rw [Model.app_binary,Head.subst_id]
          exact ⟨i,j,(vi _).mpr rfl,hj,(g.binding rfl i j ti (tq _ hj) _).mpr rfl⟩
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

def plugin (cache : Equality.Cache) : Plugin where
  spec := fun sig choice M => Equality.Laws cache sig choice M ∧ Order.Laws sig choice M
  host := fun sig rs c => if c.key = "MAP.choice" then run ⟨sig,rs,cache⟩ c else .unknown

theorem plugin_sound (cache : Equality.Cache) : (plugin cache).Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change Equality.Laws cache sig choice M ∧ Order.Laws sig choice M at spec
  simp only [plugin]
  split
  · exact run_sound ⟨ext,spec.1,sorted,typed⟩ spec.2 (CheckedCall.of_call spec.2.basic.index ok)
      (by assumption)
  · exact True.intro

end KoreLean.Builtin.Collections.GuardedChoice
