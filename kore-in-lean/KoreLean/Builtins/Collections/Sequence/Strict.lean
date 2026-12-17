import KoreLean.Builtins.Collections.Sequence.Write
import KoreLean.Proofs.Sorting

namespace KoreLean.Builtin.Collections.Sequence.Strict

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M}
  {c : Call} {r : Roles}

def itemPattern (sig : Signature) (p : Pat) : Bool :=
  decide (sig.result? p = some item ∧ p.every (P1.nodeOK sig []) = true)

/-- Shape information valid for every selection of the list's arguments.
    An empty argument produces no selection and needs no special case. -/
theorem shape (g : More.Library u.sig M .list r)
    (sorted : M.Sorted u.sig) (typed : ρ.Sorted u.sig KSort.var)
    {p : Pat} {xs : Rows Pat} {n : Nat} {z : M.Val}
    (ok : unpack .list r (itemPattern u.sig) n p = some xs)
    (live : M.denotes ρ p z) :
    ∃ ys, Usable M .list ys ∧ ys.length = xs.length ∧ g.pack ys = z := by
  induction n generalizing p xs z with
  | zero => contradiction
  | succ n ih =>
    unfold unpack at ok
    split at ok
    next h =>
      split at ok
      next same =>
        subst h
        cases ok
        rw [Model.denotes,Model.app_nullary,Head.subst_id,g.unit] at live
        exact ⟨[],⟨by simp [Ready],.inl rfl⟩,rfl,live⟩
      next => contradiction
    next h a =>
      split at ok
      next good =>
        obtain ⟨rfl,_,ha⟩ := good
        cases ok
        obtain ⟨sp,tp⟩ := of_decide_eq_true ha
        rw [Model.denotes,Model.app_unary,Head.subst_id] at live
        obtain ⟨x,hx,rel⟩ := live
        have ty := sorted.of_every _ _ tp sp ρ typed x hx
        exact ⟨[(x,x)],⟨by simp [Ready,ty],.inl rfl⟩,rfl,(g.single (by decide) _ ty _).mp rel⟩
      next => contradiction
    next h l t =>
      split at ok
      next same =>
        subst h
        obtain ⟨a,ha,rest⟩ := CheckedCall.bind_some ok
        obtain ⟨b,hb,eq⟩ := CheckedCall.bind_some rest
        obtain rfl : a ++ b = xs := Option.some.inj eq
        rw [Model.denotes,Model.app_binary,Head.subst_id] at live
        obtain ⟨x,y,hx,hy,rel⟩ := live
        obtain ⟨as',ra,la,rfl⟩ := ih ha hx
        obtain ⟨bs,rb,lb,rfl⟩ := ih hb hy
        exact ⟨as' ++ bs,⟨fun e he => (List.mem_append.mp he).elim (ra.1 e) (rb.1 e),.inl rfl⟩,
          by simp [la,lb],((g.join _ _ ra.1 rb.1 ra.2 rb.2 _).mp rel).2⟩
      next => simp at ok
    next => contradiction

def fill (u : Runtime) (c : Call) : Result :=
  match c.args with
  | [p,.dv s index,.dv t size,q] =>
    if c.op.args = [c.op.result,s,t,item] ∧ itemPattern u.sig q = true then
      More.withRole u .list c.op.result fun r =>
      number u s index fun i =>
      number u t size fun n =>
        match read .list r (itemPattern u.sig) p with
        | some xs =>
          let w := writeWindow xs.length i n
          if w.front = none ∧ (w.point.key,"no-value") ∈ u.rs then .undefined else .unknown
        | none => .unknown
    else .unknown
  | _ => .unknown

theorem fill_correct (b : Basis u choice M ρ c) (laws : WriteLaws u.sig choice M)
    (sorted : M.Sorted u.sig) (typed : ρ.Sorted u.sig KSort.var)
    (key : c.key = "LIST.fill") : CorrectResult M ρ c (fill u c) := by
  unfold fill
  split
  next p s index t size q args =>
    split
    next ok =>
      obtain ⟨types,hq⟩ := ok
      obtain ⟨sq,tq⟩ := of_decide_eq_true hq
      apply More.withRole_correct b
      intro r sort g
      rw [← sort] at types
      apply number_correct b
      intro ds ri i vi
      apply number_correct b
      intro dt rn n vn
      split
      next xs rows =>
        dsimp only
        split
        next off =>
          rintro ⟨z,hz⟩
          rw [args,Model.denotes,Model.denote,Head.subst_id] at hz
          obtain ⟨vs,hvs,rel⟩ := hz
          rw [Model.denoteArgs] at hvs
          obtain ⟨x,tail,rfl,hx,rest⟩ := hvs
          rw [Model.denoteArgs] at rest
          obtain ⟨a,tail,rfl,ha,rest⟩ := rest
          rw [Model.denoteArgs] at rest
          obtain ⟨d,tail,rfl,hd,rest⟩ := rest
          rw [Model.denoteArgs] at rest
          obtain ⟨v,tail,rfl,hv,rest⟩ := rest
          rw [Model.denoteArgs] at rest
          subst tail
          obtain ⟨ys,good,len,rfl⟩ := shape g sorted typed rows hx
          rw [← (vi _).mp ha,← (vn _).mp hd] at rel
          have pos : (writeWindow ys.length i n).allows choice none := by
            rw [len]
            exact ⟨off.1,b.selected _ _ off.2⟩
          exact (laws.fill _ g _ _ _ (named_for b.checked types sort.symm key) ds dt ri rn
            _ i n v good (sorted.of_every _ _ tq sq ρ typed _ hv) none pos z).mp rel
        next => exact True.intro
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.Collections.Sequence.Strict
