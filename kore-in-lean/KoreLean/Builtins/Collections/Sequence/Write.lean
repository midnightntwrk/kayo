import KoreLean.Builtins.Collections.Sequence.Window

namespace KoreLean.Builtin.Collections.Sequence

open More (Library withRole withRole_correct input input_correct)

structure WriteLaws (sig : Signature) (choice : Choice) (M : Model) : Prop where
  getWord : ∀ r (g : Library sig M .list r) h s,
    Named sig h [r.sort,s] item "LIST.getMInt" → ∀ w, MInt.Width sig choice s w →
    ∃ rep : Representation (MInt.words w choice) M s, ∀ xs, Usable M .list xs →
      ∀ i : BitVec w, ∀ z, (xs[i.toNat]? = none → WordAbsent choice) →
        (M.rel h [g.pack xs,rep.encode i] z ↔ ∃ row, xs[i.toNat]? = some row ∧ row.1 = z)
  updateWord : ∀ r (g : Library sig M .list r) h s,
    Named sig h [r.sort,s,item] r.sort "LIST.updateMInt" → ∀ w, MInt.Width sig choice s w →
    ∃ rep : Representation (MInt.words w choice) M s, ∀ xs, Usable M .list xs →
      ∀ (i : BitVec w) x, M.carrier item x →
        (i.toNat < xs.length → i.msb = false ∨ choice wordRange.key = "unsigned-index" ∨
          choice wordRange.key = "unsigned-index-else-none") →
        (¬ i.toNat < xs.length → WordAbsent choice) →
        ∀ z, M.rel h [g.pack xs,rep.encode i,x] z ↔ i.toNat < xs.length ∧
          g.pack (replaceRows xs [(x,x)] i.toNat) = z
  update : ∀ r (g : Library sig M .list r) h s,
    Named sig h [r.sort,s,item] r.sort "LIST.update" → domainName? sig s = some integers.hook →
    ∀ (ri : Representation integers M s) xs i x, Usable M .list xs → M.carrier item x →
    ∀ pos, (writeWindow xs.length i 1).allows choice pos →
    ∀ z, M.rel h [g.pack xs,ri.encode i,x] z ↔
      Seen pos (fun start => g.pack (replaceRows xs [(x,x)] start)) z
  updateAll : ∀ r (g : Library sig M .list r) h s,
    Named sig h [r.sort,s,r.sort] r.sort "LIST.updateAll" → domainName? sig s = some integers.hook →
    ∀ (ri : Representation integers M s) xs i ys, Usable M .list xs → Usable M .list ys →
    ∀ pos, (writeWindow xs.length i (Int.ofNat ys.length)).allows choice pos →
    ∀ z, M.rel h [g.pack xs,ri.encode i,g.pack ys] z ↔
      Seen pos (fun start => g.pack (replaceRows xs ys start)) z
  fill : ∀ r (g : Library sig M .list r) h s t,
    Named sig h [r.sort,s,t,item] r.sort "LIST.fill" →
    domainName? sig s = some integers.hook → domainName? sig t = some integers.hook →
    ∀ (ri : Representation integers M s) (rn : Representation integers M t)
      xs i n x, Usable M .list xs → M.carrier item x →
    ∀ pos, (writeWindow xs.length i n).allows choice pos →
    ∀ z, M.rel h [g.pack xs,ri.encode i,rn.encode n,x] z ↔
      Seen pos (fun start => g.pack (replaceRows xs (List.replicate n.toNat (x,x)) start)) z

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}

private theorem consArgs {p : Pat} {ps : List Pat} {x : M.Val} {xs : List M.Val}
    (first : Value M ρ p x)
    (rest : ∀ vs, M.denoteArgs KSort.var ρ ps vs ↔ vs = xs) :
    ∀ vs, M.denoteArgs KSort.var ρ (p::ps) vs ↔ vs = x::xs := by
  intro vs
  rw [Model.denoteArgs]
  constructor
  · rintro ⟨y,ys,rfl,hy,hys⟩
    rw [← (first y).mp hy, (rest ys).mp hys]
  · intro eq
    exact ⟨x,xs,eq,(first x).mpr rfl,(rest xs).mpr rfl⟩

private theorem four {p q d t : Pat} {x y w v : M.Val}
    (px : Value M ρ p x) (qy : Value M ρ q y) (dw : Value M ρ d w) (tv : Value M ρ t v)
    (h : Head) (z : M.Val) :
    M.denotes ρ (.app h [p,q,d,t]) z ↔ M.rel h [x,y,w,v] z := by
  have empty : ∀ vs, M.denoteArgs KSort.var ρ [] vs ↔ vs = [] := fun _ => Iff.rfl
  have args := consArgs px (consArgs qy (consArgs dw (consArgs tv empty)))
  rw [Model.denotes,Model.denote,Head.subst_id]
  constructor
  · rintro ⟨vs,hv,rel⟩
    rw [(args vs).mp hv] at rel
    exact rel
  · exact fun rel => ⟨_, (args _).mpr rfl,rel⟩

def withWord (u : Runtime) (s : KSort) (text : String)
    (use : (w : Nat) → BitVec w → Result) : Result :=
  match MInt.width? u.sig u.rs s with
  | none => .unknown
  | some w => match MInt.parse? u.rs w text with
    | none => .unknown
    | some i => use w i

theorem withWord_correct (b : Basis u choice M ρ c) {s : KSort} {text : String}
    {use : (w : Nat) → BitVec w → Result}
    (step : ∀ w, MInt.Width u.sig choice s w → ∀ i : BitVec w,
      Scalar.Spells (MInt.words w choice) text i → CorrectResult M ρ c (use w i)) :
    CorrectResult M ρ c (withWord u s text use) := by
  unfold withWord
  split
  · exact True.intro
  next w width =>
    split
    · exact True.intro
    next i found =>
      exact step w (MInt.width_sound b.selected width) i (MInt.spells b.selected found)

/-- t456 reads a get index as unsigned, even with the high bit set. -/
def getWord (u : Runtime) (c : Call) : Result :=
  match c.op.args, c.args with
  | [t,s], [p,.dv v text] =>
    if v = s ∧ c.op.result = item then
      withRole u .list t fun r =>
      withWord u s text fun _ i =>
      input u .list r p fun xs =>
        match xs[i.toNat]? with
        | some row => .value row.1
        | none => if absentWord u.rs then .undefined else .unknown
    else .unknown
  | _, _ => .unknown

theorem getWord_correct (b : Basis u choice M ρ c) (laws : WriteLaws u.sig choice M)
    (hk : c.key = "LIST.getMInt") : CorrectResult M ρ c (getWord u c) := by
  unfold getWord
  split
  next t s p v text types args =>
    split
    next ok =>
      obtain ⟨rfl, out⟩ := ok
      apply withRole_correct b
      intro r sort g
      subst t
      apply withWord_correct b
      intro w width i parsed
      obtain ⟨rep, law⟩ := laws.getWord _ g _ _ (named_for b.checked types out hk) w width
      have key := parsed.denotes rep ρ
      apply input_correct b g
      intro xs ready good val
      have atIndex := law _ good i
      simp only [liftRows, List.getElem?_map] at atIndex
      cases found : xs[i.toNat]? with
      | none =>
        simp only [found, Option.map_none] at atIndex
        dsimp only
        split
        next absent =>
          rintro ⟨z,hz⟩
          rw [args] at hz
          have h := (atIndex z (fun _ => absentWord_sound b.selected absent)).mp
            ((val.binary key _ z).mp hz)
          simp at h
        · exact True.intro
      | some row =>
        have accept := (ready row (List.mem_of_getElem? found)).1
        simp only [found, Option.map_some] at atIndex
        intro z
        rw [args]
        apply (val.binary key _ z).trans
        unfold liftRows
        rw [atIndex z (by simp), b.atoms.exactValue _ accept]
        simp
    · exact True.intro
  · exact True.intro

def updateWord (u : Runtime) (c : Call) : Result :=
  match c.args with
  | [p,.dv s text,q] =>
    if c.op.args = [c.op.result,s,item] ∧ u.accept q = true then
      withRole u .list c.op.result fun r =>
      withWord u s text fun _ i =>
      input u .list r p fun xs =>
        if i.toNat < xs.length then
          if i.msb = false ∨ (wordRange.key,"unsigned-index") ∈ u.rs ∨
              (wordRange.key,"unsigned-index-else-none") ∈ u.rs then
            More.emit u .list r (replaceRows xs [(q,q)] i.toNat)
          else .unknown
        else if absentWord u.rs then .undefined else .unknown
    else .unknown
  | _ => .unknown

theorem updateWord_correct (b : Basis u choice M ρ c) (laws : WriteLaws u.sig choice M)
    (hk : c.key = "LIST.updateMInt") : CorrectResult M ρ c (updateWord u c) := by
  unfold updateWord
  split
  next p s text q args =>
    split
    next ok =>
      obtain ⟨types, accept⟩ := ok
      apply withRole_correct b
      intro r sort g
      rw [← sort] at types
      apply withWord_correct b
      intro w width i parsed
      obtain ⟨rep, law⟩ := laws.updateWord _ g _ _ (named_for b.checked types sort.symm hk) w width
      have key := parsed.denotes rep ρ
      have replacement : Value M ρ q (b.atoms.value q) := b.atoms.exactValue _ accept
      apply input_correct b g
      intro xs _ good val
      have atIndex := law _ good i _ (b.atoms.typed _ accept)
      simp only [liftRows_length] at atIndex
      split
      next inside =>
        split
        next active =>
          have result := atIndex (fun _ => active.imp_right fun h =>
            h.imp (fun a => b.selected _ _ a) (fun a => b.selected _ _ a))
            (fun bad => False.elim (bad inside))
          apply More.emit_correct b g
          intro _ z
          rw [args]
          apply (RangeMap.Runtime.ternary val key replacement _ z).trans
          rw [result, lift_replace, and_iff_right inside]
          rfl
        · exact True.intro
      next outside =>
        split
        next absent =>
          have result := atIndex (fun bad => False.elim (outside bad))
            (fun _ => absentWord_sound b.selected absent)
          rintro ⟨z,hz⟩
          rw [args] at hz
          exact outside ((result z).mp ((RangeMap.Runtime.ternary val key replacement _ z).mp hz)).1
        · exact True.intro
    · exact True.intro
  · exact True.intro

def update (u : Runtime) (c : Call) : Result :=
  match c.args with
  | [p,.dv s token,q] =>
    if c.op.args = [c.op.result,s,item] ∧ u.accept q = true then
      withRole u .list c.op.result fun r =>
      number u s token fun i =>
      input u .list r p fun xs =>
        answer u r (writeWindow xs.length i 1) (replaceRows xs [(q,q)])
    else .unknown
  | _ => .unknown

theorem update_correct (b : Basis u choice M ρ c) (laws : WriteLaws u.sig choice M)
    (hk : c.key = "LIST.update") : CorrectResult M ρ c (update u c) := by
  unfold update
  split
  next p s token q args =>
    split
    next ok =>
      obtain ⟨types,hq⟩ := ok
      apply withRole_correct b
      intro r sort g
      rw [← sort] at types
      apply number_correct b
      intro domain ri i vi
      apply input_correct b g
      intro xs _ good val
      apply answer_correct b g
      intro pos accepted z
      have len := liftRows_length b.atoms.value xs
      rw [← len] at accepted
      have key : Value M ρ q (b.atoms.value q) := b.atoms.exactValue _ hq
      have law := laws.update _ g _ _ (named_for b.checked types sort.symm hk)
        domain ri _ i _ good (b.atoms.typed _ hq) pos accepted
      rw [args]
      refine (RangeMap.Runtime.ternary val vi key _ z).trans ?_
      have single : liftRows b.atoms.value [(q,q)] = [(b.atoms.value q,b.atoms.value q)] := rfl
      simpa only [lift_replace,single] using law z
    next => exact True.intro
  next => exact True.intro

def updateAll (u : Runtime) (c : Call) : Result :=
  match c.args with
  | [p,.dv s token,q] =>
    if c.op.args = [c.op.result,s,c.op.result] then
      withRole u .list c.op.result fun r =>
      number u s token fun i =>
      input u .list r p fun xs =>
      input u .list r q fun ys =>
        answer u r (writeWindow xs.length i (Int.ofNat ys.length)) (replaceRows xs ys)
    else .unknown
  | _ => .unknown

theorem updateAll_correct (b : Basis u choice M ρ c) (laws : WriteLaws u.sig choice M)
    (hk : c.key = "LIST.updateAll") : CorrectResult M ρ c (updateAll u c) := by
  unfold updateAll
  split
  next p s token q args =>
    split
    next types =>
      apply withRole_correct b
      intro r sort g
      rw [← sort] at types
      apply number_correct b
      intro domain ri i vi
      apply input_correct b g
      intro xs _ good val
      apply input_correct b g
      intro ys _ good' val'
      apply answer_correct b g
      intro pos accepted z
      have len := liftRows_length b.atoms.value xs
      have len' := liftRows_length b.atoms.value ys
      rw [← len, ← len'] at accepted
      have law := laws.updateAll _ g _ _ (named_for b.checked types sort.symm hk)
        domain ri _ i _ good good' pos accepted
      rw [args]
      refine (RangeMap.Runtime.ternary val vi val' _ z).trans ?_
      simpa only [lift_replace] using law z
    next => exact True.intro
  next => exact True.intro

def fill (u : Runtime) (c : Call) : Result :=
  match c.args with
  | [p,.dv s index,.dv t size,q] =>
    if c.op.args = [c.op.result,s,t,item] ∧ u.accept q = true then
      withRole u .list c.op.result fun r =>
      number u s index fun i =>
      number u t size fun n =>
      input u .list r p fun xs =>
        answer u r (writeWindow xs.length i n)
          (fun start => replaceRows xs (List.replicate n.toNat (q,q)) start)
    else .unknown
  | _ => .unknown

theorem fill_correct (b : Basis u choice M ρ c) (laws : WriteLaws u.sig choice M)
    (hk : c.key = "LIST.fill") : CorrectResult M ρ c (fill u c) := by
  unfold fill
  split
  next p s index t size q args =>
    split
    next ok =>
      obtain ⟨types,hq⟩ := ok
      apply withRole_correct b
      intro r sort g
      rw [← sort] at types
      apply number_correct b
      intro ds ri i vi
      apply number_correct b
      intro dt rn n vn
      apply input_correct b g
      intro xs _ good val
      apply answer_correct b g
      intro pos accepted z
      have len := liftRows_length b.atoms.value xs
      rw [← len] at accepted
      have key : Value M ρ q (b.atoms.value q) := b.atoms.exactValue _ hq
      have law := laws.fill _ g _ _ _ (named_for b.checked types sort.symm hk)
        ds dt ri rn _ i n _ good (b.atoms.typed _ hq) pos accepted
      rw [args]
      refine (four val vi vn key _ z).trans ?_
      simpa only [lift_replace,lift_repeat] using law z
    next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.Collections.Sequence
