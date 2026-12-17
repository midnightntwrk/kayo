import KoreLean.Builtins.Coherence
import KoreLean.Builtins.RangeMap

namespace KoreLean.Builtin.RangeMap.Runtime

open Collections (item named named_sound)
open CheckedCall

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M}

/-- An upper bound on possible integer keys, never a selection of one. -/
def support (u : Runtime) (p : Pat) : Option (List Segment) := do
  if let some i := u.int? p then return [⟨i,i+1,p⟩]
  let .app h [q] := p | none
  let s ← u.sig.result? q
  let r ← roles? u.sig s
  guard (named u.sig h [r.sort] item "RANGEMAP.choice" = true)
  guard ((choiceKind.key,"choice-key") ∈ u.rs ∧ Origin u.sig integers u.source)
  let some xs ← u.read r q | none
  guard (xs ≠ [])
  return xs

theorem support_value (b : Basis u choice M ρ) {p : Pat} (ok : (u.support p).isSome = true) :
    ∃ x, Collections.Value M ρ p x := by
  obtain ⟨xs,ok⟩ := Option.isSome_iff_exists.mp ok
  unfold support at ok
  split at ok
  next i found =>
    obtain ⟨x,v,_⟩ := int_sound b found
    exact ⟨x,v.2⟩
  next =>
    split at ok
    next =>
      obtain ⟨_,_,ok⟩ := bind_some ok
      obtain ⟨r,role,ok⟩ := bind_some ok
      obtain ⟨name,ok⟩ := guard_some ok
      obtain ⟨_,ok⟩ := guard_some ok
      obtain ⟨_ | rows,read,ok⟩ := bind_some ok
      · contradiction
      obtain ⟨ne,_⟩ := guard_some ok
      obtain ⟨g⟩ := b.laws.library _ (roles_sound role).1
      obtain ⟨ready,value⟩ := read_sound b g read
      obtain ⟨x,graph,_⟩ := g.sameChoice _ (named_sound name) _ _ (ready.good b)
        (ready.good b) (by simpa [materialize] using ne) (.refl _)
      exact ⟨x,fun z => (value.unary _ z).trans (graph z)⟩
    next => contradiction

theorem support_sound (b : Basis u choice M ρ) {p : Pat} {xs : List Segment}
    (ok : u.support p = some xs) {z : M.Val} (hz : M.denotes ρ p z) :
    ∃ i, Key u.sig u.source M i z ∧ ∃ x ∈ xs, x.holds i := by
  unfold support at ok
  split at ok
  next i found =>
    obtain ⟨_,v,k⟩ := int_sound b found
    rw [← (v.2 z).mp hz]
    cases Option.some.inj ok
    exact ⟨i,k,_,.head _,Int.le_refl _,by dsimp; omega⟩
  next =>
    split at ok
    next h q =>
      obtain ⟨_,_,ok⟩ := bind_some ok
      obtain ⟨r,role,ok⟩ := bind_some ok
      obtain ⟨name,ok⟩ := guard_some ok
      obtain ⟨⟨sel,src⟩,ok⟩ := guard_some ok
      obtain ⟨_ | rows,read,ok⟩ := bind_some ok
      · contradiction
      obtain ⟨ne,out⟩ := guard_some ok
      cases Option.some.inj out
      obtain ⟨g⟩ := b.laws.library _ (roles_sound role).1
      obtain ⟨ready,value⟩ := read_sound b g read
      obtain ⟨i,_,⟨y,m,held,_⟩,k⟩ := g.boundChoice (b.selected _ _ sel) src _
        (named_sound name) _ (ready.good b) (by simpa [materialize] using ne) z
        ((value.unary _ z).mp hz)
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
      exact ⟨i,k,x,mx,held⟩
    next => contradiction

/-- The integer source has no proper subsorts and reaches only KItem.
    Other unrelated edges in the subsort graph do not matter. -/
def isolated (sig : Signature) (s : KSort) : Bool :=
  sig.axioms.all fun f => f.conventions.all fun
    | .app ⟨"subsort", [a,b]⟩ [] =>
      decide (a.ground = true ∧ b.ground = true ∧ b ≠ s ∧ a ≠ item ∧ (a = s → b = item))
    | _ => true

theorem isolated_edge {sig : Signature} {s a b : KSort} (ok : isolated sig s = true)
    (h : Below sig a b) : b ≠ s ∧ a ≠ item ∧ (a = s → b = item) := by
  induction h with
  | edge e =>
    obtain ⟨f,m,x,y,attr,σ,_,rfl,rfl⟩ := e
    have check := List.all_eq_true.mp (List.all_eq_true.mp ok f m) _ attr
    obtain ⟨gx,gy,h⟩ := of_decide_eq_true check
    rw [KSort.subst_ground σ x gx,KSort.subst_ground σ y gy]
    exact h
  | trans _ _ left right =>
    exact ⟨right.1,left.2.1,fun eq => False.elim (right.2.1 (left.2.2 eq))⟩

/-- The subsort test also works for a held literal. Only the source
    carrier is needed, so decoding the literal would be too restrictive. -/
def foreignKey (u : Runtime) : Pat → Bool
  | .app h [.dv t _] =>
    decide (h = (injection t item).head ∧ u.sig.sortOK [] t = true ∧
      subsorted u.sig t = true ∧ t ≠ item ∧ u.source ≠ item ∧ t ≠ u.source ∧ isolated u.sig u.source = true)
  | _ => false

theorem foreign_excludes (b : Basis u choice M ρ) (one : uniqueInjection u.sig = true)
    {q : Pat} (ok : u.foreignKey q = true) {z : M.Val} (hz : M.denotes ρ q z)
    {i : Int} (key : Key u.sig u.source M i z) : False := by
  unfold foreignKey at ok
  split at ok
  next h t text =>
    obtain ⟨rfl,ty,sub,proper,src,ne,level⟩ := of_decide_eq_true ok
    obtain ⟨origin,r,rel⟩ := key
    rw [Model.denotes,Model.app_unary,Head.subst_id] at hz
    obtain ⟨a,ha,hit⟩ := hz
    rw [Model.denote,KSort.subst_id] at ha
    have typed := b.sorted.tokens t text ty a ha
    obtain ⟨_,_,ws,wt,_⟩ := b.laws.injections.overlap _ _ _ origin.below
      (subsorted_below origin.2.2.1 sub) one _ _ _ ((r.carrier _).mpr ⟨i,rfl⟩) typed
      (.inr ⟨src,rel⟩) (.inr ⟨proper,hit⟩)
    rcases ws with e|e
    · exact wt.elim (fun f => ne (f.symm.trans e)) (fun f => proper ((isolated_edge level f).2.2 e))
    · exact (isolated_edge level e).1 rfl
  next => contradiction

def apartKeys (u : Runtime) (p q : Pat) : Bool :=
  uniqueInjection u.sig && match u.support p with
  | none => false
  | some xs => match u.support q with
    | none => u.foreignKey q
    | some ys => xs.all fun x => ys.all fun y => decide (x.hi ≤ y.lo ∨ y.hi ≤ x.lo)

theorem apartKeys_sound (b : Basis u choice M ρ) {p q : Pat} (ok : u.apartKeys p q = true)
    {z : M.Val} (left : M.denotes ρ p z) (right : M.denotes ρ q z) : False := by
  obtain ⟨one,ok⟩ := Bool.and_eq_true_iff.mp ok
  split at ok
  · contradiction
  next xs ha =>
    obtain ⟨i,k,x,m,hx⟩ := support_sound b ha left
    split at ok
    · exact foreign_excludes b one ok right k
    next ys hb =>
      obtain ⟨j,l,y,n,hy⟩ := support_sound b hb right
      obtain ⟨src,r,rel⟩ := k
      obtain ⟨_,s,act⟩ := l
      rw [Representation.unique Bytes.intCodec s r] at act
      have eq := b.laws.injections.mono _ _ src.below one _ _ (Collections.source_arg r i)
        (Collections.source_arg r j) z rel act
      cases r.injective _ _ (List.cons.inj eq).1
      exact apart_excludes (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok x m) y n)) hx hy

/-- Compare two bindings on a common proper interval. Use only the
    library graph at the declared sort, independent of injective marks. -/
def apartBindings (u : Runtime) (p q : Pat) : Bool :=
  match p,q with
  | .app h [.app g [a,b],.dv s v], .app k [d,.dv t w] =>
    match u.sig.result? p, u.int? a, u.int? b, Bytes.intCodec.read v, Bytes.intCodec.read w with
    | some r, some i, some j, some x, some y =>
      decide (k = h ∧ d = .app g [a,b] ∧ s = u.source ∧ t = u.source ∧ u.source ≠ item ∧
        i < j ∧ x ≠ y ∧ uniqueInjection u.sig = true ∧
        (Collections.declaredSort.key,"hook-carries") ∈ u.rs ∧
        domainName? u.sig r = some "RANGEMAP.RangeMap" ∧
        named u.sig h [rangeSort,u.source] r "RANGEMAP.elementRng" = true ∧
        rangeHead u.sig u.rs g = true)
    | _,_,_,_,_ => false
  | _,_ => false

theorem apartBindings_sound (b : Basis u choice M ρ) {p q : Pat}
    (ok : u.apartBindings p q = true) {z : M.Val}
    (left : M.denotes ρ p z) (right : M.denotes ρ q z) : False := by
  unfold apartBindings at ok
  split at ok
  next h g lo hi s v k d t w =>
    split at ok
    next r i j x y _ low high xv yw =>
      obtain ⟨rfl,rfl,rfl,rfl,proper,lt,ne,one,reading,dom,name,mark⟩ := of_decide_eq_true ok
      obtain ⟨a,va,ka⟩ := int_sound b low
      obtain ⟨e,ve,ke⟩ := int_sound b high
      obtain ⟨interval,graph,sep⟩ := b.laws.declaredBinding _ dom (b.selected _ _ reading)
        one proper _ _ (named_sound name) (rangeHead_sound b.selected mark) _ _ lt _ _ ka ke
      have val : Collections.Value M ρ (.app g [lo,hi]) interval :=
        fun z => (Collections.Value.binary va.2 ve.2 g z).trans (graph z)
      obtain ⟨ri⟩ := b.laws.ints _ ka.1.2.1 ka.1.1
      have l : Collections.Value M ρ (.dv u.source v) (ri.encode x) :=
        (Bytes.intCodec.parsed _ _ xv).denotes ri ρ
      have r' : Collections.Value M ρ (.dv u.source w) (ri.encode y) :=
        (Bytes.intCodec.parsed _ _ yw).denotes ri ρ
      exact ne (ri.injective _ _ (sep _ _ ((ri.carrier _).mpr ⟨x,rfl⟩)
        ((ri.carrier _).mpr ⟨y,rfl⟩) z ((val.binary l _ z).mp left) ((val.binary r' _ z).mp right)))
    next => contradiction
  next => contradiction

end KoreLean.Builtin.RangeMap.Runtime
