import KoreLean.Builtins.Equality.Singleton

namespace KoreLean.Builtin.Equality

open Collections (Value)

def Runtime.tokenApart (u : Runtime) (s : KSort) (x y : String) : Bool :=
  if Text.hookless u.sig s && u.rs.contains (Text.tokenPoint.key,"distinct-elements") then
    x != y
  else match u.scalar.scalar? s x, u.scalar.scalar? s y with
    | some a, some b => a != b
    | _, _ => false

mutual
  def Runtime.apart (u : Runtime) : Pat → Pat → Bool
    | .dv s x, .dv t y => s == t && u.tokenApart s x y
    | .app h ps, .app k qs =>
      if h = k then u.cache.injectiveEvidence h && u.scalar.unrestricted h && u.apartArgs ps qs
      else u.cache.separate h k
    | _, _ => false

  def Runtime.apartArgs (u : Runtime) : List Pat → List Pat → Bool
    | p :: ps, q :: qs => u.apart p q || u.apartArgs ps qs
    | _, _ => false
end

mutual
  def Runtime.agree (u : Runtime) : Pat → Pat → Bool
    | .dv s x, .dv t y => s == t && u.sig.sortOK [] s &&
      (u.scalar.scalar? s x).any fun a => u.scalar.scalar? t y == some a
    | .app h ps, .app k qs => h == k && u.agreeArgs ps qs
    | p, q => p == q

  def Runtime.agreeArgs (u : Runtime) : List Pat → List Pat → Bool
    | [], [] => true
    | p :: ps, q :: qs => u.agree p q && u.agreeArgs ps qs
    | _, _ => false
end

def Runtime.compare (u : Runtime) (p q : Pat) : Option Bool :=
  if p = q then some true else if u.agree p q then some true else if u.apart p q then some false else none

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M}

theorem Basis.token_apart (b : Basis u choice M ρ) {s : KSort} {x y : String}
    (valid : u.sig.sortOK [] s = true) (ok : u.tokenApart s x y = true)
    (z : M.Val) (left : M.token s x z) (right : M.token s y z) : False := by
  unfold Runtime.tokenApart at ok
  split at ok
  next active =>
    obtain ⟨sort,sel⟩ := Bool.and_eq_true_iff.mp active
    have selected := b.selected _ _ (List.contains_iff_mem.mp sel)
    obtain ⟨g⟩ := b.laws.tokens.token (Or.inl selected) s sort
    have eq := ((g.literal x z).mp left).trans ((g.literal y z).mp right).symm
    exact (bne_iff_ne.mp ok) (g.distinct selected x y eq)
  next =>
    split at ok
    next a a' hx hy => exact b.tokenFacts.apart valid hx hy (bne_iff_ne.mp ok) z left right
    next => contradiction

mutual
  theorem Basis.apart (b : Basis u choice M ρ) {p q : Pat} {s : KSort}
      (left : p.every (P1.nodeOK u.sig []) = true)
      (right : q.every (P1.nodeOK u.sig []) = true)
      (sp : u.sig.result? p = some s) (sq : u.sig.result? q = some s)
      (ok : u.apart p q = true) (z : M.Val)
      (hp : M.denotes ρ p z) (hq : M.denotes ρ q z) : False := by
    cases p with
    | dv t x =>
      cases q with
      | dv v y =>
        have valid : u.sig.sortOK [] t = true := P1.checked_local left (.head _)
        rw [Runtime.apart] at ok
        obtain ⟨sort,test⟩ := Bool.and_eq_true_iff.mp ok
        have same := eq_of_beq sort
        subst v
        rw [Model.denotes, Model.denote, KSort.subst_id] at hp hq
        exact b.token_apart valid test z hp hq
      | _ => exact Bool.false_ne_true ok
    | app h ps =>
      cases q with
      | app k qs =>
        obtain ⟨ts, ph, hs, args, kids⟩ := P1.checked_app left sp
        obtain ⟨us, pk, ks, rest, others⟩ := P1.checked_app right sq
        have f : Written.Profiled u.sig ⟨h,ts,s⟩ := ⟨ph,hs⟩
        have g : Written.Profiled u.sig ⟨k,us,s⟩ := ⟨pk,ks⟩
        rw [Model.denotes, Model.denote, Head.subst_id] at hp hq
        obtain ⟨xs,ys,x⟩ := hp
        obtain ⟨zs,ws,y⟩ := hq
        have tx := b.sorted.args_of_every ps ts kids args ρ b.typed xs ys
        have tz := b.sorted.args_of_every qs us others rest ρ b.typed zs ws
        rw [Runtime.apart] at ok
        split at ok
        next same =>
          subst k
          have eq : ts = us := (Prod.mk.inj (Option.some.inj (ph.symm.trans pk))).1
          subst us
          obtain ⟨inj,sep⟩ := Bool.and_eq_true_iff.mp ok
          have sameArgs := b.laws.heads.2.1 _ f (Bool.and_eq_true_iff.mp inj).1 xs zs tx tz z x y
          subst zs
          exact b.apartArgs kids others args rest sep xs ys ws
        next =>
          exact b.laws.heads.2.2.1 _ _ f g rfl ok z ⟨xs,tx,x⟩ ⟨zs,tz,y⟩
      | _ => exact Bool.false_ne_true ok
    | _ => cases q <;> exact Bool.false_ne_true ok

  theorem Basis.apartArgs (b : Basis u choice M ρ) {ps qs : List Pat} {ts : List KSort}
      (left : ∀ p ∈ ps, p.every (P1.nodeOK u.sig []) = true)
      (right : ∀ q ∈ qs, q.every (P1.nodeOK u.sig []) = true)
      (sp : P1.argumentsOK u.sig ps ts = true) (sq : P1.argumentsOK u.sig qs ts = true)
      (ok : u.apartArgs ps qs = true) (xs : List M.Val)
      (hp : M.denoteArgs KSort.var ρ ps xs) (hq : M.denoteArgs KSort.var ρ qs xs) : False := by
    cases ps with
    | nil => simp [Runtime.apartArgs] at ok
    | cons p ps =>
      cases qs with
      | nil => simp [Runtime.apartArgs] at ok
      | cons q qs =>
        cases ts with
        | nil => simp [P1.argumentsOK] at sp
        | cons t ts =>
          obtain ⟨pType,pt⟩ := P1.checked_args_cons sp
          obtain ⟨qType,qt⟩ := P1.checked_args_cons sq
          rw [Model.denoteArgs] at hp hq
          obtain ⟨v,vs,rfl,pv,pvs⟩ := hp
          obtain ⟨w,ws,eq,qw,qws⟩ := hq
          cases eq
          rw [Runtime.apartArgs,Bool.or_eq_true] at ok
          rcases ok with a | tail
          · exact b.apart (left p (.head _)) (right q (.head _)) pType qType a _ pv qw
          · exact b.apartArgs (fun y h => left y (.tail _ h))
              (fun y h => right y (.tail _ h)) pt qt tail _ pvs qws
end

mutual
  theorem Basis.agree (b : Basis u choice M ρ) {p q : Pat} (ok : u.agree p q = true) :
      SameRegion (M.denotes ρ p) (M.denotes ρ q) := by
    unfold Runtime.agree at ok
    split at ok
    next s x t y =>
      obtain ⟨h, read⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨eq,ty⟩ := Bool.and_eq_true_iff.mp h
      obtain rfl := eq_of_beq eq
      obtain ⟨a, hx, hy⟩ := (Option.any_eq_true _ _).mp read
      intro z
      rw [Model.denotes,Model.denotes,Model.denote,Model.denote,KSort.subst_id]
      exact (b.tokenFacts.agree ty hx (eq_of_beq hy)).mpr rfl z
    next h ps k qs =>
      obtain ⟨eq,args⟩ := Bool.and_eq_true_iff.mp ok
      obtain rfl := eq_of_beq eq
      intro z
      rw [Model.denotes,Model.denotes,Model.denote,Model.denote]
      exact exists_congr fun xs => and_congr_left' (b.agreeArgs args xs)
    next =>
      rw [eq_of_beq ok]
      exact fun _ => Iff.rfl

  theorem Basis.agreeArgs (b : Basis u choice M ρ) {ps qs : List Pat}
      (ok : u.agreeArgs ps qs = true) (xs : List M.Val) :
      M.denoteArgs KSort.var ρ ps xs ↔ M.denoteArgs KSort.var ρ qs xs := by
    cases ps with
    | nil => cases qs <;> first | exact Iff.rfl | contradiction
    | cons p ps =>
      cases qs with
      | nil => contradiction
      | cons q qs =>
        rw [Runtime.agreeArgs, Bool.and_eq_true] at ok
        rw [Model.denoteArgs, Model.denoteArgs]
        exact exists_congr fun v => exists_congr fun vs => and_congr_right' (and_congr
          (b.agree ok.1 v) (b.agreeArgs ok.2 vs))
end

theorem Basis.compare (b : Basis u choice M ρ) {p q : Pat} {s : KSort}
    {x y : M.Val} {result : Bool}
    (lp : u.accept s p = true) (lq : u.accept s q = true)
    (ok : u.compare p q = some result) (px : Value M ρ p x) (qy : Value M ρ q y) :
    result = true ↔ x = y := by
  unfold Runtime.compare at ok
  split at ok
  next eq =>
    subst q
    exact ⟨fun _ => (px y).mp ((qy y).mpr rfl),fun _ => (Option.some.inj ok).symm⟩
  next =>
    split at ok
    next same =>
      exact ⟨fun _ => (px y).mp ((b.agree same y).mpr ((qy y).mpr rfl)),
        fun _ => (Option.some.inj ok).symm⟩
    next =>
      split at ok
      next sep =>
        rw [← Option.some.inj ok]
        refine ⟨fun h => by contradiction, ?_⟩
        intro eq
        subst y
        obtain ⟨sp,hp,_⟩ := of_decide_eq_true lp
        obtain ⟨sq,hq,_⟩ := of_decide_eq_true lq
        exact False.elim (b.apart hp hq sp sq sep x ((px x).mpr rfl) ((qy x).mpr rfl))
      next => contradiction

end KoreLean.Builtin.Equality
