import KoreLean.Builtins.Collections.More.Select

/-! A finite set can be observed even if the signature has no empty-set
    constructor. In particular a difference can be empty. -/
namespace KoreLean.Builtin.Collections.More.Cardinality

structure Graph (sig : Signature) (M : Model) (s : KSort) where
  pack : Rows M.Val → M.Val
  single : ∀ h, Named sig h [item] s "SET.element" → ∀ x, M.carrier item x →
    ∀ z, M.rel h [x] z ↔ pack [(x,x)] = z
  join : ∀ h, Named sig h [s,s] s "SET.concat" →
    ∀ xs ys, Usable M .set (xs ++ ys) →
    ∀ z, M.rel h [pack xs,pack ys] z ↔ pack (xs ++ ys) = z
  difference : ∀ h, Named sig h [s,s] s "SET.difference" →
    ∀ xs ys zs, Usable M .set xs → Usable M .set ys → Usable M .set zs →
    (∀ e, e ∈ zs ↔ e ∈ xs ∧ e ∉ ys) →
    ∀ z, M.rel h [pack xs,pack ys] z ↔ pack zs = z
  size : ∀ h t, Named sig h [s] t "SET.size" → domainName? sig t = some integers.hook →
    ∀ (ri : Representation integers M t) xs, Usable M .set xs →
    ∀ z, M.rel h [pack xs] z ↔ ri.encode (Int.ofNat xs.length) = z

def Laws (sig : Signature) (M : Model) : Prop :=
  ∀ s, domainName? sig s = some "SET.Set" → ∀ h t, Named sig h [s] t "SET.size" →
    ∀ e, element? sig s = some e → Named sig e [item] s "SET.element" → Nonempty (Graph sig M s)

def parse (u : Runtime) (s : KSort) : Nat → Pat → Option (Rows Pat)
  | 0,_ => none
  | n+1,p =>
    match p with
    | .app h [x] =>
      if named u.sig h [item] s "SET.element" ∧ u.accept x then some [(x,x)] else none
    | .app h [l,r] => do
      guard (named u.sig h [s,s] s "SET.concat")
      let xs ← parse u s n l
      let ys ← parse u s n r
      return xs ++ ys
    | _ => none

def rows (u : Runtime) (s : KSort) (p : Pat) :=
  parse u s (p.fold fun _ ns => ns.foldl max 0 + 1) p

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M}
  {c : Call} {s : KSort} {p : Pat} {xs : Rows Pat}

theorem parse_sound (b : Basis u choice M ρ c) (g : Graph u.sig M s) {fuel : Nat}
    (ok : parse u s fuel p = some xs) :
    Ready .set (fun x => u.accept x = true) xs ∧
    (Valid .set (liftRows b.atoms.value xs) → Value M ρ p (g.pack (liftRows b.atoms.value xs))) := by
  induction fuel generalizing p xs with
  | zero => contradiction
  | succ fuel ih =>
    unfold parse at ok
    split at ok
    next h x =>
      split at ok
      next test =>
        obtain ⟨mark,hx⟩ := test
        cases ok
        have vx : Value M ρ x (b.atoms.value x) := b.atoms.exactValue _ hx
        exact ⟨by simp [Ready,hx],fun _ z => (vx.unary _ z).trans
          (g.single _ (named_sound mark) _ (b.atoms.typed _ hx) z)⟩
      next => contradiction
    next h l r =>
      obtain ⟨mark,rest⟩ := CheckedCall.guard_some ok
      obtain ⟨left,hl,rest⟩ := CheckedCall.bind_some rest
      obtain ⟨right,hr,eq⟩ := CheckedCall.bind_some rest
      obtain rfl : left ++ right = xs := Option.some.inj eq
      obtain ⟨rl,vl⟩ := ih hl
      obtain ⟨rr,vr⟩ := ih hr
      have ready : Ready .set (fun x => u.accept x = true) (left ++ right) :=
        fun e he => (List.mem_append.mp he).elim (rl e) (rr e)
      refine ⟨ready,?_⟩
      have lift : liftRows b.atoms.value (left ++ right) =
          liftRows b.atoms.value left ++ liftRows b.atoms.value right := List.map_append
      have ty := b.atoms.ready ready
      rw [lift] at ty ⊢
      intro valid z
      exact ((vl valid.parts.1).binary (vr valid.parts.2) _ z).trans
        (g.join _ (named_sound mark) _ _ ⟨ty,valid⟩ z)
    next => contradiction

def size (u : Runtime) (c : Call) : Result :=
  match c.op.args,c.args with
  | [s],[.app h [p,q]] =>
    match element? u.sig s,
        rows u s p, rows u s q with
    | some e,some xs,some ys =>
      if domainName? u.sig s = some "SET.Set" ∧ named u.sig e [item] s "SET.element" = true ∧
          domainName? u.sig c.op.result = some integers.hook ∧
          named u.sig h [s,s] s "SET.difference" = true ∧
          status .set u.cmp xs = some true ∧ status .set u.cmp ys = some true then
        match select u.cmp .pair false ys xs with
        | some zs =>
          if status .set u.cmp zs = some true ∧ zs.all (fun x => u.accept x.1 && x.1 == x.2) = true
          then .value (.dv c.op.result (toString (Int.ofNat zs.length))) else .unknown
        | none => .unknown
      else .unknown
    | _,_,_ => .unknown
  | _,_ => .unknown

theorem size_correct (b : Basis u choice M ρ c) (laws : Laws u.sig M)
    (key : c.key = "SET.size") : CorrectResult M ρ c (size u c) := by
  unfold size
  split
  next s h p q types args =>
    split
    next e xs ys mark left right =>
      split
      next checks =>
        obtain ⟨set,el,dom,op,l,r⟩ := checks
        have sz := named_for b.checked types rfl key
        obtain ⟨g⟩ := laws s set _ _ sz e mark (named_sound el)
        obtain ⟨rx,vx⟩ := parse_sound b g left
        obtain ⟨ry,vy⟩ := parse_sound b g right
        have ax := (status_sound b.atoms rx l).mp rfl
        have ay := (status_sound b.atoms ry r).mp rfl
        split
        next zs selected =>
          split
          next result =>
            have rz : Ready .set (fun p => u.accept p = true) zs := by
              intro x hx
              obtain ⟨ok,same⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp result.2 x hx)
              have eq := eq_of_beq same
              exact ⟨ok,eq ▸ ok,fun _ => eq⟩
            have az := (status_sound b.atoms rz result.1).mp rfl
            have good := And.intro (b.atoms.ready rz) az
            have diff := g.difference _ (named_sound op) _ _ _ ⟨b.atoms.ready rx,ax⟩
              ⟨b.atoms.ready ry,ay⟩ good (select_correct b.atoms ry (ay.resolve_left (by decide)) rx selected)
            have value : Value M ρ (.app h [p,q]) (g.pack (liftRows b.atoms.value zs)) :=
              fun z => ((vx ax).binary (vy ay) _ z).trans (diff z)
            obtain ⟨ri⟩ := b.laws.ints _ b.checked.output dom
            have law := g.size _ _ sz dom ri _ good
            rw [liftRows_length] at law
            intro z
            rw [args]
            exact (value.unary _ z).trans ((law z).trans
              ((Scalar.Spells.printInt _).denotes ri ρ z).symm)
          next => exact True.intro
        next => exact True.intro
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.Collections.More.Cardinality
