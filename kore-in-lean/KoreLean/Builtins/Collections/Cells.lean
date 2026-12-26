import KoreLean.Builtins.Equality.Deep
import KoreLean.Builtins.Collections.Meet

/-! t405 (5), t39. A cell collection's unit, element and concatenation
    have the values of a Map or Set at the element's own cell sorts. Keys
    and instances are read by the request's equality reader at those sorts.
    No other hook is stated at such a sort. -/

namespace KoreLean.Builtin.Collections.Cells

open Meet (Shape Spec Entry Good Reading)
open CheckedCall

abbrev Env := Equality.Runtime

variable {u : Env} {choice : Choice} {M : Model} {ρ : Valuation M} {f : Shape}
  {v : Pat → M.Val}

def form (k : Kind) (r : Roles) : List KSort → Option Shape
  | [key, val] => if k = .map then some ⟨k, r, key, val⟩ else none
  | [x] => if k = .set then some ⟨k, r, x, x⟩ else none
  | _ => none

/-- The roles of a cell collection's sort with its declared element sorts. -/
def shapeFor? (sig : Signature) (rs : Readings) (k : Kind) (s : KSort) (mode : String := "hook-carries") : Option Shape := do
  guard (domainName? sig s == some k.hook)
  let attrs ← attributes? sig s
  let unit ← resolveRole sig k s attrs "unit" []
  let e ← reference? attrs "element"
  let c ← resolveRole sig k s attrs "concat" [s,s]
  let args ← (sig.profile? e).map Prod.fst
  let f ← form k ⟨s, unit, e, c⟩ args
  guard (e ≠ c ∧ named sig unit [] s (k.tag ++ ".unit") = true ∧
    named sig e f.elemArgs s (k.tag ++ ".element") = true ∧
    named sig c [s, s] s (k.tag ++ ".concat") = true ∧
    CellCollection.recognizes (sortDecls sig) sig.declarations f.val s = true ∧
    sig.profile? e = some (f.elemArgs, s) ∧ sig.profile? c = some ([s, s], s) ∧
    (k = .map ∨ (declaredSort.key, mode) ∈ rs))
  return f

def shape? (u : Env) (k : Kind) (s : KSort) (mode : String := "hook-carries") : Option Shape :=
  shapeFor? u.sig u.rs k s mode

theorem shape_eq (u : Env) (k : Kind) (s : KSort) (mode : String) :
    shape? u k s mode = shapeFor? u.sig u.rs k s mode := rfl

structure Fine (u : Env) (choice : Choice) (k : Kind) (s : KSort) (f : Shape) (mode : String) : Prop where
  kind : f.kind = k
  sort : f.roles.sort = s
  nonlist : f.kind ≠ .list
  known : Known u.sig f.kind f.roles
  cell : Cell u.sig choice f mode
  elemP : u.sig.profile? f.roles.elem = some (f.elemArgs, f.roles.sort)
  concatP : u.sig.profile? f.roles.concat = some ([f.roles.sort, f.roles.sort], f.roles.sort)

theorem form_sound {k : Kind} {r : Roles} {args : List KSort} (ok : form k r args = some f) :
    f.kind = k ∧ f.roles = r ∧ (k = .map ∨ (k = .set ∧ f.val = f.key)) := by
  unfold form at ok
  split at ok
  · split at ok
    next map => cases ok; exact ⟨rfl, rfl, .inl map⟩
    next => contradiction
  · split at ok
    next set => cases ok; exact ⟨rfl, rfl, .inr ⟨set, rfl⟩⟩
    next => contradiction
  · contradiction

theorem shape_sound {mode : String} {k : Kind} {s : KSort} (ext : ExtendsReadings choice u.rs)
    (ok : shape? u k s mode = some f) : Fine u choice k s f mode := by
  unfold shape? shapeFor? at ok
  obtain ⟨domain, rest⟩ := guard_some ok
  obtain ⟨attrs, ha, rest⟩ := bind_some rest
  obtain ⟨unit, hu, rest⟩ := bind_some rest
  obtain ⟨e, he, rest⟩ := bind_some rest
  obtain ⟨c, hc, rest⟩ := bind_some rest
  obtain ⟨args, _, rest⟩ := bind_some rest
  obtain ⟨g, formed, rest⟩ := bind_some rest
  obtain ⟨⟨apart, nu, ne, nc, scope, pe, pc, reading⟩, result⟩ := guard_some rest
  obtain rfl : g = f := Option.some.inj result
  obtain ⟨kind, roles, shape⟩ := form_sound formed
  obtain ⟨gk, gr, key, val⟩ := g
  change gk = k at kind
  change gr = ⟨s, unit, e, c⟩ at roles
  subst kind roles
  have nonlist : gk ≠ .list := by
    rcases shape with map | ⟨set, _⟩
    · rw [map]; exact fun h => nomatch h
    · rw [set]; exact fun h => nomatch h
  refine ⟨rfl, rfl, nonlist, ?_, ⟨?_, ?_, named_sound ne⟩, pe, pc⟩
  · exact ⟨eq_of_beq domain, ⟨attrs, ha, hu, he, hc⟩, named_sound nu, ⟨_, named_sound ne⟩,
      named_sound nc, apart⟩
  · rcases shape with map | ⟨set, same⟩
    · exact .inl map
    · refine .inr ⟨set, same, ?_⟩
      rcases reading with map | carried
      · exact absurd (set.symm.trans map) (fun h => nomatch h)
      · exact ext _ _ carried
  · exact (CellCollection.recognizes_iff _ _ _ _).mp scope

/-- The payload of a cell map can contain other library collections,
    for example a storage map inside an account cell. -/
def payload (u : Env) (s : KSort) (p : Pat) : Bool :=
  decide (u.sig.result? p = some s ∧ p.every (P1.nodeOK u.sig []) = true ∧
    Equality.Deep.single u p = true)

def unpack (u : Env) (f : Shape) : Nat → Pat → Option (Rows Pat)
  | 0, _ => none
  | fuel + 1, p =>
    match p with
    | .app h [] => if h = f.roles.unit then some [] else none
    | .app h [a] =>
      if h = f.roles.elem ∧ f.kind ≠ .map ∧ u.accept f.key a = true then some [(a,a)] else none
    | .app h [a,b] =>
      if h = f.roles.concat then do
        let xs ← unpack u f fuel a
        let ys ← unpack u f fuel b
        return xs ++ ys
      else if h = f.roles.elem ∧ f.kind = .map ∧ u.accept f.key a = true ∧
          payload u f.val b = true then some [(a,b)]
      else none
    | _ => none

def unpackFast (u : Env) (f : Shape) : Nat → Pat → Option (Rows Pat) :=
  unpackSpine f.roles.concat (collectionLeaf f.kind f.roles (u.accept f.key) (payload u f.val))

@[csimp] theorem unpack_eq_fast : unpack = unpackFast := by
  funext u f n p
  symm
  apply unpackSpine_eq _ _ _ (fun _ => rfl) _ n p
  intro fuel p
  cases p with
  | app h ps =>
    rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨c, ps⟩⟩⟩
    · rfl
    · rfl
    · by_cases eq : h = f.roles.concat <;> simp [unpack, spineChildren, collectionLeaf, eq]
    · rfl
  | _ => rfl

def read (u : Env) (f : Shape) (p : Pat) : Option (Rows Pat) :=
  unpack u f (p.fold (fun _ ns => ns.foldl max 0 + 1)) p

def apartKeys (cmp : Pat → Pat → Option Bool) : List Pat → Bool
  | [] => true
  | k :: ks => ks.all (fun j => cmp k j == some false) && apartKeys cmp ks

def clash (cmp : Pat → Pat → Option Bool) : List Pat → Bool
  | [] => false
  | k :: ks => ks.any (fun j => cmp k j == some true) || clash cmp ks

/-- A concatenation with distinct keys is one collection, written in the
    order of its keys. A repeated key leaves it no value. -/
def normalize (u : Env) (k : Kind) (c : Call) : Result :=
  match shape? u k c.op.result with
  | none => .unknown
  | some f =>
    match read u f (.app c.op.head c.args) with
    | none => .unknown
    | some rows =>
      if apartKeys u.compare (rows.map Prod.fst) then
        .singleton (write f.kind f.roles (Runtime.ordered f.kind rows))
      else if clash u.compare (rows.map Prod.fst) then .undefined
      else .unknown

/-- The meet entry of the library collections at a cell collection's sort. -/
def meet (u : Env) (k : Kind) (c : Call) : Result :=
  match c.args with
  | [.app unit [], .bin .conj s p q] =>
    match shape? u k s with
    | none => .unknown
    | some f =>
      match read u f q with
      | none => .unknown
      | some rows =>
        if c.op.head = f.roles.concat ∧ unit = f.roles.unit ∧ q = write f.kind f.roles rows ∧
            apartKeys u.compare (rows.map Prod.fst) = true ∧ rows.length ≤ Meet.width ∧
            u.sig.result? p = some s ∧ p.every (P1.nodeOK u.sig []) = true ∧
            u.sig.result? q = some s ∧ q.every (P1.nodeOK u.sig []) = true then
          match f.solveBounded Meet.reach p rows with
          | some sols => .value (Meet.render s q sols)
          | none => .unknown
        else .unknown
  | _ => .unknown

def dedup (u : Env) (c : Call) : Result :=
  match shape? u .set c.op.result "dedup", c.args with
  | some f, [p,q] =>
    if c.op.head = f.roles.concat ∧ u.accept f.roles.sort p = true ∧
        u.accept f.roles.sort q = true ∧ u.compare p q = some true then .singleton p
    else .unknown
  | _, _ => .unknown

def run (u : Env) (k : Kind) (c : Call) : Result :=
  match meet u k c with
  | .unknown => match normalize u k c with
    | .unknown => dedup u c
    | other => other
  | answer => answer

def Accepts (u : Env) (f : Shape) (e : Pat × Pat) : Prop :=
  u.accept f.key e.1 = true ∧ (if f.kind = .map then payload u f.val e.2 = true else e.1 = e.2)

theorem valuation (M : Model) (ρ : Valuation M) :
    ∃ v : Pat → M.Val, ∀ p x, Value M ρ p x → v p = x := by
  have each : ∀ p, ∃ y, ∀ x, Value M ρ p x → y = x := by
    intro p
    by_cases h : ∃ x, Value M ρ p x
    · obtain ⟨x, hx⟩ := h
      exact ⟨x, fun y hy => (hx y).mp ((hy y).mpr rfl)⟩
    · exact ⟨ρ.elem ⟨"_", item, false⟩, fun x hx => False.elim (h ⟨x, hx⟩)⟩
  exact Classical.axiomOfChoice each

theorem keys_lift {α β : Type} (v : α → β) (rows : Rows α) :
    (liftRows v rows).map Prod.fst = (rows.map Prod.fst).map v := by
  induction rows with
  | nil => rfl
  | cons e rows ih =>
    change v e.1 :: (liftRows v rows).map Prod.fst = v e.1 :: (rows.map Prod.fst).map v
    rw [ih]

theorem apartKeys_sound {α : Type} {cmp : Pat → Pat → Option Bool} {v : Pat → α}
    {keys : List Pat}
    (reflects : ∀ p ∈ keys, ∀ q ∈ keys, ∀ b, cmp p q = some b → (b = true ↔ v p = v q))
    (ok : apartKeys cmp keys = true) : (keys.map v).Nodup := by
  induction keys with
  | nil => exact List.nodup_nil
  | cons k ks ih =>
    rw [apartKeys, Bool.and_eq_true] at ok
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun p hp q hq => reflects p (.tail _ hp) q (.tail _ hq)) ok.2⟩
    intro mem
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp mem
    have test := List.all_eq_true.mp ok.1 j hj
    exact Bool.false_ne_true
      ((reflects k (.head _) j (.tail _ hj) false (eq_of_beq test)).mpr eq.symm)

theorem clash_sound {α : Type} {cmp : Pat → Pat → Option Bool} {v : Pat → α}
    {keys : List Pat}
    (reflects : ∀ p ∈ keys, ∀ q ∈ keys, ∀ b, cmp p q = some b → (b = true ↔ v p = v q))
    (ok : clash cmp keys = true) : ¬ (keys.map v).Nodup := by
  induction keys with
  | nil => exact fun _ => Bool.false_ne_true ok
  | cons k ks ih =>
    rw [clash, Bool.or_eq_true] at ok
    rw [List.map_cons, List.nodup_cons]
    rintro ⟨fresh, rest⟩
    rcases ok with hit | later
    · obtain ⟨j, hj, test⟩ := List.any_eq_true.mp hit
      exact fresh (List.mem_map.mpr ⟨j, hj,
        ((reflects k (.head _) j (.tail _ hj) true (eq_of_beq test)).mp rfl).symm⟩)
    · exact ih (fun p hp q hq => reflects p (.tail _ hp) q (.tail _ hq)) later rest

section Sound

variable (b : Equality.Deep.Values u choice M ρ) (hv : ∀ p x, Value M ρ p x → v p = x)
include b hv

theorem accepted {s : KSort} {p : Pat} (ok : u.accept s p = true) :
    M.carrier s (v p) ∧ Value M ρ p (v p) := by
  obtain ⟨x, typed, val⟩ := b.basis.accepted ok
  rw [hv p x val]
  exact ⟨typed, val⟩

theorem payload_value {s : KSort} {p : Pat} (ok : payload u s p = true) :
    M.carrier s (v p) ∧ Value M ρ p (v p) := by
  obtain ⟨result,typed,one⟩ := of_decide_eq_true ok
  obtain ⟨x,val⟩ := Equality.Deep.value b typed one
  rw [hv p x val]
  exact ⟨b.basis.sorted.of_every _ _ typed result ρ b.basis.typed x ((val _).mpr rfl),val⟩

theorem reflects {rows : Rows Pat} (acc : ∀ e ∈ rows, Accepts u f e) :
    ∀ p ∈ rows.map Prod.fst, ∀ q ∈ rows.map Prod.fst, ∀ r, u.compare p q = some r →
      (r = true ↔ v p = v q) := by
  intro p hp q hq r test
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hq
  have left := (acc e he).1
  have right := (acc g hg).1
  exact b.basis.compare left right test (accepted b hv left).2 (accepted b hv right).2

theorem entry {e : Pat × Pat} (acc : Accepts u f e) :
    (∀ z, M.denotes ρ e.1 z ↔ v e.1 = z) ∧ (∀ z, M.denotes ρ e.2 z ↔ v e.2 = z) ∧
      Entry M f (v e.1, v e.2) ∧ (f.kind ≠ .map → e.1 = e.2) := by
  obtain ⟨left, right⟩ := acc
  have key := accepted b hv left
  by_cases map : f.kind = .map
  · have other : payload u f.val e.2 = true := by simpa only [map, ite_true] using right
    have val := payload_value b hv other
    refine ⟨key.2, val.2, ⟨key.1, ?_⟩, fun no => absurd map no⟩
    change if f.kind = .map then M.carrier f.val (v e.2) else v e.1 = v e.2
    simpa only [map, ite_true] using val.1
  · have same : e.1 = e.2 := by simpa only [map, ite_false] using right
    refine ⟨key.2, same ▸ key.2, ⟨key.1, ?_⟩, fun _ => same⟩
    change if f.kind = .map then M.carrier f.val (v e.2) else v e.1 = v e.2
    simpa only [map, ite_false] using congrArg v same

theorem entries {rows : Rows Pat} (acc : ∀ e ∈ rows, Accepts u f e) :
    ∀ e ∈ liftRows v rows, Entry M f e := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  exact (entry b hv (acc p hp)).2.2.1

theorem reading {rows : Rows Pat} (acc : ∀ e ∈ rows, Accepts u f e)
    (valid : Valid f.kind (liftRows v rows)) : Reading M ρ f v rows :=
  ⟨fun e he => entry b hv (acc e he), valid⟩

def Rep (A : Spec M f) (ρ : Valuation M) (p : Pat) (xs : Rows M.Val) : Prop :=
  ∀ z, M.denotes ρ p z ↔ Valid f.kind xs ∧ A.pack xs = z

omit b hv in
theorem Rep.concat {A : Spec M f} {p q : Pat} {xs ys : Rows M.Val}
    (left : Rep A ρ p xs) (right : Rep A ρ q ys)
    (ex : ∀ e ∈ xs, Entry M f e) (ey : ∀ e ∈ ys, Entry M f e) :
    Rep A ρ (.app f.roles.concat [p, q]) (xs ++ ys) := by
  intro z
  rw [Model.denotes, Model.app_binary, Head.subst_id]
  constructor
  · rintro ⟨x, y, hx, hy, rel⟩
    obtain ⟨vx, px⟩ := (left x).mp hx
    obtain ⟨vy, py⟩ := (right y).mp hy
    rw [← px, ← py] at rel
    exact (A.join xs ys ⟨ex, vx⟩ ⟨ey, vy⟩ z).mp rel
  · intro h
    obtain ⟨vx, vy⟩ := h.1.parts
    exact ⟨A.pack xs, A.pack ys, (left _).mpr ⟨vx, rfl⟩, (right _).mpr ⟨vy, rfl⟩,
      (A.join xs ys ⟨ex, vx⟩ ⟨ey, vy⟩ z).mpr h⟩

theorem unpack_sound (A : Spec M f) {n : Nat} {p : Pat} {xs : Rows Pat}
    (ok : unpack u f n p = some xs) :
    (∀ e ∈ xs, Accepts u f e) ∧ Rep A ρ p (liftRows v xs) := by
  induction n generalizing p xs with
  | zero => contradiction
  | succ n ih =>
    cases p with
    | app h args =>
      cases args with
      | nil =>
        rw [unpack] at ok
        split at ok
        next head =>
          subst h
          rw [← Option.some.inj ok]
          refine ⟨fun _ h => (nomatch h), ?_⟩
          intro z
          rw [Model.denotes, Model.app_nullary, Head.subst_id, A.unit]
          exact (and_iff_right (.inr List.nodup_nil)).symm
        next => contradiction
      | cons x args =>
        cases args with
        | nil =>
          rw [unpack] at ok
          split at ok
          next tests =>
            obtain ⟨rfl, nonmap, hx⟩ := tests
            rw [← Option.some.inj ok]
            have acc : Accepts u f (x, x) := ⟨hx, by simp only [nonmap, ite_false]⟩
            refine ⟨fun e he => by rw [List.mem_singleton.mp he]; exact acc, ?_⟩
            have key := accepted b hv hx
            intro z
            rw [Model.denotes, Model.app_unary, Head.subst_id]
            have law := A.single nonmap (v x) key.1 z
            constructor
            · rintro ⟨y, hy, rel⟩
              rw [← (key.2 y).mp hy] at rel
              exact ⟨by simp [Valid, liftRows], law.mp rel⟩
            · exact fun h => ⟨_, (key.2 _).mpr rfl, law.mpr h.2⟩
          next => contradiction
        | cons y args =>
          cases args with
          | nil =>
            rw [unpack] at ok
            split at ok
            next head =>
              subst h
              obtain ⟨left, hl, rest⟩ := bind_some ok
              obtain ⟨right, hr, result⟩ := bind_some rest
              have eq : left ++ right = xs := Option.some.inj result
              subst xs
              obtain ⟨gl, dl⟩ := ih hl
              obtain ⟨gr, dr⟩ := ih hr
              refine ⟨fun e he => (List.mem_append.mp he).elim (gl e) (gr e), ?_⟩
              rw [liftRows, List.map_append]
              exact dl.concat dr (entries b hv gl) (entries b hv gr)
            next =>
              split at ok
              next tests =>
                obtain ⟨rfl, map, hx, hy⟩ := tests
                rw [← Option.some.inj ok]
                have acc : Accepts u f (x, y) := ⟨hx, by simp only [map, ite_true]; exact hy⟩
                refine ⟨fun e he => by rw [List.mem_singleton.mp he]; exact acc, ?_⟩
                have key := accepted b hv hx
                have val := payload_value b hv hy
                intro z
                rw [Model.denotes, Model.app_binary, Head.subst_id]
                have law := A.binding map (v x) (v y) key.1 val.1 z
                constructor
                · rintro ⟨a, c, ha, hc, rel⟩
                  rw [← (key.2 a).mp ha, ← (val.2 c).mp hc] at rel
                  exact ⟨by simp [Valid, liftRows], law.mp rel⟩
                · exact fun h => ⟨_, _, (key.2 _).mpr rfl, (val.2 _).mpr rfl, law.mpr h.2⟩
              next => contradiction
          | cons => contradiction
    | _ => contradiction

end Sound

theorem normalize_correct {c : Call} (laws : Laws u.sig choice M)
    (b : Equality.Deep.Values u choice M ρ) (k : Kind) : CorrectResult M ρ c (normalize u k c) := by
  unfold normalize
  cases role : shape? u k c.op.result with
  | none => exact True.intro
  | some f =>
    have fine := shape_sound b.basis.selected role
    obtain ⟨A⟩ := (laws.library f.kind f.roles fine.known).2.1 f.key f.val fine.cell
    obtain ⟨v, hv⟩ := valuation M ρ
    simp only
    cases found : read u f (.app c.op.head c.args) with
    | none => exact True.intro
    | some rows =>
      obtain ⟨acc, rep⟩ := unpack_sound b hv A found
      have keys := reflects (f := f) b hv acc
      simp only
      split
      next distinct =>
        have valid : Valid f.kind (liftRows v rows) :=
          .inr (keys_lift v rows ▸ apartKeys_sound keys distinct)
        have value : ∀ y, M.denotes ρ (.app c.op.head c.args) y ↔ A.pack (liftRows v rows) = y :=
          fun y => (rep y).trans (and_iff_right valid)
        have perm := Runtime.ordered_perm f.kind rows
        have lifted : (liftRows v (Runtime.ordered f.kind rows)).Perm (liftRows v rows) :=
          perm.map _
        have sorted := reading b hv (f := f) (rows := Runtime.ordered f.kind rows)
          (fun e he => acc e (perm.mem_iff.mp he)) (Meet.valid_perm valid lifted.symm)
        have same := A.permute fine.nonlist _ _ ⟨entries b hv acc, valid⟩ lifted.symm
        refine ⟨fun y => (value y).trans ?_, _, fun y => (value y).trans eq_comm⟩
        rw [same]
        exact (A.write sorted y).symm
      next =>
        split
        next repeated =>
          rintro ⟨z, hz⟩
          have distinct := ((rep z).mp hz).1.resolve_left fine.nonlist
          rw [keys_lift] at distinct
          exact clash_sound keys repeated distinct
        next => exact True.intro

theorem meet_correct {c : Call} (laws : Laws u.sig choice M)
    (b : Equality.Deep.Values u choice M ρ) (k : Kind) : CorrectResult M ρ c (meet u k c) := by
  unfold meet
  split
  next unit s p q args =>
    cases role : shape? u k s with
    | none => exact True.intro
    | some f =>
      have fine := shape_sound b.basis.selected role
      obtain ⟨A⟩ := (laws.library f.kind f.roles fine.known).2.1 f.key f.val fine.cell
      obtain ⟨v, hv⟩ := valuation M ρ
      simp only
      cases found : read u f q with
      | none => exact True.intro
      | some rows =>
        simp only
        split
        next ok =>
          obtain ⟨head, rfl, rfl, distinct, _, outP, nodesP, outQ, nodesQ⟩ := ok
          obtain ⟨acc, _⟩ := unpack_sound b hv A found
          have valid : Valid f.kind (liftRows v rows) :=
            .inr (keys_lift v rows ▸ apartKeys_sound (reflects (f := f) b hv acc) distinct)
          have sort := fine.sort
          subst sort
          split
          next sols bounded =>
            have whole := Shape.solveBounded_exact bounded
            subst whole
            change SameRegion (M.denotes ρ (.app c.op.head c.args)) _
            rw [args, head]
            exact A.meet b.basis.sorted b.basis.typed fine.elemP fine.concatP (reading b hv acc valid) _ outP
              nodesP (b.basis.sorted.of_every _ _ nodesQ outQ ρ b.basis.typed)
          next => exact True.intro
        next => exact True.intro
  next => exact True.intro

theorem dedup_correct {c : Call} (laws : Laws u.sig choice M)
    (b : Equality.Deep.Values u choice M ρ) : CorrectResult M ρ c (dedup u c) := by
  unfold dedup
  split
  next f p q role args =>
    split
    next tests =>
      obtain ⟨head, lp, lq, cmp⟩ := tests
      have fine := shape_sound b.basis.selected role
      obtain ⟨g⟩ := (laws.library _ _ fine.known).2.2 _ _ fine.kind fine.cell
      obtain ⟨x, typed, vx⟩ := b.basis.accepted lp
      obtain ⟨y, _, vy⟩ := b.basis.accepted lq
      obtain rfl := (b.basis.compare lp lq cmp vx vy).mp rfl
      have val : Value M ρ (.app c.op.head c.args) x := by
        rw [head, args]
        exact fun z => (vx.binary vy _ z).trans (g.idempotent typed z)
      exact ⟨fun z => (val z).trans (vx z).symm, x, fun z => (val z).trans eq_comm⟩
    next => exact True.intro
  next => exact True.intro

theorem run_correct {c : Call} (laws : Laws u.sig choice M)
    (b : Equality.Deep.Values u choice M ρ) (k : Kind) : CorrectResult M ρ c (run u k c) := by
  unfold run
  split
  · split
    · exact dedup_correct laws b
    · exact normalize_correct laws b k
  · exact meet_correct laws b k

def host (cache : Equality.Cache) : Host := fun sig rs c =>
  let u : Env := ⟨sig, rs, cache⟩
  if c.key = "MAP.unit" ∨ c.key = "MAP.element" ∨ c.key = "MAP.concat" then run u .map c
  else if c.key = "SET.unit" ∨ c.key = "SET.element" ∨ c.key = "SET.concat" then run u .set c
  else .unknown

def plugin (cache : Equality.Cache) : Plugin :=
  ⟨fun sig choice M => Laws sig choice M ∧ Equality.Laws cache sig choice M, host cache⟩

theorem plugin_sound (cache : Equality.Cache) : (plugin cache).Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change Laws sig choice M ∧ Equality.Laws cache sig choice M at spec
  let u : Env := ⟨sig, rs, cache⟩
  obtain ⟨atoms⟩ := Equality.reader_sound cache sig rs choice ext M sorted spec.2 ρ typed
  have b : Equality.Deep.Values u choice M ρ := ⟨⟨ext, spec.2, sorted, typed⟩,spec.1,atoms⟩
  change CorrectResult M ρ c (host cache sig rs c)
  unfold host
  split
  · exact run_correct spec.1 b .map
  · split
    · exact run_correct spec.1 b .set
    · exact True.intro

end KoreLean.Builtin.Collections.Cells
